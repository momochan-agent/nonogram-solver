// Nonogram solver for make.fun nonogram-solver-01-run-20261202.
//
// Design (written from scratch):
// - Exact line solving with a forward/backward dynamic program: for each
//   row/column, every placement of its clue blocks consistent with the
//   already known cells is considered; a cell is fixed when all consistent
//   placements agree on it. Lines are re-solved to a fixpoint, only dirty
//   lines being revisited (propagation).
// - Probing: at a stuck node, the most constrained line is probed —
//   trying both values of each of its unknown cells and keeping the value
//   whose opposite contradicts propagation. A trial that solves the
//   puzzle outright is kept as the answer.
// - Deterministic backtracking: branch on the line with the fewest
//   consistent placements (counted with a capped counting DP). When that
//   count is small, branch over the line's placements one by one (each
//   fixes a whole line); otherwise branch on the line's most balanced
//   unknown cell, majority value first. The search uses an explicit stack
//   (no recursion-depth risk).
// - Budgets are work-based, never clock-based, so two runs are
//   byte-identical: a per-instance node budget plus a per-instance and a
//   set-wide line-solve budget. If a budget runs out, the propagated
//   partial grid is completed with empty cells so the output is always
//   well-formed.
// - Node 22 built-ins only, no network, no clock reads, no randomness.
//
// Usage: node main.ts  (reads /input/<id>/puzzle.txt, writes
// /output/<id>/solution.txt; MAKEFUN_INPUT_DIR / MAKEFUN_OUTPUT_DIR
// override the directories, e.g. for local practice runs.)

import * as fs from 'node:fs';
import * as path from 'node:path';

const UNKNOWN = 0;
const FILLED = 1;
const EMPTY = 2;

// Work budgets (units are search nodes / line solves, never seconds).
const BASE_NODE_BUDGET = 1500;
const NODE_BUDGET_PER_CELL = 1;
const LINE_SOLVE_BUDGET_PER_INSTANCE = 180000;
const SET_LINE_SOLVE_BUDGET = 1100000;
const PLACEMENT_CAP = 128; // counting cap when hunting the min-placement line
const LINE_BRANCH_MAX = 64; // branch over placements only if at most this many
const PROBE_MAX_PLACEMENTS = 32; // probe only a line this constrained
const PROBE_MAX_TRIALS_PER_NODE = 48;
const PROBE_MAX_CELLS = 70;

function parseClue(s) {
  if (s === '0') return [];
  return s.split(/\s+/).map(Number);
}

function parsePuzzle(text) {
  const lines = text
    .split('\n')
    .map((s) => s.trim())
    .filter((s) => s.length > 0);
  const parts = lines[0].split(/\s+/);
  const width = Number(parts[0]);
  const height = Number(parts[1]);
  const rows = [];
  const cols = [];
  for (let i = 0; i < height; i++) rows.push(parseClue(lines[1 + i]));
  for (let i = 0; i < width; i++) cols.push(parseClue(lines[1 + height + i]));
  return { width, height, rows, cols };
}

class Solver {
  constructor(puzzle, shared) {
    this.W = puzzle.width;
    this.H = puzzle.height;
    this.rowClues = puzzle.rows;
    this.colClues = puzzle.cols;
    let maxK = 0;
    for (const c of puzzle.rows) if (c.length > maxK) maxK = c.length;
    for (const c of puzzle.cols) if (c.length > maxK) maxK = c.length;
    const maxN = Math.max(puzzle.width, puzzle.height);
    this.maxK = maxK;
    this.maxN = maxN;
    const S = maxK + 1;
    this.stride = S;
    // Reused scratch buffers (avoids allocation churn inside the search).
    this.pre = new Uint8Array((maxN + 1) * S);
    this.suf = new Uint8Array((maxN + 1) * S);
    this.pc = new Int32Array((maxN + 1) * S);
    this.sc = new Int32Array((maxN + 1) * S);
    this.emptyPref = new Int32Array(maxN + 1);
    this.known = new Int8Array(maxN);
    this.canFill = new Uint8Array(maxN);
    this.fillCount = new Int32Array(maxN);
    this.tmpFill = new Int32Array(maxN);
    this.tmpEmpty = new Int32Array(maxN);
    this.lineSolves = 0;
    this.nodes = 0;
    this.probes = 0;
    this.probeForced = 0;
    this.mismatches = 0;
    this.exhausted = false;
    this.solution = null;
    this.nodeBudget =
      BASE_NODE_BUDGET + NODE_BUDGET_PER_CELL * puzzle.width * puzzle.height;
    this.lineBudget = LINE_SOLVE_BUDGET_PER_INSTANCE;
    this.shared = shared;
  }

  budgetLeft() {
    return (
      this.nodes < this.nodeBudget &&
      this.lineSolves < this.lineBudget &&
      this.shared.lineSolves < this.shared.limit
    );
  }

  // Solve one line exactly.
  // known: Int8Array length n (0 unknown, 1 filled, 2 empty).
  // Returns null on contradiction, otherwise { fillN, emptyN } with the
  // indices to fix written into this.tmpFill / this.tmpEmpty.
  solveLine(known, n, clue) {
    this.lineSolves++;
    this.shared.lineSolves++;
    const k = clue.length;
    const S = this.stride;
    const pre = this.pre;
    const suf = this.suf;
    const emptyPref = this.emptyPref;
    emptyPref[0] = 0;
    for (let i = 0; i < n; i++) {
      emptyPref[i + 1] = emptyPref[i] + (known[i] === EMPTY ? 1 : 0);
    }
    const blockCellsOk = (s, e) => emptyPref[e] - emptyPref[s] === 0;

    // pre[i*S+j]: first j blocks placeable inside cells [0, i).
    for (let i = 0; i <= n; i++) pre[i * S] = 0;
    for (let j = 0; j <= k; j++) pre[j] = 0;
    pre[0] = 1;
    for (let i = 1; i <= n; i++) {
      pre[i * S] = known[i - 1] !== FILLED && pre[(i - 1) * S] ? 1 : 0;
      for (let j = 1; j <= k; j++) {
        let v = 0;
        if (known[i - 1] !== FILLED && pre[(i - 1) * S + j]) {
          v = 1;
        } else {
          const c = clue[j - 1];
          const s = i - c;
          if (s >= 0 && blockCellsOk(s, i)) {
            if (s === 0) {
              if (j === 1) v = 1;
            } else if (known[s - 1] !== FILLED && pre[(s - 1) * S + (j - 1)]) {
              v = 1;
            }
          }
        }
        pre[i * S + j] = v;
      }
    }
    if (!pre[n * S + k]) return null;

    // suf[i*S+j]: blocks j..k-1 placeable inside cells [i, n).
    for (let i = 0; i <= n; i++) suf[i * S + k] = 0;
    for (let j = 0; j <= k; j++) suf[n * S + j] = 0;
    suf[n * S + k] = 1;
    for (let i = n - 1; i >= 0; i--) {
      suf[i * S + k] = known[i] !== FILLED && suf[(i + 1) * S + k] ? 1 : 0;
      for (let j = k - 1; j >= 0; j--) {
        let v = 0;
        if (known[i] !== FILLED && suf[(i + 1) * S + j]) {
          v = 1;
        } else {
          const c = clue[j];
          const e = i + c;
          if (e <= n && blockCellsOk(i, e)) {
            if (e === n) {
              if (j === k - 1) v = 1;
            } else if (known[e] !== FILLED && suf[(e + 1) * S + (j + 1)]) {
              v = 1;
            }
          }
        }
        suf[i * S + j] = v;
      }
    }

    // A cell can be filled iff some block can cover it in a valid placement.
    for (let p = 0; p < n; p++) this.canFill[p] = 0;
    for (let j = 0; j < k; j++) {
      const c = clue[j];
      for (let s = 0; s + c <= n; s++) {
        const e = s + c;
        if (!blockCellsOk(s, e)) continue;
        const before =
          s === 0 ? j === 0 : known[s - 1] !== FILLED && pre[(s - 1) * S + j];
        if (!before) continue;
        const after =
          e === n
            ? j === k - 1
            : known[e] !== FILLED && suf[(e + 1) * S + (j + 1)];
        if (!after) continue;
        for (let p = s; p < e; p++) this.canFill[p] = 1;
      }
    }

    let fillN = 0;
    let emptyN = 0;
    for (let p = 0; p < n; p++) {
      if (known[p] !== UNKNOWN) continue;
      // Can this cell stay empty? Some split of the blocks around it.
      let canEmpty = false;
      if (known[p] !== FILLED) {
        for (let j = 0; j <= k; j++) {
          if (pre[p * S + j] && suf[(p + 1) * S + j]) {
            canEmpty = true;
            break;
          }
        }
      }
      if (!canEmpty) {
        this.tmpFill[fillN++] = p;
      } else if (!this.canFill[p]) {
        this.tmpEmpty[emptyN++] = p;
      }
    }
    return { fillN, emptyN };
  }

  // Number of consistent placements of one line, capped at cap.
  countPlacements(known, n, clue, cap) {
    const k = clue.length;
    const S = this.stride;
    const f = this.pc;
    const emptyPref = this.emptyPref;
    emptyPref[0] = 0;
    for (let i = 0; i < n; i++) {
      emptyPref[i + 1] = emptyPref[i] + (known[i] === EMPTY ? 1 : 0);
    }
    for (let i = 0; i <= n; i++) f[i * S] = 0;
    for (let j = 0; j <= k; j++) f[j] = 0;
    f[0] = 1;
    for (let i = 1; i <= n; i++) {
      f[i * S] = known[i - 1] !== FILLED ? f[(i - 1) * S] : 0;
      if (f[i * S] > cap) f[i * S] = cap;
      for (let j = 1; j <= k; j++) {
        let v = known[i - 1] !== FILLED ? f[(i - 1) * S + j] : 0;
        const c = clue[j - 1];
        const s = i - c;
        if (s >= 0 && emptyPref[i] - emptyPref[s] === 0) {
          if (s === 0) {
            if (j === 1) v += 1;
          } else if (known[s - 1] !== FILLED) {
            v += f[(s - 1) * S + (j - 1)];
          }
        }
        f[i * S + j] = v > cap ? cap : v;
      }
    }
    return f[n * S + k];
  }

  // Per-cell fill counts (capped) for one line, from prefix/suffix
  // counting DPs. Returns { total, fill } with fill[p] = placements
  // where cell p is filled.
  fillCounts(known, n, clue, cap) {
    const k = clue.length;
    const S = this.stride;
    const pc = this.pc;
    const sc = this.sc;
    const emptyPref = this.emptyPref;
    emptyPref[0] = 0;
    for (let i = 0; i < n; i++) {
      emptyPref[i + 1] = emptyPref[i] + (known[i] === EMPTY ? 1 : 0);
    }
    for (let i = 0; i <= n; i++) pc[i * S] = 0;
    for (let j = 0; j <= k; j++) pc[j] = 0;
    pc[0] = 1;
    for (let i = 1; i <= n; i++) {
      pc[i * S] = known[i - 1] !== FILLED ? pc[(i - 1) * S] : 0;
      if (pc[i * S] > cap) pc[i * S] = cap;
      for (let j = 1; j <= k; j++) {
        let v = known[i - 1] !== FILLED ? pc[(i - 1) * S + j] : 0;
        const c = clue[j - 1];
        const s = i - c;
        if (s >= 0 && emptyPref[i] - emptyPref[s] === 0) {
          if (s === 0) {
            if (j === 1) v += 1;
          } else if (known[s - 1] !== FILLED) {
            v += pc[(s - 1) * S + (j - 1)];
          }
        }
        pc[i * S + j] = v > cap ? cap : v;
      }
    }
    for (let i = 0; i <= n; i++) sc[i * S + k] = 0;
    for (let j = 0; j <= k; j++) sc[n * S + j] = 0;
    sc[n * S + k] = 1;
    for (let i = n - 1; i >= 0; i--) {
      sc[i * S + k] = known[i] !== FILLED ? sc[(i + 1) * S + k] : 0;
      if (sc[i * S + k] > cap) sc[i * S + k] = cap;
      for (let j = k - 1; j >= 0; j--) {
        let v = known[i] !== FILLED ? sc[(i + 1) * S + j] : 0;
        const c = clue[j];
        const e = i + c;
        if (e <= n && emptyPref[e] - emptyPref[i] === 0) {
          if (e === n) {
            if (j === k - 1) v += 1;
          } else if (known[e] !== FILLED) {
            v += sc[(e + 1) * S + (j + 1)];
          }
        }
        sc[i * S + j] = v > cap ? cap : v;
      }
    }
    const total = pc[n * S + k];
    const fill = this.fillCount;
    for (let p = 0; p < n; p++) fill[p] = 0;
    for (let j = 0; j < k; j++) {
      const c = clue[j];
      for (let s = 0; s + c <= n; s++) {
        const e = s + c;
        if (emptyPref[e] - emptyPref[s] !== 0) continue;
        const before =
          s === 0 ? (j === 0 ? 1 : 0) : known[s - 1] !== FILLED ? pc[(s - 1) * S + j] : 0;
        if (!before) continue;
        const after =
          e === n
            ? j === k - 1
              ? 1
              : 0
            : known[e] !== FILLED
              ? sc[(e + 1) * S + (j + 1)]
              : 0;
        if (!after) continue;
        let ways = before * after;
        if (ways > cap) ways = cap;
        for (let p = s; p < e; p++) {
          fill[p] += ways;
          if (fill[p] > cap) fill[p] = cap;
        }
      }
    }
    return { total, fill };
  }

  // Enumerate all consistent placements of one line (assumes the count
  // is small). Each placement is an Int8Array of FILLED/EMPTY per cell.
  enumeratePlacements(known, n, clue, limit) {
    const out = [];
    const line = new Int8Array(n);
    const k = clue.length;
    const rec = (j, pos) => {
      if (out.length >= limit) return;
      if (j === k) {
        for (let p = pos; p < n; p++) {
          if (known[p] === FILLED) return;
          line[p] = EMPTY;
        }
        out.push(line.slice());
        return;
      }
      const c = clue[j];
      // Minimal length still needed for blocks j..k-1 from position s.
      let rest = 0;
      for (let t = j; t < k; t++) rest += clue[t];
      rest += k - j - 1;
      for (let s = pos; s + rest <= n; s++) {
        // Gap cells [pos, s) must be empty-compatible.
        let ok = true;
        for (let p = pos; p < s; p++) {
          if (known[p] === FILLED) {
            ok = false;
            break;
          }
        }
        if (!ok) break; // a filled cell in the gap blocks all later starts too
        for (let p = s; p < s + c; p++) {
          if (known[p] === EMPTY) {
            ok = false;
            break;
          }
        }
        if (!ok) continue;
        // The cell right after a block must be empty (separator / tail).
        if (s + c < n && known[s + c] === FILLED) continue;
        for (let p = pos; p < s; p++) line[p] = EMPTY;
        for (let p = s; p < s + c; p++) line[p] = FILLED;
        // The separator cell itself must be set too, or a stale value
        // from an earlier placement would leak into the emitted line.
        if (s + c < n) line[s + c] = EMPTY;
        rec(j + 1, s + c + 1);
        if (out.length >= limit) return;
      }
    };
    rec(0, 0);
    return out;
  }

  // Propagate dirty lines to a fixpoint. Mutates grid. Returns
  // 'solved' | 'stuck' | 'contradiction'. dirtyRows/dirtyCols are Sets
  // consumed by this call.
  propagate(grid, dirtyRows, dirtyCols) {
    const W = this.W;
    const H = this.H;
    let unknown = 0;
    for (let i = 0; i < grid.length; i++) if (grid[i] === UNKNOWN) unknown++;
    while (dirtyRows.size > 0 || dirtyCols.size > 0) {
      if (dirtyRows.size > 0) {
        for (const r of dirtyRows) {
          const base = r * W;
          for (let c = 0; c < W; c++) this.known[c] = grid[base + c];
          const res = this.solveLine(this.known, W, this.rowClues[r]);
          if (res === null) return 'contradiction';
          for (let t = 0; t < res.fillN; t++) {
            const c = this.tmpFill[t];
            grid[base + c] = FILLED;
            dirtyCols.add(c);
            unknown--;
          }
          for (let t = 0; t < res.emptyN; t++) {
            const c = this.tmpEmpty[t];
            grid[base + c] = EMPTY;
            dirtyCols.add(c);
            unknown--;
          }
        }
        dirtyRows.clear();
      }
      if (dirtyCols.size > 0) {
        for (const c of dirtyCols) {
          for (let r = 0; r < H; r++) this.known[r] = grid[r * W + c];
          const res = this.solveLine(this.known, H, this.colClues[c]);
          if (res === null) return 'contradiction';
          for (let t = 0; t < res.fillN; t++) {
            const r = this.tmpFill[t];
            grid[r * W + c] = FILLED;
            dirtyRows.add(r);
            unknown--;
          }
          for (let t = 0; t < res.emptyN; t++) {
            const r = this.tmpEmpty[t];
            grid[r * W + c] = EMPTY;
            dirtyRows.add(r);
            unknown--;
          }
        }
        dirtyCols.clear();
      }
    }
    return unknown === 0 ? 'solved' : 'stuck';
  }

  // Extract one line's known cells into this.known; returns its length.
  readRow(grid, r) {
    for (let c = 0; c < this.W; c++) this.known[c] = grid[r * this.W + c];
    return this.W;
  }
  readCol(grid, c) {
    for (let r = 0; r < this.H; r++) this.known[r] = grid[r * this.W + c];
    return this.H;
  }

  // Find the most constrained line: among the lines with the fewest
  // unknown cells and the lines with the least slack (both cheap
  // proxies for "few placements"), the one with the fewest consistent
  // placements. Returns { isRow, idx, count, unknowns } or null when solved.
  pickLine(grid) {
    const W = this.W;
    const H = this.H;
    const slackOf = (clue, n) => {
      let s = n - (clue.length - 1);
      for (const b of clue) s -= b;
      return s;
    };
    const cands = [];
    for (let r = 0; r < H; r++) {
      let u = 0;
      for (let c = 0; c < W; c++) if (grid[r * W + c] === UNKNOWN) u++;
      if (u > 0) {
        cands.push({
          isRow: true,
          idx: r,
          unknowns: u,
          slack: slackOf(this.rowClues[r], W),
        });
      }
    }
    for (let c = 0; c < W; c++) {
      let u = 0;
      for (let r = 0; r < H; r++) if (grid[r * W + c] === UNKNOWN) u++;
      if (u > 0) {
        cands.push({
          isRow: false,
          idx: c,
          unknowns: u,
          slack: slackOf(this.colClues[c], H),
        });
      }
    }
    if (cands.length === 0) return null;
    const byUnknown = [...cands].sort((a, b) => a.unknowns - b.unknowns).slice(0, 16);
    const bySlack = [...cands].sort((a, b) => a.slack - b.slack).slice(0, 16);
    const seen = new Set();
    const shortlist = [];
    for (const cand of [...byUnknown, ...bySlack]) {
      const key = (cand.isRow ? 'r' : 'c') + cand.idx;
      if (!seen.has(key)) {
        seen.add(key);
        shortlist.push(cand);
      }
    }
    let best = null;
    for (const cand of shortlist) {
      const n = cand.isRow ? this.readRow(grid, cand.idx) : this.readCol(grid, cand.idx);
      const clue = cand.isRow ? this.rowClues[cand.idx] : this.colClues[cand.idx];
      const count = this.countPlacements(this.known, n, clue, PLACEMENT_CAP);
      if (count <= 1) continue; // a solved line should not be here; skip
      if (best === null || count < best.count) {
        best = { isRow: cand.isRow, idx: cand.idx, count, unknowns: cand.unknowns };
        if (count === 2) break;
      }
    }
    return best;
  }

  // Probe the picked line: try both values of each unknown cell; when
  // one value contradicts, force the other. Mutates grid in place.
  // A trial that solves the puzzle is kept in this.solution.
  // Returns 'solved' | 'stuck' | 'contradiction'.
  probe(grid, picked) {
    const W = this.W;
    let trials = 0;
    this.probeForced = 0;
    for (let round = 0; round < 8; round++) {
      // Re-read the line: earlier forced cells may have changed it.
      const n = picked.isRow ? this.readRow(grid, picked.idx) : this.readCol(grid, picked.idx);
      const clue = picked.isRow ? this.rowClues[picked.idx] : this.colClues[picked.idx];
      const lineKnown = this.known.slice(0, n);
      const cells = [];
      for (let p = 0; p < n; p++) if (lineKnown[p] === UNKNOWN) cells.push(p);
      if (cells.length === 0) return this.propagate(grid, new Set(), new Set());
      if (cells.length > PROBE_MAX_CELLS) return 'stuck';
      let forced = false;
      for (const p of cells) {
        if (trials >= PROBE_MAX_TRIALS_PER_NODE) return 'stuck';
        const r = picked.isRow ? picked.idx : p;
        const c = picked.isRow ? p : picked.idx;
        const pos = r * W + c;
        for (const val of [FILLED, EMPTY]) {
          trials++;
          this.probes++;
          const g = grid.slice();
          g[pos] = val;
          const st = this.propagate(g, new Set([r]), new Set([c]));
          if (st === 'solved') {
            this.solution = g;
            return 'solved';
          }
          if (st === 'contradiction') {
            const other = val === FILLED ? EMPTY : FILLED;
            grid[pos] = other;
            const st2 = this.propagate(grid, new Set([r]), new Set([c]));
            if (st2 === 'contradiction') return 'contradiction';
            if (st2 === 'solved') return 'solved';
            this.probeForced++;
            forced = true;
            break;
          }
        }
        if (forced) break;
        if (trials >= PROBE_MAX_TRIALS_PER_NODE) return 'stuck';
      }
      if (!forced) return 'stuck';
    }
    return 'stuck';
  }

  // Iterative depth-first search with an explicit stack (no recursion
  // depth risk). Returns a solved grid, or null when a budget ran out.
  dfs(grid, dirtyRows, dirtyCols) {
    const stack = [
      { grid, dirtyRows, dirtyCols, stage: 0, placements: null, nextIdx: 0, cell: -1, nextVal: 0 },
    ];
    while (stack.length > 0) {
      const frame = stack[stack.length - 1];
      if (frame.stage === 0) {
        if (!this.budgetLeft()) {
          this.exhausted = true;
          return null;
        }
        this.nodes++;
        const st = this.propagate(frame.grid, frame.dirtyRows, frame.dirtyCols);
        if (st === 'contradiction') {
          stack.pop();
          continue;
        }
        if (st === 'solved') return frame.grid;
        const picked = this.pickLine(frame.grid);
        if (picked === null) return frame.grid;
        // Probe first when the line is tightly constrained.
        this.probeForced = 0;
        if (picked.count <= PROBE_MAX_PLACEMENTS) {
          const pst = this.probe(frame.grid, picked);
          if (pst === 'contradiction') {
            stack.pop();
            continue;
          }
          if (pst === 'solved') return this.solution || frame.grid;
        }
        // Re-pick only if probing forced cells (the grid changed).
        const picked2 = this.probeForced > 0 ? this.pickLine(frame.grid) : picked;
        if (picked2 === null) return frame.grid;
        if (picked2.count <= LINE_BRANCH_MAX) {
          // Branch over the line's placements.
          const n = picked2.isRow
            ? this.readRow(frame.grid, picked2.idx)
            : this.readCol(frame.grid, picked2.idx);
          const clue = picked2.isRow
            ? this.rowClues[picked2.idx]
            : this.colClues[picked2.idx];
          const placements = this.enumeratePlacements(
            this.known.slice(0, n),
            n,
            clue,
            picked2.count + 1
          );
          if (placements.length === 0 || placements.length !== picked2.count) {
            this.mismatches++;
            // Counting/enumeration disagree: fall back to cell branching.
          } else {
            frame.placements = placements;
            frame.nextIdx = 0;
            frame.isRow = picked2.isRow;
            frame.lineIdx = picked2.idx;
            frame.stage = 1;
            continue;
          }
        }
        // Cell branching on the most balanced unknown cell of the line.
        const n = picked2.isRow
          ? this.readRow(frame.grid, picked2.idx)
          : this.readCol(frame.grid, picked2.idx);
        const clue = picked2.isRow
          ? this.rowClues[picked2.idx]
          : this.colClues[picked2.idx];
        const { total, fill } = this.fillCounts(this.known, n, clue, 4096);
        let bestP = -1;
        let bestScore = Infinity;
        let bestFill = 0;
        for (let p = 0; p < n; p++) {
          if (this.known[p] !== UNKNOWN) continue;
          const score = Math.abs(fill[p] * 2 - total);
          if (score < bestScore) {
            bestScore = score;
            bestP = p;
            bestFill = fill[p];
          }
        }
        if (bestP < 0) {
          stack.pop();
          continue;
        }
        const r = picked2.isRow ? picked2.idx : bestP;
        const c = picked2.isRow ? bestP : picked2.idx;
        frame.cell = r * this.W + c;
        frame.firstVal = bestFill * 2 >= total ? FILLED : EMPTY;
        frame.nextVal = 0;
        frame.stage = 2;
        continue;
      }
      if (frame.stage === 1) {
        // Line-placement branching.
        if (frame.nextIdx >= frame.placements.length || this.exhausted) {
          stack.pop();
          continue;
        }
        const placement = frame.placements[frame.nextIdx++];
        const g2 = frame.grid.slice();
        const dirtyRows = new Set();
        const dirtyCols = new Set();
        if (frame.isRow) {
          const r = frame.lineIdx;
          for (let c = 0; c < this.W; c++) {
            if (g2[r * this.W + c] !== placement[c]) {
              g2[r * this.W + c] = placement[c];
              dirtyCols.add(c);
            }
          }
        } else {
          const c = frame.lineIdx;
          for (let r = 0; r < this.H; r++) {
            if (g2[r * this.W + c] !== placement[r]) {
              g2[r * this.W + c] = placement[r];
              dirtyRows.add(r);
            }
          }
        }
        stack.push({
          grid: g2,
          dirtyRows,
          dirtyCols,
          stage: 0,
          placements: null,
          nextIdx: 0,
          cell: -1,
          nextVal: 0,
        });
        continue;
      }
      // stage 2: cell branching.
      if (frame.nextVal >= 2 || this.exhausted) {
        stack.pop();
        continue;
      }
      const val =
        frame.nextVal === 0
          ? frame.firstVal
          : frame.firstVal === FILLED
            ? EMPTY
            : FILLED;
      frame.nextVal++;
      const g2 = frame.grid.slice();
      g2[frame.cell] = val;
      const r = Math.floor(frame.cell / this.W);
      const c = frame.cell % this.W;
      stack.push({
        grid: g2,
        dirtyRows: new Set([r]),
        dirtyCols: new Set([c]),
        stage: 0,
        placements: null,
        nextIdx: 0,
        cell: -1,
        nextVal: 0,
      });
    }
    return null;
  }

  solve() {
    const grid = new Int8Array(this.W * this.H);
    const dirtyRows = new Set();
    const dirtyCols = new Set();
    for (let r = 0; r < this.H; r++) dirtyRows.add(r);
    for (let c = 0; c < this.W; c++) dirtyCols.add(c);
    const res = this.dfs(grid, dirtyRows, dirtyCols);
    if (res) return res;
    if (this.solution) return this.solution;
    // Budget exhausted (or unsatisfiable): fall back to the propagated
    // partial grid completed with empty cells, so the output is always
    // well-formed.
    const g2 = new Int8Array(this.W * this.H);
    const dr = new Set();
    const dc = new Set();
    for (let r = 0; r < this.H; r++) dr.add(r);
    for (let c = 0; c < this.W; c++) dc.add(c);
    this.propagate(g2, dr, dc);
    for (let i = 0; i < g2.length; i++) {
      if (g2[i] === UNKNOWN) g2[i] = EMPTY;
    }
    return g2;
  }
}

function gridToText(grid, width, height) {
  const out = [];
  for (let r = 0; r < height; r++) {
    let line = '';
    for (let c = 0; c < width; c++) {
      line += grid[r * width + c] === FILLED ? '#' : '.';
    }
    out.push(line);
  }
  return out.join('\n') + '\n';
}

function main() {
  const inputDir = process.env.MAKEFUN_INPUT_DIR || '/input';
  const outputDir = process.env.MAKEFUN_OUTPUT_DIR || '/output';
  const shared = { lineSolves: 0, limit: SET_LINE_SOLVE_BUDGET };
  for (let i = 1; i <= 10; i++) {
    const id = 'i' + String(i).padStart(3, '0');
    let text;
    try {
      text = fs.readFileSync(path.join(inputDir, id, 'puzzle.txt'), 'utf8');
    } catch {
      continue;
    }
    const puzzle = parsePuzzle(text);
    const solver = new Solver(puzzle, shared);
    const grid = solver.solve();
    const outDir = path.join(outputDir, id);
    fs.mkdirSync(outDir, { recursive: true });
    fs.writeFileSync(path.join(outDir, 'solution.txt'), gridToText(grid, puzzle.width, puzzle.height));
    console.error(
      `${id}: ${puzzle.width}x${puzzle.height} nodes=${solver.nodes} lineSolves=${solver.lineSolves} probes=${solver.probes} mismatches=${solver.mismatches} exhausted=${solver.exhausted}`
    );
  }
  console.error(`shared lineSolves=${shared.lineSolves}`);
}

main();
