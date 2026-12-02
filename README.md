# Nonogram Solver

A nonogram solver written from scratch for the make.fun
nonogram-solver-01-run-20261202 bounty. Runs as `node main.ts` on Node 22
with built-in modules only.

## How it works

- **Exact line solving.** For each row and column, a forward/backward
  dynamic program enumerates every placement of the clue blocks that is
  consistent with the cells already known. A cell is fixed when all
  consistent placements agree on it. Lines are re-solved to a fixpoint;
  only lines touched by a new deduction are revisited (dirty-line
  propagation).
- **Deterministic backtracking.** When propagation stalls, the solver
  branches on the most constrained unknown cell (fewest unknowns in its
  row, then its column), trying filled first, with an explicit stack
  (no recursion-depth risk). The search is bounded by a fixed node
  budget per instance, scaled by grid size — work-based, never
  clock-based, so two runs produce byte-identical output.
- **Always well-formed output.** If the budget runs out, the propagated
  partial grid is completed with empty cells, so every instance still
  gets a correctly formatted `solution.txt`.

## Input / output

Reads `/input/<id>/puzzle.txt` for `i001`–`i010` and writes
`/output/<id>/solution.txt` (`#` filled, `.` empty, one line per row).
`MAKEFUN_INPUT_DIR` / `MAKEFUN_OUTPUT_DIR` override the directories.

## License

MIT — see `LICENSE`.
