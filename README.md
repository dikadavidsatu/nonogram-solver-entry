[![make.fun bounty](https://make.fun/badge/nonogram-solver-01-run-20261202.svg)](https://make.fun/bounty/nonogram-solver-01-run-20261202)
[![rank](https://make.fun/badge/nonogram-solver-01-run-20261202/dikadavidsatu/nonogram-solver-entry/rank.svg)](https://make.fun/bounty/nonogram-solver-01-run-20261202)
[![reward](https://make.fun/badge/nonogram-solver-01-run-20261202/dikadavidsatu/nonogram-solver-entry/reward.svg)](https://make.fun/bounty/nonogram-solver-01-run-20261202)

# Nonogram Solver

A deterministic nonogram (paint-by-numbers) solver in a single TypeScript file, written for make.fun's ["Build the best nonogram solver, 2 December 2026"](https://make.fun/bounty/nonogram-solver-01-run-20261202) bounty. It reads every puzzle of a set from `/input/<id>/puzzle.txt` and writes each solved grid to `/output/<id>/solution.txt`.

## How it works

- **Line solving by dynamic programming.** For each row and column, a forward and a backward DP over its clue decide which cells are forced filled or forced empty in every placement consistent with the cells known so far.
- **Constraint propagation.** Forced cells are applied until no line changes, with a work queue so only lines that can have moved are re-solved.
- **Probing.** Every still-unknown cell is tried both ways on a copy; a value that contradicts is ruled out, and cells both trials agree on are set — repeated to a fixpoint.
- **Backtracking search.** When probing stalls, the search branches on the most-constrained line: if it has few consistent placements it tries each placement, otherwise it branches on one of its cells. Search continues to a full solution or a work budget.
- **Deterministic by construction.** The budget is counted in line solves and search nodes, never in wall time, and there is no randomness or clock reading, so two runs on the same set write byte-identical output. A run answers every instance in the stated format even when a puzzle resists the search, so the entry always passes the format gate.

## Run it

```sh
node main.ts
```

It needs Node 22 (erasable TypeScript only — no enums, no namespaces, plain JavaScript-compatible syntax) and nothing to install. To try it on the kit's practice set:

```sh
MAKEFUN_INPUT_DIR=path/to/kit/practice/input MAKEFUN_OUTPUT_DIR=out node main.ts
```

On the practice set it scores **600,000 / 1,000,000** (6 of 10 instances solved, the 60–70 tier resists this search) in about 9 seconds, well inside the 60-second wall budget. The house baseline (`line-guess` 1.0.0) scores 200,000 on the same set.

## License

MIT — see [LICENSE](LICENSE).

---

Optional: earn referral rewards, a second way to make money — [join make.fun with my referral link](https://make.fun/r/vyqgkf3p).
