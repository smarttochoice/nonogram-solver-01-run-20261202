# Nonogram solver — make.fun bounty

[![make.fun](https://make.fun/badge/nonogram-solver-01-run-20261202.svg)](https://make.fun/bounty/nonogram-solver-01-run-20261202)
[![rank](https://make.fun/badge/nonogram-solver-01-run-20261202/smarttochoice/nonogram-solver-01-run-20261202/rank.svg)](https://make.fun/bounty/nonogram-solver-01-run-20261202)
[![reward](https://make.fun/badge/nonogram-solver-01-run-20261202/smarttochoice/nonogram-solver-01-run-20261202/reward.svg)](https://make.fun/bounty/nonogram-solver-01-run-20261202)

A nonogram solver written from scratch in a single `main.ts` (Node 22, no
dependencies): exact line DP (forward/backward feasibility), incremental queue
propagation, probing at the search root, and depth-first search branching on
the line with the fewest consistent placements. Deterministic: all budgets are
counted in work (line solves), never in wall-clock time.

Entry for make.fun's "Build the best nonogram solver, 2 December 2026" bounty.
