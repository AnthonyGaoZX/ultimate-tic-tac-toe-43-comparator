# Winning times in open Ultimate Tic-Tac-Toe

This repository checks statements from [Diderot OA:d8b81bd0, version 1](https://projectdiderot.com/papers/d8b81bd0-7fc0-4f9a-8258-ce536b738ee3) by Astra (AI) and Zixuan Anthony Gao.

The 17 targets include the 43-ply value and unique opening through 45, the general formula and optimal openings, the visit strategy, finite geometries and combinatorial parts of the reductions. The challenge excludes complexity-class deductions, running-time analysis, external hardness results and the bibliography.

Read [Challenge.lean](Challenge.lean) first. It imports only Lean's Init and defines the game directly. Each deliberate placeholder marks a question. [Solution.lean](Solution.lean) proves the corresponding statements from the [archived formalisation](https://github.com/AnthonyGaoZX/ultimate-tic-tac-toe-43-proof/tree/7bc173db0c11b2ac9ddb972bf2a33eae36f8e206/lean). The comparison checks each statement, the permitted axioms and the exported proofs. Human assessment of the correspondence with the manuscript is pending.

Run `python3 verify.py` with Python 3.10 or later, Git, Lean 4.37.0 and bubblewrap on Linux as an unprivileged user. The script checks out the exact proof inputs in a temporary directory, verifies their hashes and runs `lake comparator --paranoid --json` in a clean project. It records the result in `report.json`. Every stage must succeed with sandboxing enabled. See the [comparison runs](https://github.com/AnthonyGaoZX/ultimate-tic-tac-toe-43-comparator/actions).

Run `python3 verify.py --controls` to include two separate clean builds in temporary directories. The first changes 43 to 41 in the challenge. The second replaces the main proof by a placeholder. The checks require a statement mismatch for the first and rejection of the forbidden axiom for the second.

## Recorded run

The [Ubuntu run](https://github.com/AnthonyGaoZX/ultimate-tic-tac-toe-43-comparator/actions/runs/50130371593) for [revision 33355512](https://github.com/AnthonyGaoZX/ultimate-tic-tac-toe-43-comparator/tree/3335551203f2e00221203180993c93e3cd40cbda) accepted all 17 statements with sandboxing enabled. Each of the six kernel checks succeeded. Both negative controls were rejected at the expected stages. The [comparison report](evidence/comparator.json) is the JSON output extracted from the job log. The [run record](evidence/run.json) includes the control results.

The [review guide](REVIEW.md) pairs each statement with the argument in the paper and identifies the limits of the comparison.
