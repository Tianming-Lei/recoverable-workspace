# From sorting experiments to a workspace theorem

The numbers below refer to internal research stages. This repository curates the resulting arguments and executable checks. Intermediate prototypes are excluded where later tests supersede their assumptions.

| Stages | Retained idea | Where to inspect it |
|---|---|---|
| 45–47 | First-order counting for sorted hosts, fixed resource constants and related compression | Paper §§1, 9 |
| 48–49 | Two encodings, record-width loss and XOR recovery | §§2–3 |
| 50–52 | A movable interval between fixed and fully adaptive addresses | §§4, 9 |
| 53–56 | Overlapping families, budget plateau, adversarial finite counts | §§1–2, 5 |
| 57–58 | Uniform quantifiers and three-region integer construction | §§4–5 and Appendix B |
| 59–65 | Physical address separation, center rediscovery, unique writes and deterministic planning | Instrumented bus and footprint bitmap |
| 66–73 | Packet order, padding, noninterference and cursor transitions | Grouped kernel and independent packet reconstruction |
| 74–79 | User masks, source fields, readbacks, closing and event costs | Six physical image checks per oracle run |
| 80–83 | Limits of trace costs, stripped controller and opening synchronization | Scope restrictions below |
| 84–87 | Narrower claims after review, stronger variable bitmap window | V versus F87 in the comparison suite |
| 88 | Read and overwrite budgets, intermediate probe scales | §§1–6 and Batch88 |
| 89 | Maximal history argument, executable finite separation and discrete allocation | §§7–8, appendices and Reaudit |

## Lessons carried into the artifact

Earlier cost proofs depended on execution records and could hide recomputation or memory. The later stripped controller eliminated opening checkpoints but still depended on closing and full-cost conditions. Its development is paused. The current Lean file is the separate capacity proof. Reusing the earlier peak-space estimate for this build would be unjustified.

An earlier mixed plan beat a weaker fixed-width window on twelve cases drawn from four parameter tuples. The improved variable bitmap window beat the mixed plan on those cases. Those old cases are historical motivation, excluded from the current measurement totals. The [new matched comparison](../data/matrix.json) retains both the improved baseline and unfavorable results.

The research question concerns worst-case writable support. It does not claim a faster sorting algorithm, fewer dirty pages or a universal benefit on application data.
