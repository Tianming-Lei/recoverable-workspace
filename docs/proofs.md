# Proof map

All logarithms have base two. See [the manuscript](../paper/main.pdf) for full hypotheses. The address family is optimized before seeing the host. Each session must fit a single family member. The family is a constraint, never an oracle.

## Main theorem

With S workspace bits define X = S/L, L = log₂ N, λ = log₂ L, H = ⌈L⌉, and P = min(read scale, overwrite scale, H). For K candidate sets put A = max(0, λ − log₂ K) and B = min(N, ⌊log₂ K⌋). For b-bit records the optimal capacity is

$$
S/R=L-A+\min\lbrace B/X,\lambda-(L/b)(\lambda-\log_2 P)\rbrace+O(1).
$$

1. Freeze after writing an independent message. Its recovery and closing distinguish host and message. A second fill must allow its replacement message to be recovered too.
2. Count two descriptions of the same triples. Reveal order suffices when commands are known. The description for a replacement with unknown commands must encode final changes by physical address. The tail and the cheap prefix share one session footprint.
3. Constrain possible addresses with the family index. At small K, fix high ranks only on the union. An overlap can shrink this union.
4. Match the bound with a contiguous window, carrier groups and sequential backups. For each eligible group XOR selects the row. Unchanged anchors determine eligibility. Save the overwritten fields before reuse. Keep packets live through recovery. Charge physical slots in the family certificate.
5. Appendix B proves the integer price balance. The last affordable allocation has sufficiently close price even if the footprint is nonmonotone.

## Finite separation

Section 7 selects a maximum reachable pre-closing write set separately for each host, before choosing messages. Every later pre-closing write must remain in that set. This step requires access bounds after every history. The small-intersection code uses a mask inside that set. The complementary code stores exceptional high fields in reveal order. For a proposed footprint of 2,061 their combined normalized count is bounded by

$$
2^{75987}+2^{76029}+2^{76027}<2^{76032}.
$$

A 2,047-group scan stores 38 bits per group. The same 77,760-bit workspace thus separates the classes. This instance uses a different density from the symbolic example in Section 3.

## Machine-checked subset

| [Lean namespace](../proof/Capacity.lean) | Auditable entry points | Scope |
|---|---|---|
| Batch88 | twoBatches, finiteGap, witness | finite encodings and symbolic example under batch hypotheses |
| Groups88 | aggregate, uniqueTag | shift accounting and anchor predicate |
| Reaudit | maximal, fixedCover, cut | maximal history sets and restricted counting |
| Reaudit | exclusion, finiteLo, resumedLo, affordable | numerical exclusion, resumable interface and scan arithmetic |

Read the Batch and Resumable fields before reusing the theorems. Causal reveals, exact recovery, continuation and budget properties must hold for the program being modeled. The program-to-interface argument, full asymptotic interpolation, scanner register schedule and compiled execution remain mathematical or empirical work. [Expected output](../data/lean.txt) lists the axiom dependencies.
