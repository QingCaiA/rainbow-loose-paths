# Rainbow quota thresholds for four triangles in a loose path

[中文说明](README.zh-CN.md) · [Paper and proofs](PAPER.md) · [Statement index](CLAIMS.md) · [Literature and scope](PRIORITY.md) · [Kernel transcript](verification/check.txt)

The least order from which every list of colour quotas can be realized while avoiding a rainbow four-triangle path grows as $\Theta(k^{6/5})$. Any fixed sequence of leaf and isolated-vertex additions preserves this rate. For all longer paths the same construction gives a simultaneous $O(k^{6/5})$ upper bound.

This study proves a matching lower bound for four triangles. The [paired law for longer loose paths](https://github.com/QingCaiA/rainbow-triangle-ranks/tree/8cd2409708c495c7aba15f5596d6c73abad99b1d) gives the exact orders for fixed lengths beyond four.

![The marked construction allows only one middle edge in a rainbow subgraph.](junctions.svg)

In [Wu and Yan's Question 1.5](https://arxiv.org/pdf/2309.05606#page=2), $g(H,k)$ is the least $N$ such that for each $n\ge N$ and every vector of $k$ nonnegative integers summing to $\binom n2$, the edges of $K_n$ admit those exact labelled colour counts while avoiding a rainbow copy of $H$. If no such start exists the value is infinite. All target edges must be differently coloured. Copies need not be induced.

Let $T_m$ consist of the triangles on $2i,2i+1,2i+2$ for $0\le i<m$. The [previous three-triangle result](https://github.com/QingCaiA/rainbow-cactus-chains/tree/c63e5d4c37aa4b33aa83ae88769b9818a56e77d0) gave $\Theta((k^4/\ln k)^{1/3})$ for $T_3$. One extra triangle changes the power.

| Claim | Lean declaration in `Rainbow.Nested` |
|---|---|
| $k^{6/5}/L<g(T_4,k)\le201k^{6/5}$ for some positive integer $L$ and all sufficiently large $k$ | [four_order](Rainbow/OrderFour.lean#L63) |
| The same bounds for every fixed forest extension, with its own divisor | [extension_order](Rainbow/Fringed.lean#L82) |
| All positive $k$, all $m\ge4$, and strict asymptotic separation from $T_3$ | [upper](Rainbow/UpperPath.lean#L56) and [drop](Rainbow/UpperPath.lean#L71) |
| Every embedded $T_3$ in a single rainbow subgraph must use the same middle edge in the constructed colouring | [marked](Rainbow/UpperPath.lean#L23) and [common](Rainbow/Shared.lean#L14) |
| A partial list condition on triangles bounds incidences at designated vertices | [lowIncidence](Rainbow/Low.lean#L40) |
| Two large populations force two triangles with extendible remote ends | [crossing](Rainbow/Trade.lean#L92) |
| One realizable hard vector, before the colouring is known | [forceAt](Rainbow/Forced.lean#L82) and [vector](Rainbow/OrderFour.lean#L47) |

The upper proof uses decreasing prefixes of five widths. Every outside vertex spends its own marked colour on every rainbow triangle through it. Two junctions in one triangle then force a common global colour on the joining edge. The lower proof uses colour caps and local lists to compare **pairs** of small edges. It applies to arbitrary realizations. No classification of all graphs of degeneracy two is assumed or obtained.

## Verification

Use Git, Python 3.10 or later, and [elan](https://github.com/leanprover/elan). [lean-toolchain](lean-toolchain) specifies Lean 4.19.0, commit `6caaee842e94`. [lake-manifest.json](lake-manifest.json) pins all nine external package revisions including [mathlib](https://github.com/leanprover-community/mathlib4/tree/c44e0c8ee63ca166450922a373c7409c5d26b00b). From a fresh checkout with no package cache, run the following.

~~~sh
lake exe cache get Mathlib.Algebra.BigOperators.Group.Finset.Basic Mathlib.Algebra.BigOperators.Ring.Finset Mathlib.Algebra.Order.BigOperators.Group.Finset Mathlib.Analysis.SpecialFunctions.Log.Basic Mathlib.Analysis.SpecialFunctions.Pow.Real Mathlib.Data.Finset.Card Mathlib.Data.Finset.Max Mathlib.Data.Finset.Prod Mathlib.Data.Finset.Range Mathlib.Data.Finset.Union Mathlib.Data.Fintype.Basic Mathlib.Data.Fintype.Card Mathlib.Data.Nat.Choose.Basic Mathlib.Data.Nat.Find Mathlib.Data.Nat.Log Mathlib.Data.Nat.Sqrt Mathlib.Tactic.Linarith Mathlib.Tactic.Ring
python verify.py
python demo.py
~~~

If the pinned packages and their build products already exist, skip the fetch and use `python verify.py --packages PATH_TO_PACKAGES`. The archived check uses this mode with `--record`. The argument points to the parent of the nine checkouts. Git revisions and tracked changes are checked. No prebuilt project module is required. The executable used for the archived Python scripts was Python 3.12.14.

* [verify.py](verify.py) checks the source set and audit coverage, compiles all 96 project modules serially in a new empty directory with warnings as errors, and records input SHA-256 hashes.
* [Audit.lean](Audit.lean) reports types and individual axiom dependencies for 357 public named theorems and lemmas, prints the principal definitions and proof terms, and checks the transitive axiom union over the entire declaration set. The union contains only `propext`, `Classical.choice` and `Quot.sound`.
* [Replay.lean](Replay.lean) re-submits the project declarations to a fresh Lean environment containing only external imports. It rejects unsafe or partial declarations and project axioms, checks repeated theorem names for identity of types and proofs and checks the final environment for every name. [The log](verification/check.txt) reports 1,574 distinct declarations including 1,233 theorem declarations, with two identical repeats. Totals include reused dependencies in this repository. External packages and Lean itself form the base environment.
* [demo.py](demo.py) independently tests the payment schedule, nested small examples and the nine-label edge test. [Sample output](verification/examples.txt) is independent of the Lean proof.

QingCaiA · 13 December 2026. OpenAI Codex contributed mathematical research, formal proofs, verification, literature review and writing. No external peer review or global priority claim. [Code under MIT](LICENSE) · [Text and diagram under CC BY 4.0](https://creativecommons.org/licenses/by/4.0/) · [Attribution and dependency notices](NOTICE.md)
