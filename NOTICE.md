# Attribution and licences

QingCaiA, *Four triangles in a loose path have quota threshold of order k^(6/5)*, 13 December 2026. OpenAI Codex contributed mathematical research, derivation of the bounds, Lean proof development, testing, literature searches, writing, diagram and verification. No external peer review or priority certification is asserted.

* Code, scripts and configuration © 2026 QingCaiA under [MIT](LICENSE).
* Paper, figure, explanations and reports © 2026 QingCaiA under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/) ([legal text](https://creativecommons.org/licenses/by/4.0/legalcode.en)). Attribute QingCaiA, link the [source](https://github.com/QingCaiA/rainbow-loose-paths) and licence, and indicate changes.

## Code and mathematical provenance

The sole included project baseline is QingCaiA's [rainbow-cactus-chains, c63e5d4](https://github.com/QingCaiA/rainbow-cactus-chains/tree/c63e5d4c37aa4b33aa83ae88769b9818a56e77d0), MIT, © 2026 QingCaiA. Its MIT text is retained verbatim. The [baseline notice](https://github.com/QingCaiA/rainbow-cactus-chains/blob/c63e5d4c37aa4b33aa83ae88769b9818a56e77d0/NOTICE.md) records the cactus, windmill, friendship and cycle dependencies, all under the same MIT terms. The new paper uses and develops arguments from those CC BY 4.0 works. See [comparisons with sources](PRIORITY.md). No external research manuscript, dependency checkout or repository history is bundled.

The following 76 files in `Rainbow/` are unchanged Lean dependencies, including background results in those modules. Their theorems are not claimed anew.

~~~text
AnyBudget Bands Basic BigSpoke Blocks Bouquet Budget Bundle
Collision Connect Counts Cross Delete Double Embed EmbedDefs
EmbedGraph EmbedRings Energy Examples Exchange Family Finish Finite
Forcing Fork Frequency Fringe Graph Grow Guard Harmonic
Incidence ListBound Loads Local MassBound Medium ModuleColor Observer
PacketPlan Parameters Peel PeelEnds Prune Quotas Radial Rank
Realize Reserve Results Return Root Roots Rotate Row
Scale Screen Seed Separation Simultaneous SmallRow SplitOne Star
ThreeChain Threshold Trail TwoPalettes Upper UpperCuts UpperGrowth UpperPlan
UpperPotential UpperSplit Width Windmill
~~~

The 19 modules listed in [the new module index](CLAIMS.md) implement the new arguments, adaptations and applications. In particular Payments uses the packet accounting of Reserve, Mark and Paint adapt the edge counts of ModuleColor and Realize, Shared uses the junction argument of ThreeChain, and UpperPath uses the asymptotic comparison of Separation. Cost and Align develop the list and population arguments of Double and ListBound. Discord and Trade adapt the fixed-colour rectangle of Collision, the completion argument of Fork and the row sum of Exchange. Forced uses the counting and layering pattern of TwoPalettes and Forcing. Nine and Fringed adapt the labelling, forest and degree arguments of Seed, Family and Examples. New module names do not imply priority for their constituent lemmas.

The root imports and Audit.lean are updated. Replay.lean, verify.py, the package metadata and Git text rules are from the baseline. The independent demonstration and diagram are new. No code from the Google DeepMind formalization is used.

## Dependencies

Lean and Lake packages are external dependencies. No vendored toolchain, dependency source, dependency build cache or third-party formal proof from the literature search is included. [The package manifest](lake-manifest.json) pins all nine package revisions. The package checkouts retain their own license files.

| Dependency | License at the version used |
|---|---|
| Lean 4.19.0 | [Apache 2.0](https://github.com/leanprover/lean4/blob/v4.19.0/LICENSE) and [bundled notices](https://github.com/leanprover/lean4/blob/v4.19.0/LICENSES) |
| mathlib | [Apache 2.0](https://github.com/leanprover-community/mathlib4/blob/c44e0c8ee63ca166450922a373c7409c5d26b00b/LICENSE) |
| plausible | [Apache 2.0](https://github.com/leanprover-community/plausible/blob/77e08eddc486491d7b9e470926b3dbe50319451a/LICENSE) |
| LeanSearchClient | [Apache 2.0](https://github.com/leanprover-community/LeanSearchClient/blob/25078369972d295301f5a1e53c3e5850cf6d9d4c/LICENSE) |
| importGraph | [Apache 2.0](https://github.com/leanprover-community/import-graph/blob/e6a9f0f5ee3ccf7443a0070f92b62f8db12ae82b/LICENSE) |
| ProofWidgets | [Apache 2.0](https://github.com/leanprover-community/ProofWidgets4/blob/c4919189477c3221e6a204008998b0d724f49904/LICENSE) |
| aesop | [Apache 2.0](https://github.com/leanprover-community/aesop/blob/5d50b08dedd7d69b3d9b3176e0d58a23af228884/LICENSE) |
| Qq | [Apache 2.0](https://github.com/leanprover-community/quote4/blob/fa4f7f15d97591a9cf3aa7724ba371c7fc6dda02/LICENSE) |
| batteries | [Apache 2.0](https://github.com/leanprover-community/batteries/blob/f5d04a9c4973d401c8c92500711518f7c656f034/LICENSE) |
| Cli | [MIT](https://github.com/leanprover/lean4-cli/blob/02dbd02bc00ec4916e99b04b2245b30200e200d0/LICENSE) |
