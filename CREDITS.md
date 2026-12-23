# Proof Provenance and Credits

## Frozen v1.0.0 foundation (orders divisible by three)

This repository preserves all **75 original Lean 4 source modules** (7,187 lines, 302,255 bytes), plus `lean-toolchain`, `lake-manifest.json`, and `LICENSE` (Apache-2.0), **byte-for-byte** from the upstream repository [`CGandGameEngineLearner/goldbach-proofs`](https://github.com/CGandGameEngineLearner/goldbach-proofs/tree/7016e4f6e87b24c65607ad431047f56bdaade7a1/lean/Conjectures/TuranHypergraphs) at merge commit `7016e4f6e87b24c65607ad431047f56bdaade7a1` and published tag `v1.0.0` (commit `689b7acef43a8f0c70736664a923ab9720a9a1ac`).

| Task ID | Contributor | Proof Commit | Merge Commit (PR #11745) | Accepted (UTC) | Modules |
|---|---|---|---|---|---:|
| `L-turan-hypergraphs-target-fon-der-flaass-conjecture` | `@u5n` | [`03b5065f`](https://github.com/CGandGameEngineLearner/goldbach-proofs/commit/03b5065f0f34d84d8b969410a6500db1286b9d9d) | [`7016e4f6`](https://github.com/CGandGameEngineLearner/goldbach-proofs/commit/7016e4f6e87b24c65607ad431047f56bdaade7a1) | 2026-12-16 10:48:19 UTC | 75 |

* **Upstream platform:** [`goldbach.tech`](https://www.goldbach.tech) (`turan-hypergraphs` roadmap)
* **Submission ID:** `32dce9bb705c21c0b8ceb41bf352b99df113136a`
* **Goldbach CI v4 job:** `job_ce4344678d032ee8e96ba7f7` · Actions Run `1797418017966127`
* **Independent kernel verifier (v1):** `leck 0.3.7` (`matches_goal: true`, 75/75 modules replayed in 46.587 s; historical verification records archived in [`provenance/v1.0.0/`](provenance/v1.0.0/))

## Version 2.0.0–2.2.0 unified all-order extension

The **56 modules** under `lean/FonDerFlaassV2/` establish the exact bound and attainment at every order $N \ge 0$ through a single unified all-order pipeline covering all three residue classes $s \in \lbrace 0, 1, 2 \rbrace$ (`unified_core_bound`, `fdf_exact_all_N`, with analytic large-core closure from $r \ge 15$ and 39 kernel-checked finite pairs for $2 \le r \le 14$), while leaving the 75 frozen v1.0.0 modules completely untouched. The quantitative density estimate applies from $N=3$, nonuniqueness from $N=4$ for orientations and $N=9$ for triple systems, the sharp eight-row realizability classification and labelled-triple-preserving balanced representation (in at most two explicit `TransferStep` moves, sharp across all directions on $K_{4,2,1}$) from $N=7$, and the self-conjugate Ferrers characterization and exact $2^n$ count on $K_{n,n,n}$ for every $n \ge 0$. The [local verification record](verification.json) covers the current build, all 32 axiom reports and the [kernel replay](verification/kernel-replay.txt) of 44 exported targets.

## Lean Pool optimizations

[Lean Pool PR #1456](https://github.com/LeanPool/lean-pool/pull/1456), opened by
`Vilin97`, ported the v2.1.2 development. The current proof adapts its
[integer interval traversal](https://github.com/LeanPool/lean-pool/blob/9461046e394d550d8b7c9b7228c3efccd5951271/LeanPool/FonDerFlaass/AllOrders/ShiftedCheck.lean)
and [lookup proof](https://github.com/LeanPool/lean-pool/blob/9461046e394d550d8b7c9b7228c3efccd5951271/LeanPool/FonDerFlaass/AllOrders/ShiftedFinite.lean)
under Apache-2.0. The four-vertex argument follows the port's use of local
triple conditions. The shared triple equivalence, the test for a whole range
of positive splits and the common Ferrers penalty calculation are described
in the [module guide](docs/modules.md).

## AI assistance disclosure

AI systems (`gpt-6.3-astra` via Codex and `gemini 4 neon` via Antigravity) assisted with mathematical exploration, Lean 4 formalization, adversarial auditing, and manuscript/repository preparation. No AI system is listed as a co-author; every theorem is machine-verified by the Lean 4.36.0 kernel under `--trust=0` and independently replayed by `con-ron --verified`, and full responsibility for the mathematical exposition and verification lies with the human author, Haozun Huang (`0009-0001-3656-0400`).
