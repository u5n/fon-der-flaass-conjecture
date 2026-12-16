# Proof Provenance and Credits

## Frozen v1.0.0 foundation (orders divisible by three)

This repository preserves all **75 original Lean 4 source modules** (7,187 lines, 302,255 bytes), plus `lean-toolchain`, `lake-manifest.json`, and `LICENSE` (Apache-2.0), **byte-for-byte** from the upstream repository [`CGandGameEngineLearner/goldbach-proofs`](https://github.com/CGandGameEngineLearner/goldbach-proofs/tree/7016e4f6e87b24c65607ad431047f56bdaade7a1/lean/Conjectures/TuranHypergraphs) at merge commit `7016e4f6e87b24c65607ad431047f56bdaade7a1` and published tag `v1.0.0` (commit `689b7acef43a8f0c70736664a923ab9720a9a1ac`, Zenodo DOI `10.5281/zenodo.25297851`).

| Task ID | Contributor | Proof Commit | Merge Commit (PR #11745) | Accepted (UTC) | Modules |
|---|---|---|---|---|---:|
| `L-turan-hypergraphs-target-fon-der-flaass-conjecture` | `@u5n` | [`03b5065f`](https://github.com/CGandGameEngineLearner/goldbach-proofs/commit/03b5065f0f34d84d8b969410a6500db1286b9d9d) | [`7016e4f6`](https://github.com/CGandGameEngineLearner/goldbach-proofs/commit/7016e4f6e87b24c65607ad431047f56bdaade7a1) | 2026-12-16 10:48:19 UTC | 75 |

* **Upstream platform:** [`goldbach.tech`](https://www.goldbach.tech) (`turan-hypergraphs` roadmap)
* **Submission ID:** `32dce9bb705c21c0b8ceb41bf352b99df113136a`
* **Goldbach CI v4 job:** `job_ce4344678d032ee8e96ba7f7` · Actions Run `1797418017966127`
* **Independent kernel verifier (v1):** `leck 0.3.7` (`matches_goal: true`, 75/75 modules replayed in 46.587 s; historical verification records archived in [`provenance/v1.0.0/`](provenance/v1.0.0/))

## Version 2.0.0 all-order extension

Version 2.0.0 adds **54 new Lean 4 modules** under `lean/FonDerFlaassV2/` extending the exact bound, attainment, complementary Turán $(3,4)$-graph bound, quantitative density, all-order nonuniqueness, Ferrers nesting equivalence, local quadratic shadow rigidity, and complete multipartite classification to every order $N \ge 0$, verified locally and in GitHub Actions via `lake build` and `lake env lean --trust=0 Audit.lean` with strictly `[propext, Classical.choice, Quot.sound]`.

## AI assistance disclosure

AI systems (`gpt-6.3-astra` via Codex and Antigravity/Gemini) assisted with mathematical exploration, Lean 4 formalization, synthesis of structural extensions, and manuscript/repository preparation. No AI system is listed as a co-author; every theorem is machine-verified by the Lean 4.36.0 kernel under `--trust=0`, and full responsibility for the mathematical exposition and verification lies with the human author, Haozun Huang (`0009-0001-3656-0400`).
