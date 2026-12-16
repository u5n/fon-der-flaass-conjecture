# Proof provenance and credits

This standalone edition preserves all **75 Lean 4 source modules** (7,187 lines, 302,255 bytes), plus `lean-toolchain` and `lake-manifest.json`, **byte-for-byte** from the upstream repository [`CGandGameEngineLearner/goldbach-proofs`](https://github.com/CGandGameEngineLearner/goldbach-proofs/tree/7016e4f6e87b24c65607ad431047f56bdaade7a1/lean/Conjectures/TuranHypergraphs) at merge commit `7016e4f6e87b24c65607ad431047f56bdaade7a1`.

All 75 modules belong to a single self-contained submission with **zero** imports from any other `Conjectures.*` contribution:

| Task ID | Contributor | Proof Commit | Merge Commit (PR #11745) | Accepted (UTC / Beijing) | Modules |
|---|---|---|---|---|---:|
| `L-turan-hypergraphs-target-fon-der-flaass-conjecture` | `@u5n` | [`03b5065f`](https://github.com/CGandGameEngineLearner/goldbach-proofs/commit/03b5065f0f34d84d8b969410a6500db1286b9d9d) | [`7016e4f6`](https://github.com/CGandGameEngineLearner/goldbach-proofs/commit/7016e4f6e87b24c65607ad431047f56bdaade7a1) | 2026-12-16 10:48:19 UTC / 18:48:19 CST | 75 |

## Upstream verification metadata

- **Platform:** [`goldbach.tech`](https://www.goldbach.tech) (`turan-hypergraphs` roadmap)
- **Submission ID:** `32dce9bb705c21c0b8ceb41bf352b99df113136a`
- **Goldbach CI v4 job:** `job_ce4344678d032ee8e96ba7f7`
- **Actions Run:** `1797418017966127`
- **Independent kernel verifier:** `leck 0.3.7` (`matches_goal: true`, 75/75 modules replayed in 46.587 s)
- **Axioms:** `propext`, `Classical.choice`, `Quot.sound`

## AI assistance disclosure

During proof discovery and Lean 4 formalization, the AI system `gpt-6.3-astra` (via `Codex 0.172.0-alpha.2`) was used as an assistant. No AI system is listed as a co-author; all formal statements and proofs are machine-checked in Lean 4 and reviewed by the human author.

## Packaging additions

The 75 files under `lean/Conjectures/TuranHypergraphs/` as well as `lean-toolchain`, `lake-manifest.json`, and `LICENSE` (Apache-2.0) are byte-for-byte unchanged from upstream commit `7016e4f6e87b24c65607ad431047f56bdaade7a1`. Standalone packaging files added in this repository are `lakefile.toml`, `Results.lean`, `Audit.lean`, `Corollaries.lean`, `README.md`, `CREDITS.md`, `CITATION.cff`, `sources.json`, `verification.json`, `SHA256SUMS`, `.github/workflows/verify.yml`, and the manuscript under `paper/`.
