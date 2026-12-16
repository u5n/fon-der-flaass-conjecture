# Changelog

## v2.0.0 · 2026-12-17

### Mathematical results

* **Exact all-order theorem (`Main.lean`):** Proved the exact maximum of $2\lvert\mathrm{FDF}(\Gamma)\rvert$ and exact minimum of $\lvert\mathcal{H}(\Gamma)\rvert$ for **every integer $N \ge 0$** (all three residue classes $3n, 3n+1, 3n+2$) using the frozen $3n$ proof and a shifted core argument for the other residue classes.
* **Sharpness, blow-up optimality, and quantitative density (`Construction.lean`, `ConstructionOptimal.lean`, `Asymptotic.lean`):** Proved attainment at every order $N \ge 0$ by the balanced cyclic tripartite blow-up, proved direct optimality among all cyclic blow-ups of arbitrary part sizes $(a,b,c)$, and derived the exact finite density bound $\lvert\mathcal{H}(\Gamma)\rvert / \binom{N}{3} \ge \frac{4}{9} - \frac{2}{3(N-2)}$ for $N \ge 3$ ($N_0(\varepsilon) = 2 + \lceil 2/(3\varepsilon) \rceil$).
* **All-order nonuniqueness (`Nonuniqueness.lean`):** Proved nonuniqueness of extremal $\vec{C}_4$-free oriented graphs for every $N \ge 4$ (`fdf_arc_nonuniqueness_all_N`) and nonuniqueness of extremal $3$-uniform hypergraphs for **every $N \ge 9$**—covering all three residue classes including $N = 10$—via hypergraph twin absence (`fdf_triple_nonuniqueness_all_N`).
* **Stability, nesting, and complete multipartite classification (`Dense.lean`, `Equality.lean`, `Nesting.lean`, `Perturbation.lean`, `MultipartiteClassification.lean`):**
  * Exact nonnegative-defect identity (`fdf_exact_difference`) and dense-regime equality structure for $M \ge \lfloor N^2/3 \rfloor$ (`fdf_dense_equality_structure`).
  * Ferrers nesting equivalence on complete multipartite shadows (`clean_iff_nested`) and complete characterization of balanced tripartite extremizers (`balanced_structure_iff`).
  * Quadratic local stability inequality (`perturbation`) and local shadow rigidity (`local_rigidity`) around balanced tripartitions without assuming $\vec{C}_4$-freeness.
  * Complete if-and-only-if classification of all $\vec{C}_4$-free extremizers of order $N \ge 7$ with complete multipartite shadow (`multipartite_equality_iff`).

### Formalization, manuscript, and verification

* Added **54 new modules** in `lean/FonDerFlaassV2/` while preserving all **75 frozen modules** under `lean/Conjectures/` plus `lean-toolchain` and `lake-manifest.json` byte-for-byte from `v1.0.0`.
* Shared the balanced construction and its count, the two flat-shadow estimates and the deficit bound on a core. The 54 modules now contain 8,745 lines. The independent cyclic bound and the finite checks remain in place.
* [`Audit.lean`](Audit.lean) checks 20 declarations. The separate audit covers three historical corollaries. The [report checker](verification/check.py) requires exactly the three distinct dependencies `propext`, `Classical.choice` and `Quot.sound` for each declaration. It rejects missing or repeated entries.
* Exported the proof dependencies of all 23 declarations and 10 additional results for [kernel replay](verification/kernel-replay.txt).
* In the [41-page paper](paper/fon-der-flaass-conjecture.pdf), separated reordering from balancing in the construction, restored the factor of two for missing cross-edges in Proposition 13.4 and detailed the one-sided Ferrers bound and the tail estimate in Theorem 13.5. Rebuilt the [standalone arXiv sources](arxiv-submission-v2.tar.gz) and verified the PDF from an isolated compilation.
* Unified the project citation under the Zenodo concept DOI. The archived [checksums and verification record](provenance/v1.0.0/) retain the upstream history of all 75 divisible-order modules.

## v1.0.0 · 2026-12-16

* Published the exact proof for all $n$ at orders $N = 3n$, establishing $2\lvert\mathrm{FDF}(\Gamma)\rvert \le n^2(5n-3)$, from `CGandGameEngineLearner/goldbach-proofs` PR #11745 (commit `7016e4f6e87b24c65607ad431047f56bdaade7a1`, verified by `leck 0.3.7`), together with isolated-vertex padding corollaries (`Corollaries.lean`), 27-page manuscript, and Zenodo version DOI [`10.5281/zenodo.25297851`](https://doi.org/10.5281/zenodo.25297851) (concept DOI [`10.5281/zenodo.25297850`](https://doi.org/10.5281/zenodo.25297850)).
