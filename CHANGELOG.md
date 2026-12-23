# Changelog

## v2.2.2 · 2026-12-23

* Shorten the [paper](paper/fon-der-flaass-conjecture.pdf) from 29 to 24 pages at the same font size and margins. All 28 theorem, proposition, lemma and corollary statements and all 109 label numbers are unchanged. The arXiv sources reproduce the PDF byte for byte.
* Update Section 8.3 and Table 2 to reflect the new interval test. Of 8,985 candidate positive splits, 379 require individual tests and 74 of these require a second tangent test.
* Verify that the 32 audited declarations still depend on exactly the three standard axioms. The internal finite certificate now uses both `propext` and `Quot.sound`. All three replay checkers accept the new export of 44 targets.

* Share the three-vertex criterion across the covering, nonuniqueness and transfer proofs. A transfer now uses the incoming class of the moved vertex to preserve labelled triples.
* Check all 39 finite parameter pairs by kernel reduction. A common tangent bound eliminates entire intervals of positive splits before the remaining splits are checked individually.
* Use one column count and one sum over a final segment for both excluded Ferrers rows. All 56 all-order modules now use the default heartbeat and recursion limits.

## v2.2.1 · 2026-12-22

### Refined asymptotic comparison (independent blow-ups and certificate margins)

* **Manuscript (`paper/main.tex` §§1, 10.2; 29 pages):** Replaced the unoptimized finitary threshold comparison against Bettens (2026) with a direct analysis of uniform independent blow-ups $\Gamma[k]$, showing $|\mathrm{FDF}(\Gamma[k])| = k^3|\mathrm{FDF}(\Gamma)| + Mk\binom{k}{2}$ and the resulting universal finite inequality $2|\mathrm{FDF}(\Gamma)| + M \le \frac{5}{27}N^3$ (matching $B_{3n}$ for $M \ge 3n^2 - 1$ while leaving a residual $N^2/3 - M + O(N)$ in sparser/non-divisible regimes), alongside a comparison with Proposition 9.2 and Theorem 1.1. Rebuilt deterministic 29-page PDF (`0` warnings, `0` overfull/underfull boxes) and isolated `arxiv-submission-v2.tar.gz` with byte-for-byte match.
* **Historical and comparison notes (`docs/historical-note.md`, `docs/bettens-comparison.md`, `README.md`, `llms.txt`):** Removed overstated universal $\Omega(N^2)$-gap wording; documented the three progressively sharper blow-up density constants ($5/3$, $10/9$, $(1+\sqrt{21})/6$) and the unformalized derivation from unused margins in Bettens's archived order-six and 207-piece bridge certificates ($2F \le \frac{5}{27}N^3 - \frac{1}{3}N^2 + 42N$, recovering the sharp $2/(3N)$ leading density constant up to an $O(N)$ finite triple-count allowance). Zero Lean source files were modified.

## v2.2.0 · 2026-12-22

### Unified all-order proof ($s \in \lbrace 0, 1, 2 \rbrace$, $r \ge 15$ analytic) and 29-page manuscript

* **Single unified proof pipeline across all three residue classes (`lean/FonDerFlaassV2/`, 21 modules simplified, net $-284$ lines):**
  * Replaced the separate $N = 3n$ vs.\ shifted $N \not\equiv 0 \pmod 3$ pipelines with one uniform all-order proof (`FonDerFlaassV2.unified_core_bound`, `fdf_exact_all_N`), while preserving all **75 frozen v1.0.0 modules** under `lean/Conjectures/`, `lean-toolchain`, `lake-manifest.json`, and `provenance/v1.0.0/` byte-for-byte.
  * Strengthened positive-core selection (`ShiftedBest.lean`) to maximize $p = \alpha\beta - e$ and minimize $R = \alpha + \beta$ among maximizers, yielding strict degree caps $\delta_v \le \beta - 1$ on $A$ and $\alpha - 1$ on $B$ and unifying the shadow bounds ($U_1, U_2$) with $v = R - 2s + 1$ across all $s \in \lbrace 0, 1, 2 \rbrace$.
  * Replaced the depth-7 recursive error-deletion bound with a 6-line **One-Neighborhood Averaging Lemma** (`ShiftedDeletion.lean`, `shifted_neighborhood`), replaced the 12 finite checks for $1 \le t \le 3$ in `ShiftedTiny.lean` with a direct algebraic proof, and unified First Rational Crossing across all $s \in \lbrace 0, 1, 2 \rbrace$ (`ShiftedNoCore.lean`).
  * Lowered the analytic large-core threshold from $r \ge 40/41$ down to **$r \ge 15$** uniformly across all $s \in \lbrace 0, 1, 2 \rbrace$ via a $-Rk/2$ side saving and one cubic chord identity (`ShiftedLarge.lean`, `ShiftedScalar.lean`), shrinking the kernel-checked finite regime to **$39$ shift–threshold pairs** ($2 \le r \le 14$, $1{,}373$ rows, $10{,}844$ positive-$`k`$ tuples, **$0$ manual exceptions**; `ShiftedFinite.checked` depends only on `propext`).
* **Journal-grade 29-page manuscript ([`paper/fon-der-flaass-conjecture.pdf`](paper/fon-der-flaass-conjecture.pdf)):** Rewrote `paper/main.tex` from 43 pages down to **29 pages** (unchanged 11pt `amsart`, 1.05in margins) through clarity-preserving mathematical simplifications (direct unordered triple identity, unified discharging credit $\gamma \in [1, 2]$, probabilistic weighted extension, one-sided Ferrers bound, edge-neighborhood clone drift, merged Theorem 9.5), incorporating the concise 1988-vs.-2010 historical clarification in Section 1 and resolving every finding of an independent adversarial referee audit (`0` errors, `0` warnings, `0` overfull/underfull boxes; byte-for-byte reproducible isolated compilation of `arxiv-submission-v2.tar.gz`).
* **Fresh clean build and multi-kernel replay:** Rebuilt all 131 modules from scratch (`0` warnings in all 56 v2 modules), re-ran `lake env lean --trust=0 Audit.lean` and `Corollaries.lean` (32/32 audited declarations strictly `[propext, Classical.choice, Quot.sound]`), and replayed all **44 exported targets** (`10,664` theorem records) through `leanchecker`, `leanchecker-paranoid`, and `con-ron --verified` (`14,817` declarations).
* **Primary-source historical documentation:** Added [`docs/historical-note.md`](docs/historical-note.md) documenting Fon-Der-Flaass's original 1988 exact finite problem (`Mat. Zametki` 44:4, pp. 546–550) versus Razborov's 2010–2011 asymptotic reformulation.

## v2.1.2 · 2026-12-18

### Complete structural formalization and adversarial red-team hardening

* **Zero remaining prose seams in `BalancedRepresentation.lean`:** Added explicit `TransferStep` and `ReachableInAtMostTwoTransfers` predicates directly into the statement of `balanced_representation_of_multipartite_extremizer`; strengthened `two_moves_needed_at_7` via `tripartiteClasses_perm_of_nonempty` to rule out both 0 moves and any single `TransferStep` in any direction on $K_{4,2,1}$; and fully formalized Remark 9.8 via `balanced_mul3_self_conjugate_ferrers`, `selfConjFerrers_is_extremizer`, and `card_selfConjFerrers` (exact $2^n$ count of self-conjugate Ferrers diagrams inside $n \times n$).
* **Paper precision fixes from independent red-team audit (`paper/main.tex`):** Made Remark 9.8 fully self-contained; corrected Case 1 of Lemma 5.1 at $v_0 = t$ ($H_0(G) = -tE_2 - E_3 \le 0$ rather than $= 0$, resolving $K_{2,2,1,1}$); removed the premature $z \in \{1, 2\}$ restriction in the $r < s$ branch of Theorem 9.5; fixed Section 8 equation/bound citations and Table 3 `Fdf.` namespace prefixes; and updated the Gemini model version disclosure to `gemini 4 neon`.
* **Multi-kernel verification and audit script hardening:** Expanded `Audit.lean` to **29 declarations** (**32 audited declarations** total with `Corollaries.lean`), replayed all 43 exported targets (10,721 theorem records) through `leanchecker`, `leanchecker-paranoid`, and the independent Rust kernel checker `con-ron --verified` (14,867 declarations), hardened `verification/check.py` against comment-split imports and malformed/missing `#check` axiom reports, and synchronized the `paper` block of `verification.json` with byte-for-byte reproducible isolated PDF compilation.

## v2.1.1 · 2026-12-17

### Manuscript unification and repository polish

* **Unified 10-section manuscript architecture ([43-page paper](paper/fon-der-flaass-conjecture.pdf)):** Merged the previously separate divisible-order (§§2–8) and shifted-order (§§9–12) expositions into a single cohesive all-order framework built on one consistent global notation ($h = \lceil N/3 \rceil$, $s = 3h - N \in \lbrace 0, 1, 2 \rbrace$, $t = N - 2h = h - s$, $R = \alpha + \beta$, $r = h - c = R - s$, unordered $O(S)$, and $Q_0(r) = r(r-1)(2r-1)/3$) from Section 2 through Section 9, eliminating all mid-paper notation shifts and expanding the shifted-core arguments to match the full exposition style.
* **Clean mathematical prose and centralized Lean cross-reference:** Removed all 168 inline parenthetical Lean identifier tags (including module-private helper references) from the mathematical text and consolidated the mapping of all major theorems, corollaries, and propositions to public Lean declarations into a single cross-reference table (Table 3, Section 10).
* **Typography, standalone arXiv archive, and links:** Rebuilt [paper/fon-der-flaass-conjecture.pdf](paper/fon-der-flaass-conjecture.pdf) and [arxiv-submission-v2.tar.gz](arxiv-submission-v2.tar.gz) with zero LaTeX warnings and zero overfull/underfull boxes (verified by isolated compilation), synchronized section/theorem numbers across `README.md`, `llms.txt`, `paper/blueprint.md`, and `.zenodo.json`, and added the canonical Hexagon preprint link (`https://hexagonmath.org/2612.03388`). Zero Lean source files were modified (`verification.json` and all 131 modules remain unchanged).

## v2.1.0 · 2026-12-17

### Mathematical results

* **Sharp realizability and exact losses on the ten multipartite shadows (`MultipartiteRealizability.lean`):** Resolved the realizability question left open after Theorem 13.5 in `v2.0.0`. For every $h = \lceil N/3 \rceil \ge 3$, proved that precisely **eight** of the ten algebraically admissible tripartite offset rows are realizable at $2\lvert\mathrm{FDF}(\Gamma)\rvert = B_N$ via explicit Ferrers-reversal Constructions I and II (`realizableSizePatterns_realized`), while the remaining two rows incur exact minimum losses of **one** triple on $(1,1,-2)$ (`excluded_row_11m2_sharp`, $\min D_h = 4$, attained by Construction III) and **two** triples on $(2,-2,-2)$ (`excluded_row_2m2m2_sharp`, $\min D_h = 6$, attained by Construction IV). Upgraded the complete multipartite classification to the sharp eight-row iff statement `multipartite_equality_realizable_iff`.
* **Labelled-triple-preserving balanced representation (`BalancedRepresentation.lean`):** Proved that every clean complete multipartite extremizer $\Gamma$ of order $N \ge 7$ admits a clean orientation $\Gamma'$ on a **balanced** complete tripartite shadow on the **same** labelled vertex set with $\mathrm{FDF}(\Gamma') = \mathrm{FDF}(\Gamma)$ (`balanced_representation_of_multipartite_extremizer`), constructed via at most two single-vertex uniform transfer moves (`transferVertex_FDF_eq`). Proved two-move sharpness for these transfer moves on an explicit clean extremizer of $K_{4,2,1}$ at $N = 7$ (`two_moves_needed_at_7`), and noted the corollary identifying the complementary $(3,4)$-graphs $\mathcal{H}(\Gamma)$ of all complete multipartite extremizers at $N = 3n \ge 9$ with Kostochka systems via Fon-Der-Flaass (1988, Theorem 2).

### Formalization, manuscript, and verification

* Added **2 purely incremental Lean 4 modules** (`lean/FonDerFlaassV2/MultipartiteRealizability.lean` and `lean/FonDerFlaassV2/BalancedRepresentation.lean`) with **0 warnings** (`131` modules total: `75` frozen + `56` v2), leaving all **75 frozen v1.0.0 modules**, all **54 existing v2.0.0 modules** (apart from imports and module documentation in `Main.lean`), `lean-toolchain`, and `lake-manifest.json` unchanged.
* Expanded [`Audit.lean`](Audit.lean) from 20 to **26 audited declarations** (`29` audited declarations total including [`Corollaries.lean`](Corollaries.lean)), all depending strictly on `propext`, `Classical.choice`, and `Quot.sound`, and re-verified full clean `lake build`, `--trust=0`, and independent kernel replay (`leanchecker` and `leanchecker-paranoid` over all 40 exported targets).
* Updated the [44-page paper](paper/fon-der-flaass-conjecture.pdf) (Theorems 13.6 and 13.7, Table 2, Remark 13.8, Section 14) and rebuilt the [standalone arXiv sources](arxiv-submission-v2.tar.gz) with byte-for-byte isolated PDF match and zero LaTeX warnings or overfull/underfull boxes.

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
