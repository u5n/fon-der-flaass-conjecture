# Exact Fon-Der-Flaass Bounds at Every Order

[![Verify Lean 4 Proof](https://github.com/u5n/fon-der-flaass-conjecture/actions/workflows/verify.yml/badge.svg)](https://github.com/u5n/fon-der-flaass-conjecture/actions/workflows/verify.yml)
[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25297850.svg)](https://doi.org/10.5281/zenodo.25297850)
[![License: Apache-2.0](https://img.shields.io/badge/License-Apache_2.0-blue.svg)](LICENSE)
[![Paper PDF](https://img.shields.io/badge/Paper-PDF%20(40%20pp.)-b31b1b.svg)](paper/fon-der-flaass-conjecture.pdf)

Standalone, byte-for-byte reproducible Lean 4 formalization and companion `amsart` mathematical paper ([PDF](paper/fon-der-flaass-conjecture.pdf) · [LaTeX](paper/main.tex) · [arXiv tarball](arxiv-submission-v2.tar.gz) · [Module guide](docs/modules.md) · [Blueprint](paper/blueprint.md)) by **Haozun Huang** ([ORCID](https://orcid.org/0009-0001-3656-0400)) proving the **1988 Fon-Der-Flaass conjecture** for Turán's $(3,4)$-problem in **exact finite form for every integer $N \ge 0$**, together with attainment, quantitative density, all-order nonuniqueness, Ferrers nesting equivalence, local quadratic shadow rigidity, and a complete classification of complete multipartite extremizers for $N \ge 7$.

All **75 original Lean 4 modules** (7,187 lines) from `v1.0.0` (which settled orders divisible by three) are preserved **byte-for-byte** under [`lean/Conjectures/`](lean/Conjectures/). Version `v2.0.0` adds **54 new modules** under [`lean/FonDerFlaassV2/`](lean/FonDerFlaassV2/) (129 modules total), verified with Lean `4.36.0` (`--trust=0`) using **strictly the three standard axioms** (`propext`, `Classical.choice`, `Quot.sound`) and **zero** flag algebras, SDP certificates, or `native_decide` axioms.

---

## Exact Bounds and Attainment

Let $\Gamma$ be an oriented graph (loopless, at most one arc per unordered pair) on $N$ vertices with no **induced** directed $4$-cycle $\vec{C}_4$. Define its Fon-Der-Flaass $K_4^{(3)}$-free $3$-graph

```math
\mathrm{FDF}(\Gamma) := \Bigl\{ e \in \binom{V(\Gamma)}{3} : \Gamma[e] \text{ has no isolated vertex and no vertex of out-degree } 2 \Bigr\},
```

and its complementary Turán $(3,4)$-graph $\mathcal{H}(\Gamma) := \binom{V(\Gamma)}{3} \setminus \mathrm{FDF}(\Gamma)$ (every $4$-set spans at least one edge of $\mathcal{H}(\Gamma)$, proved in [`Cover.lean`](lean/FonDerFlaassV2/Cover.lean)).

### Exact All-Order Theorem ([`Main.lean`](lean/FonDerFlaassV2/Main.lean))

For every integer $N \ge 0$ (write $n = \lfloor N/3 \rfloor$) and every $\vec{C}_4$-free oriented graph $\Gamma$ on $N$ vertices,

| Order $N$ | Exact upper bound on $2\lvert\mathrm{FDF}(\Gamma)\rvert$ | Exact lower bound on $\lvert\mathcal{H}(\Gamma)\rvert$ |
|---|---:|---:|
| $3n$ | $n^2(5n - 3)$ | $n(n - 1)(2n - 1)$ |
| $3n + 1$ | $n(5n^2 + 2n - 1)$ | $n^2(2n - 1)$ |
| $3n + 2$ | $n(n + 1)(5n + 2)$ | $n^2(2n + 1)$ |

Both bounds are **attained at every order $N \ge 0$** by partitioning $V$ into three independent parts of sizes $\lfloor(N+2)/3\rfloor$, $\lfloor(N+1)/3\rfloor$, and $\lfloor N/3\rfloor$ and orienting all cross pairs cyclically ([`Construction.lean`](lean/FonDerFlaassV2/Construction.lean)); this partition is also directly proved optimal among all three-part cyclic blow-ups ([`ConstructionOptimal.lean`](lean/FonDerFlaassV2/ConstructionOptimal.lean)).

### Quantitative Density Corollary ([`Asymptotic.lean`](lean/FonDerFlaassV2/Asymptotic.lean))

For every $N \ge 3$ and every $\vec{C}_4$-free oriented graph $\Gamma$ on $N$ vertices,

```math
\frac{\lvert\mathcal{H}(\Gamma)\rvert}{\binom{N}{3}} \ge \frac{4}{9} - \frac{2}{3(N - 2)}.
```

In particular, for every real $\varepsilon > 0$, density at least $4/9 - \varepsilon$ holds unconditionally for all

```math
N \ge 2 + \left\lceil \frac{2}{3\varepsilon} \right\rceil.
```

> **Scope note:** These theorems settle the 1988 Fon-Der-Flaass conjecture completely at every finite order and rule out every counterexample to Turán's $(3,4)$-conjecture within the Fon-Der-Flaass family. Turán's 1941 conjecture for arbitrary general $K_4^{(3)}$-free $3$-graphs remains open.

---

## Stability, Nonuniqueness, and Extremal Structure

* **All-order nonuniqueness ([`Nonuniqueness.lean`](lean/FonDerFlaassV2/Nonuniqueness.lean)):** Reversing a single transversal directed triangle in the balanced cyclic construction preserves the shadow, all out-degrees, and the exact FDF count. This yields **nonisomorphic extremal oriented graphs for every $N \ge 4$** (`fdf_arc_nonuniqueness_all_N`) and **nonisomorphic extremal $3$-uniform hypergraphs for every $N \ge 9$**—all three residue classes, including $N = 10$—via hypergraph twin absence (`fdf_triple_nonuniqueness_all_N`).
* **Dense-regime defect identity ([`Dense.lean`](lean/FonDerFlaassV2/Dense.lean), [`Equality.lean`](lean/FonDerFlaassV2/Equality.lean)):** Without even assuming $\vec{C}_4$-freeness, every oriented graph with at least $\lfloor N^2/3 \rfloor$ arcs satisfies $2\lvert\mathrm{FDF}(\Gamma)\rvert \le B_N$; equality forces exactly $\lfloor N^2/3 \rfloor$ arcs, a complete multipartite shadow with part sizes in $\lbrace n, n+1 \rbrace$, and out-degrees in $\lbrace n, n+1 \rbrace$ (`fdf_dense_equality_structure`).
* **Ferrers nesting equivalence ([`Nesting.lean`](lean/FonDerFlaassV2/Nesting.lean)):** On any complete multipartite shadow, $\vec{C}_4$-freeness is equivalent to Ferrers nesting of out-neighborhoods between every pair of parts (`clean_iff_nested`). On a balanced complete tripartite shadow, being clean and extremal is equivalent to Ferrers nesting together with every out-degree in $\lbrace \lceil N/3 \rceil - 1, \lceil N/3 \rceil \rbrace$ (`balanced_structure_iff`).
* **Quadratic local stability and shadow rigidity ([`Perturbation.lean`](lean/FonDerFlaassV2/Perturbation.lean)):** Without assuming $\vec{C}_4$-freeness, comparing any oriented graph against a balanced tripartition $p$ yields an explicit quadratic perturbation inequality in the vertex edit degrees $d_v^{\mathrm{ed}}$ (`perturbation`). In particular, if $d_v^{\mathrm{ed}} < N - 2\lceil N/3 \rceil$ for every vertex $v$, attaining $2\lvert\mathrm{FDF}(\Gamma)\rvert = B_N$ forces the entire shadow to equal the complete tripartite graph of $p$ (`local_rigidity`).
* **Complete multipartite classification for $N \ge 7$ ([`MultipartiteClassification.lean`](lean/FonDerFlaassV2/MultipartiteClassification.lean)):** For every $N \ge 7$ and every $\vec{C}_4$-free orientation $\Gamma$, having a complete multipartite shadow and attaining $2\lvert\mathrm{FDF}(\Gamma)\rvert = B_N$ holds **if and only if** the nonadjacency classes form **exactly three** nonempty parts $a \ge b \ge c \ge 1$ whose offsets $(a-h, b-h, c-h)$ from $h = \lceil N/3 \rceil$ belong to the exact ten-entry residue table below, with out-degree dispersion $D_h(\Gamma) = 2$ if $c = h - 2$ and $D_h(\Gamma) = 0$ otherwise (`multipartite_equality_iff`).

| $N \bmod 3$ | Allowed offsets $(a - h, b - h, c - h)$ from $h = \lceil N/3 \rceil$ |
|---|---|
| $0$ | $(0,0,0)$, $(1,0,-1)$, $(1,1,-2)$ |
| $1$ | $(0,-1,-1)$, $(0,0,-2)$, $(1,-1,-2)$, $(2,-2,-2)$ |
| $2$ | $(0,0,-1)$, $(1,-1,-1)$, $(1,0,-2)$ |

---

## Historical Progress and Comparison

| Year | Author(s) | Lower bound on $\lvert\mathcal{H}(\Gamma)\rvert / \binom{N}{3}$ | Regime | Method |
|---|---|---:|---|---|
| 1988 | Fon-Der-Flaass | $\frac{3}{7}(1 - o(1)) \approx 0.4286$ | Asymptotic | Elementary counting |
| 2011 | Razborov | $\frac{7}{16}(1 - o(1)) = 0.4375$ | Asymptotic | Flag algebras ($\frac{4}{9}$ conditionally) |
| 2025 | Phan (`arXiv:2507.17666`) | $\frac{7}{16}(1 - o(1)) = 0.4375$ | Asymptotic | Elementary averaging |
| Nov 2026 | Bettens (`doi:10.5281/zenodo.24508905`, preprint) | $\frac{4}{9} - o(1)$ | Asymptotic | Oriented flag algebras, SDP, Lean 4 (22 `native_decide` axioms) |
| Dec 2026 | Huang (`v1.0.0`, `doi:10.5281/zenodo.25297851`) | Exact at $N = 3n$: $2n^3 - 3n^2 + n$ | Finite $3n$ + padding | Pure combinatorial structure (`CoordCore` + `Clone` + `Ferrers`) |
| **Dec 2026** | **Huang (`v2.0.0`, this repository)** | **Exact at every $N \ge 0$; density $\ge \frac{4}{9} - \frac{2}{3(N-2)}$** | **Exact finite (all $N$) + structure** | **Uniform shifted core + rational boundary + stability and classification (pure kernel, 0 `native_decide`)** |

See [`docs/bettens-comparison.md`](docs/bettens-comparison.md) for primary-source verification notes comparing Bettens (2026) and this formalization.

---

## Lean Entry Points and Independent Verification

Import `FonDerFlaassV2.Main` (all declarations below live in namespace `FonDerFlaassV2`; see [`Results.lean`](Results.lean) and [`docs/modules.md`](docs/modules.md)).

| Declaration | Role |
|---|---|
| `fdf_exact_all_N`, `fdf_exact_all_N_card` | Exact all-order upper bound ($N \ge 0$) |
| `fdf_exact_sharp_all_N`, `cyclic_upper_bound` | Balanced cyclic attainment and blow-up optimality |
| `turan34_exact_all_N`, `turan34_exact_sharp_all_N` | Exact complementary $(3,4)$-graph lower bound and attainment |
| `turan34_asymptotic_all_N` | Quantitative density $\ge \frac{4}{9} - \varepsilon$ for $N \ge 2 + \lceil 2/(3\varepsilon) \rceil$ |
| `fdf_arc_nonuniqueness_all_N`, `fdf_triple_nonuniqueness_all_N` | Nonisomorphic extremal orientations ($N \ge 4$) and $3$-graphs ($N \ge 9$) |
| `fdf_dense_equality_structure` | Exact equality structure for $M \ge \lfloor N^2/3 \rfloor$ |
| `clean_iff_nested`, `balanced_structure_iff` | Ferrers nesting equivalence on complete multipartite / balanced shadows |
| `perturbation`, `fdf_exact_near_balanced`, `local_rigidity` | Quadratic local stability and shadow rigidity around balanced tripartitions |
| `multipartite_rigidity`, `multipartite_equality_iff` | Complete if-and-only-if classification of multipartite extremizers ($N \ge 7$) |

Toolchain: **Lean `4.36.0`** · pinned **Mathlib [`fc4f59e5`](https://github.com/leanprover-community/mathlib4/tree/fc4f59e577feb1a4956671bc04ac18aaaf8cd842)** (locked in [`lean-toolchain`](lean-toolchain) and [`lake-manifest.json`](lake-manifest.json); do **not** run `lake update`).

```sh
python3 verification/check.py
lake exe cache get
lake build
lake env lean --trust=0 Audit.lean
```

[`Audit.lean`](Audit.lean) independently restates both the frozen $3n$ theorem and the exact all-order theorem using only core Lean and Mathlib `Finset` primitives (zero custom predicates), checks definitional equality, and verifies via `#print axioms` that all 20 headline declarations (plus all 3 historical corollaries in [`Corollaries.lean`](Corollaries.lean)) depend strictly on `[propext, Classical.choice, Quot.sound]`.

---

## Provenance, Integrity, and Citation

* **Frozen v1 foundation (75 modules, 7,187 lines):** Byte-for-byte identical to `v1.0.0` (commit `689b7acef43a8f0c70736664a923ab9720a9a1ac`) and upstream [`CGandGameEngineLearner/goldbach-proofs`](https://github.com/CGandGameEngineLearner/goldbach-proofs) PR #11745 merge commit [`7016e4f6e87b24c65607ad431047f56bdaade7a1`](https://github.com/CGandGameEngineLearner/goldbach-proofs/commit/7016e4f6e87b24c65607ad431047f56bdaade7a1) (`leck 0.3.7` independent kernel replay archived in [`provenance/v1.0.0/`](provenance/v1.0.0/)).
* **v2 extension (54 modules, `lean/FonDerFlaassV2/`):** Zero occurrences of `sorry`, `admit`, `axiom`, `opaque`, `unsafe`, `partial`, `native_decide`, `bv_decide`, `ofReduceBool`, or `implemented_by`; zero external `Conjectures.*` imports.
* **Independent small-order checks:** [`docs/phase0.md`](docs/phase0.md) and [`verification/phase0/`](verification/phase0/) (exact enumeration through $N = 6$ and search/MILP at $N = 7, 8$; no numerical output enters any Lean proof).
* **Manifests and logs:** [`SHA256SUMS`](SHA256SUMS) · [`sources.json`](sources.json) · [`verification.json`](verification.json) · [`CREDITS.md`](CREDITS.md) · [`CHANGELOG.md`](CHANGELOG.md) · [`LICENSE`](LICENSE) (Apache-2.0).

* **Zenodo Concept DOI (all versions):** [`10.5281/zenodo.25297850`](https://doi.org/10.5281/zenodo.25297850)
* **Zenodo `v1.0.0` DOI:** [`10.5281/zenodo.25297851`](https://doi.org/10.5281/zenodo.25297851)

See [`CITATION.cff`](CITATION.cff) or cite via BibTeX:

```bibtex
@misc{Huang2026FonDerFlaass,
  author       = {Huang, Haozun},
  title        = {Exact {F}on-{D}er-{F}laass Bounds at Every Order: Attainment, Stability, and Extremal Structure},
  year         = {2026},
  month        = dec,
  publisher    = {Zenodo},
  doi          = {10.5281/zenodo.25297850},
  url          = {https://doi.org/10.5281/zenodo.25297850},
  howpublished = {Standalone Lean 4 formalization and preprint, \url{https://github.com/u5n/fon-der-flaass-conjecture}},
  note         = {Version 2.0.0. Verified in Lean 4.36.0 (Mathlib fc4f59e5) with --trust=0 using only standard axioms; frozen 3n foundation archived at DOI 10.5281/zenodo.25297851}
}
```
