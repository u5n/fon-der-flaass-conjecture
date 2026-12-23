# Exact Fon-Der-Flaass Bounds at Every Order

[![Verify Lean 4 Proof](https://github.com/u5n/fon-der-flaass-conjecture/actions/workflows/verify.yml/badge.svg)](https://github.com/u5n/fon-der-flaass-conjecture/actions/workflows/verify.yml)
[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25297850.svg)](https://doi.org/10.5281/zenodo.25297850)
[![License: Apache-2.0](https://img.shields.io/badge/License-Apache_2.0-blue.svg)](LICENSE)
[![Paper PDF](https://img.shields.io/badge/Paper-PDF%20(29%20pp.)-b31b1b.svg)](paper/fon-der-flaass-conjecture.pdf)
[![Hexagon](https://img.shields.io/badge/Hexagon-2612.03388-4c1.svg)](https://hexagonmath.org/2612.03388)

**Haozun Huang** ([ORCID](https://orcid.org/0009-0001-3656-0400))

This paper and its Lean 4 formalization **resolve the 38-year-old exact all-order problem of D. G. Fon-Der-Flaass (1988)** ([*Mat. Zametki* 44:4, pp. 546–550](https://www.mathnet.ru/rus/mzm4244); [*Math. Notes* 44:4, pp. 781–783](https://doi.org/10.1007/BF01158925)): we determine the exact minimum edge count $\varphi(N)$ of a Fon-Der-Flaass $(3,4)$-graph at **every order $N \ge 0$** across all three residue classes modulo $3$, unconditionally ruling out any counterexample—finite or asymptotic—to Turán's exact conjecture $f(N) = \varphi(N)$ within the Fon-Der-Flaass family. Balanced cyclic tripartite orientations attain the minimum at every order. The structural results include nonuniqueness, local stability, a sharp eight-row realizability classification of complete multipartite extremizers for $N \ge 7$, and labelled-triple-preserving balanced representation in at most two vertex transfers.

> [!IMPORTANT]
> **Historical Context (1988 Exact Problem vs. 2010 Asymptotic Formulation):** On page 546 of his 1988 paper, Fon-Der-Flaass stated Turán's conjecture in its exact finite all-order form $f(N) = \varphi(N)$ (for $N = 3n, 3n+1, 3n+2$) and asked on page 550 whether his construction could produce a counterexample. Razborov (2010–2011, [`arXiv:1008.4707`](https://arxiv.org/abs/1008.4707), Footnote 1 and Conjecture 2) formulated the corresponding asymptotic density problem ($`4/9 - o(1)`$), which Bettens (Nov 2026, [`doi:10.5281/zenodo.24508905`](https://doi.org/10.5281/zenodo.24508905)) proved. Applying Bettens's asymptotic theorem to uniform independent blow-ups yields the finite inequality $`2\lvert\mathrm{FDF}(\Gamma)\rvert + M \le \frac{5}{27}N^3`$ (where $M$ is the arc count), which at $N = 3n$ already gives the exact upper bound for $M \ge 3n^2 - 1$, while leaving a residual in sparser and non-divisible regimes (and retaining the margins in Bettens's certificates reduces the universal allowance to $O(N)$ triples). The present work determines the exact integer optimum $\varphi(N)$ at every order $N \ge 0$, proves attainment, and establishes finite structural classifications via a unified combinatorial proof. See **[Historical Note (1988–2026)](docs/historical-note.md)** and **[Comparison with Bettens](docs/bettens-comparison.md)**.

[Paper](paper/fon-der-flaass-conjecture.pdf) · [Historical note (1988)](docs/historical-note.md) · [Bettens comparison](docs/bettens-comparison.md) · [Hexagon](https://hexagonmath.org/2612.03388) · [LaTeX](paper/main.tex) · [arXiv sources](arxiv-submission-v2.tar.gz) · [Module guide](docs/modules.md) · [Proof blueprint](paper/blueprint.md) · [AI summary (`llms.txt`)](llms.txt) · [Citation](CITATION.cff)

The unified combinatorial proof handles all three residue classes $N \bmod 3$ together without flag algebras or SDP certificates: large positive cores ($r \ge 15$) close analytically via a single cubic chord identity, and the remaining $39$ finite shift–threshold pairs ($2 \le r \le 14$) close strictly inside the Lean kernel (`decide +kernel`, zero manual exceptions). All 29 declarations in `Audit.lean` (32 including `Corollaries.lean`) depend strictly on `propext`, `Classical.choice`, and `Quot.sound`.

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

The leading $1/N$ error constant $2/3$ is asymptotically sharp: on $N = 3n$ vertices the balanced cyclic extremizer itself satisfies $\lvert\mathcal{H}(\Gamma)\rvert / \binom{N}{3} = \frac{4}{9} - \frac{6N - 10}{9(N - 1)(N - 2)} = \frac{4}{9} - \frac{2}{3N} + O(N^{-2})$. In particular, for every real $\varepsilon > 0$, density at least $4/9 - \varepsilon$ holds unconditionally for all

```math
N \ge 2 + \left\lceil \frac{2}{3\varepsilon} \right\rceil.
```

> The exact bound applies to the Fon-Der-Flaass family. The general Turán problem for arbitrary $K_4^{(3)}$-free $3$-graphs remains open.

---

## Stability, Nonuniqueness, and Extremal Structure

* **All-order nonuniqueness ([`Nonuniqueness.lean`](lean/FonDerFlaassV2/Nonuniqueness.lean)):** Reversing a single transversal directed triangle in the balanced cyclic construction preserves the shadow, all out-degrees, and the exact FDF count. This yields **nonisomorphic extremal oriented graphs for every $N \ge 4$** (`fdf_arc_nonuniqueness_all_N`) and **nonisomorphic extremal $3$-uniform hypergraphs for every $N \ge 9$**—all three residue classes, including $N = 10$—via hypergraph twin absence (`fdf_triple_nonuniqueness_all_N`).
* **Dense-regime defect identity ([`Dense.lean`](lean/FonDerFlaassV2/Dense.lean), [`Equality.lean`](lean/FonDerFlaassV2/Equality.lean)):** Without even assuming $\vec{C}_4$-freeness, every oriented graph with at least $\lfloor N^2/3 \rfloor$ arcs satisfies $2\lvert\mathrm{FDF}(\Gamma)\rvert \le B_N$; equality forces exactly $\lfloor N^2/3 \rfloor$ arcs, a complete multipartite shadow with part sizes in $\lbrace n, n+1 \rbrace$, and out-degrees in $\lbrace n, n+1 \rbrace$ (`fdf_dense_equality_structure`).
* **Ferrers nesting equivalence ([`Nesting.lean`](lean/FonDerFlaassV2/Nesting.lean)):** On any complete multipartite shadow, $\vec{C}_4$-freeness is equivalent to Ferrers nesting of out-neighborhoods between every pair of parts (`clean_iff_nested`). On a balanced complete tripartite shadow, being clean and extremal is equivalent to Ferrers nesting together with every out-degree in $\lbrace \lceil N/3 \rceil - 1, \lceil N/3 \rceil \rbrace$ (`balanced_structure_iff`).
* **Quadratic local stability and shadow rigidity ([`Perturbation.lean`](lean/FonDerFlaassV2/Perturbation.lean)):** Without assuming $\vec{C}_4$-freeness, comparing any oriented graph against a balanced tripartition $p$ yields an explicit quadratic perturbation inequality in the vertex edit degrees $d_v^{\mathrm{ed}}$ (`perturbation`). In particular, if $d_v^{\mathrm{ed}} < N - 2\lceil N/3 \rceil$ for every vertex $v$, attaining $2\lvert\mathrm{FDF}(\Gamma)\rvert = B_N$ forces the entire shadow to equal the complete tripartite graph of $p$ (`local_rigidity`).
* **Complete multipartite classification and sharp realizability for $N \ge 7$ ([`MultipartiteClassification.lean`](lean/FonDerFlaassV2/MultipartiteClassification.lean), [`MultipartiteRealizability.lean`](lean/FonDerFlaassV2/MultipartiteRealizability.lean)):** For every $N \ge 7$ and every $\vec{C}_4$-free orientation $\Gamma$, having a complete multipartite shadow and attaining $2\lvert\mathrm{FDF}(\Gamma)\rvert = B_N$ holds **if and only if** the nonadjacency classes form **exactly three** nonempty parts $a \ge b \ge c \ge 1$ whose offsets $(a-h, b-h, c-h)$ from $h = \lceil N/3 \rceil$ belong to the **eight** zero-loss rows of the ten-row table below, with out-degree dispersion $D_h(\Gamma) = 2$ if $c = h - 2$ and $D_h(\Gamma) = 0$ otherwise (`multipartite_equality_realizable_iff`). Every one of the eight rows is explicitly attained (`realizableSizePatterns_realized`), while the remaining two algebraically admissible shadows incur sharp minimum losses of **one** triple on $(1,1,-2)$ (`excluded_row_11m2_sharp`, $\min D_h = 4$) and **two** triples on $(2,-2,-2)$ (`excluded_row_2m2m2_sharp`, $\min D_h = 6$).
* **Labelled-triple-preserving balanced representation and self-conjugate Ferrers classification ([`BalancedRepresentation.lean`](lean/FonDerFlaassV2/BalancedRepresentation.lean)):** Every clean complete multipartite extremizer $\Gamma$ of order $N \ge 7$ admits a clean orientation $\Gamma'$ on a **balanced** complete tripartite shadow on the **same** labelled vertex set with $\mathrm{FDF}(\Gamma') = \mathrm{FDF}(\Gamma)$ obtained in at most two single-vertex uniform transfer steps (`ReachableInAtMostTwoTransfers`, `balanced_representation_of_multipartite_extremizer`, `transferVertex_FDF_eq`). This bound is sharp: at $N = 7$ on $K_{4,2,1}$ an explicit clean extremizer is neither balanced nor balanced after any single `TransferStep` in any direction (`two_moves_needed_at_7`). At $N = 3n$, every clean extremizer on $K_{n,n,n}$ is $n$-out-regular and isomorphic to `ferrersTri λ λ λ` for one of the $2^n$ self-conjugate Ferrers diagrams inside an $n \times n$ square (`balanced_mul3_self_conjugate_ferrers`, `selfConjFerrers_is_extremizer`, `card_selfConjFerrers`), recovering the classical Kostochka family.

| $N \bmod 3$ | Offsets $(a - h, b - h, c - h)$ | $\min D_h$ | Triple loss $B_N/2 - \max\lvert\mathrm{FDF}\rvert$ | Status |
|---|---|---:|---:|---|
| $0$ | $(0,0,0)$, $(1,0,-1)$ | $0$ | $0$ | Realizable (Constructions I, II) |
| $0$ | $(1,1,-2)$ | $4$ | $1$ | Excluded (sharp via Construction III) |
| $1$ | $(0,-1,-1)$ | $0$ | $0$ | Realizable (Construction I) |
| $1$ | $(0,0,-2)$, $(1,-1,-2)$ | $2$ | $0$ | Realizable (Construction II) |
| $1$ | $(2,-2,-2)$ | $6$ | $2$ | Excluded (sharp via Construction IV) |
| $2$ | $(0,0,-1)$, $(1,-1,-1)$ | $0$ | $0$ | Realizable (Constructions I, II) |
| $2$ | $(1,0,-2)$ | $2$ | $0$ | Realizable (Construction II) |

---

## Historical Progress and Comparison

| Year | Author(s) | Lower bound on $\lvert\mathcal{H}(\Gamma)\rvert / \binom{N}{3}$ | Regime | Method |
|---|---|---:|---|---|
| 1988 | Fon-Der-Flaass | $\frac{3}{7}(1 - o(1)) \approx 0.4286$ | Asymptotic | Elementary counting |
| 2011 | Razborov | $\frac{7}{16}(1 - o(1)) = 0.4375$ | Asymptotic | Flag algebras ($\frac{4}{9}$ conditionally) |
| 2025 | Phan (`arXiv:2507.17666`) | $\frac{7}{16}(1 - o(1)) = 0.4375$ | Asymptotic | Elementary averaging |
| Nov 2026 | [Bettens](https://zenodo.org/records/24508905) | $\frac{4}{9} - o(1)$ | Asymptotic | Oriented flag algebras, SDP, and Lean 4 |
| **Dec 2026** | **Huang (this work)** | $\frac{4}{9} - \frac{2}{3(N-2)}$ for $N\ge3$ | [Exact finite counts and attainment for every order](#exact-bounds-and-attainment) | Combinatorial inequalities and Lean kernel reduction |

See [`docs/historical-note.md`](docs/historical-note.md) for the primary-source history of Fon-Der-Flaass (1988) and Razborov's asymptotic reformulation, and [`docs/bettens-comparison.md`](docs/bettens-comparison.md) for the finite consequences of Bettens (2026) via independent blow-ups and certificate margins alongside the additional exact and structural results established here.

---

## Lean Entry Points and Independent Verification

Import `FonDerFlaassV2.Main` (all declarations below live in namespace `FonDerFlaassV2`; see [`Results.lean`](Results.lean) and [`docs/modules.md`](docs/modules.md)).

| Paper | Declaration | Role |
|---|---|---|
| Thm. 1.1 | `fdf_exact_all_N`, `unified_core_bound`, `fdf_exact_all_N_card` | Unified exact all-order upper bound ($N \ge 0$) |
| Thm. 1.1 | `fdf_exact_sharp_all_N`, `cyclic_upper_bound` | Balanced cyclic attainment and blow-up optimality |
| Thm. 1.1 | `turan34_exact_all_N`, `turan34_exact_sharp_all_N` | Exact complementary $(3,4)$-graph lower bound and attainment |
| Cor. 1.2 | `turan34_asymptotic_all_N` | Quantitative density $\ge \frac{4}{9} - \varepsilon$ for $N \ge 2 + \lceil 2/(3\varepsilon) \rceil$ |
| Prop. 9.1 | `fdf_arc_nonuniqueness_all_N`, `fdf_triple_nonuniqueness_all_N` | Nonisomorphic extremal orientations ($N \ge 4$) and $3$-graphs ($N \ge 9$) |
| Prop. 9.2 | `fdf_dense_equality_structure` | Exact equality structure for $M \ge \lfloor N^2/3 \rfloor$ |
| Prop. 9.3 | `clean_iff_nested`, `balanced_structure_iff` | Ferrers nesting equivalence on complete multipartite / balanced shadows |
| Prop. 9.4 | `perturbation`, `fdf_exact_near_balanced`, `local_rigidity` | Quadratic local stability and shadow rigidity around balanced tripartitions |
| Thm. 9.5 | `multipartite_equality_realizable_iff`, `realizableSizePatterns_realized` | Exact eight-row realizable iff classification ($N \ge 7$) and Constructions I--II |
| Thm. 9.5 | `excluded_row_11m2_sharp`, `excluded_row_2m2m2_sharp` | Sharp minimum losses ($1$ and $2$ triples) on excluded shadows $(1,1,-2)$ and $(2,-2,-2)$ |
| Thm. 9.6 | `transferVertex_FDF_eq`, `balanced_representation_of_multipartite_extremizer`, `two_moves_needed_at_7` | Labelled-triple-preserving balancing via `ReachableInAtMostTwoTransfers` ($\le 2$ transfer steps; all-direction single-step sharpness on $K_{4,2,1}$ at $N = 7$) |
| Rem. 9.7 | `balanced_mul3_self_conjugate_ferrers`, `selfConjFerrers_is_extremizer`, `card_selfConjFerrers` | Self-conjugate Ferrers characterization and exact $2^n$ count for balanced $K_{n,n,n}$ extremizers |

Toolchain: **Lean `4.36.0`** · pinned **Mathlib [`fc4f59e5`](https://github.com/leanprover-community/mathlib4/tree/fc4f59e577feb1a4956671bc04ac18aaaf8cd842)** (locked in [`lean-toolchain`](lean-toolchain) and [`lake-manifest.json`](lake-manifest.json); do **not** run `lake update`).

```sh
python3 verification/check.py
lake exe cache get
lake build
lake env lean --trust=0 Audit.lean
```

[`Audit.lean`](Audit.lean) restates the divisible-order and all-order bounds directly in terms of the oriented relation and three-element subsets. It checks definitional equality and prints [29 axiom reports](verification/audit-trust0.txt). The [verification workflow](.github/workflows/verify.yml) separately imports [`Corollaries.lean`](Corollaries.lean) and prints [three more reports](verification/corollaries-trust0.txt). To check the stored reports against the exact three-axiom requirement, run

```sh
python3 verification/check.py --reports verification/audit-trust0.txt verification/corollaries-trust0.txt
```

The [kernel replay record](verification/kernel-replay.txt) gives the export command, the digest of the proof data, and the results of `leanchecker`, `leanchecker-paranoid`, and the independent Rust kernel checker `con-ron --verified` (14,759 declarations) for the 32 audited declarations and 12 additional results (10,605 theorem records).

---

## Reproducibility

The [source inventory](sources.json) lists 75 modules for orders divisible by three and 56 modules for the all-order proof and its consequences. The [integrity checks](verification/check.py) compare the frozen modules byte for byte with the [archived manifest](provenance/v1.0.0/SHA256SUMS). The [changelog](CHANGELOG.md) and [credits](CREDITS.md) document the upstream verification.

[SHA-256 manifest](SHA256SUMS) · [Local verification](verification.json) · [Small-order checks](docs/phase0.md)

## Citation

Use the [Zenodo concept DOI](https://doi.org/10.5281/zenodo.25297850) for the paper and formalization. Citation metadata is also available in [`CITATION.cff`](CITATION.cff).

```bibtex
@misc{Huang2026FonDerFlaass,
  author       = {Huang, Haozun},
  title        = {Exact {F}on-{D}er-{F}laass Bounds at Every Order: Attainment, Stability, and Extremal Structure},
  year         = {2026},
  month        = dec,
  publisher    = {Zenodo},
  doi          = {10.5281/zenodo.25297850},
  url          = {https://github.com/u5n/fon-der-flaass-conjecture},
  note         = {Version 2.2.1. Preprint and Lean 4 formalization}
}
```
