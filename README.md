# Fon-Der-Flaass Conjecture (Exact All-$n$ Proof) · 1988 年 Fon-Der-Flaass 猜想任意 $n$ 精确证明

[![Verify Lean 4 Proof](https://github.com/u5n/fon-der-flaass-conjecture/actions/workflows/verify.yml/badge.svg)](https://github.com/u5n/fon-der-flaass-conjecture/actions/workflows/verify.yml)
[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25297850.svg)](https://doi.org/10.5281/zenodo.25297850)
[![License: Apache-2.0](https://img.shields.io/badge/License-Apache_2.0-blue.svg)](LICENSE)
[![Paper PDF](https://img.shields.io/badge/Paper-PDF%20(27%20pp.)-b31b1b.svg)](paper/fon-der-flaass-conjecture.pdf)

Standalone, byte-for-byte reproducible Lean 4 formalization and companion `amsart` mathematical paper ([PDF](paper/fon-der-flaass-conjecture.pdf) · [LaTeX](paper/main.tex) · [75-module blueprint](paper/blueprint.md)) by **Haozun Huang** ([ORCID](https://orcid.org/0009-0001-3656-0400)) proving the **1988 Fon-Der-Flaass conjecture** for Turán's $(3,4)$-problem in **exact finite form for every $n \in \mathbb{N}$**. Shortly before the completion of this work, an independent unrefereed preprint by Bettens (2026, `doi:10.5281/zenodo.24508905`) appeared on Zenodo announcing an asymptotic bound of $4/9 - o(1)$ via flag-algebra SDP certificates and Lean 4 formalization. Our work is entirely independent of that preprint, makes no use of flag algebras or SDP certificates, and establishes the stronger **zero-error exact finite bound** $2|\mathrm{FDF}(\Gamma)| \le n^2(5n-3)$ for every $n \in \mathbb{N}$ via a purely combinatorial structural proof (`CoordCore` + `Clone` + `Ferrers`) with an independent Lean 4 formalization.

本仓库提供 **1988 年 Fon-Der-Flaass 猜想（任意 $n \in \mathbb{N}$ 零误差精确有限版）** 的独立可复验 Lean 4 形式化工程与配套英文 `amsart` 数学论文（[编译 PDF](paper/fon-der-flaass-conjecture.pdf) · [源码](paper/main.tex) · [75 模块蓝图](paper/blueprint.md)）。在本工作完成前不久，Flynn Bettens（2026 年 11 月，未同行评审 Zenodo 预印本 `doi:10.5281/zenodo.24508905`）宣布了基于有向旗代数 SDP 证书及 Lean 4 形式化的渐近界 $\ge \frac{4}{9}-o(1)$。本工作完全独立于该预印本，不使用任何旗代数或 SDP 证书，通过纯组合结构证明（`CoordCore` + `Clone` + `Ferrers`）及独立 Lean 4 形式化（75 文件、7,187 行，零外部 `Conjectures.*` 依赖），建立了更强的对**所有 $n \in \mathbb{N}$ 零误差成立**的精确有限界 $2|\mathrm{FDF}(\Gamma)| \le n^2(5n-3)$。

---

## Main Theorem & Corollaries · 主定理与推论

Let $\Gamma$ be an oriented graph (loopless, asymmetric) on $3n$ vertices with no induced directed $4$-cycle $\vec{C}_4$. Define its Fon-Der-Flaass $K_4^{(3)}$-free $3$-graph
$$
\mathrm{FDF}(\Gamma) := \Bigl\{ e \in \binom{V(\Gamma)}{3} : \Gamma[e] \text{ has no isolated vertex and no vertex of out-degree } 2 \Bigr\},
$$
and its complementary Turán $(3,4)$-graph $\mathcal{H}(\Gamma) := \binom{V(\Gamma)}{3} \setminus \mathrm{FDF}(\Gamma)$.

* **Exact Theorem ([`TargetFonDerFlaassConjecture.lean`](lean/Conjectures/TuranHypergraphs/TargetFonDerFlaassConjecture.lean)):** For every integer $n \ge 0$ and every $\vec{C}_4$-free oriented graph $\Gamma$ on $3n$ vertices,
  $$
  2\,|\mathrm{FDF}(\Gamma)| \le n^2(5n - 3)
  \qquad\Longleftrightarrow\qquad
  |\mathcal{H}(\Gamma)| \ge 2n^3 - 3n^2 + n.
  $$
  Equality holds for every $n \ge 0$ on the balanced blow-up of the directed triangle $\vec{C}_3$.

* **Arbitrary-$N$ Corollary ([`Corollaries.lean`](Corollaries.lean)):** Padding any $\vec{C}_4$-free oriented graph on an arbitrary number $N \ge 0$ of vertices with $3\lceil N/3\rceil - N \in \{0,1,2\}$ isolated vertices introduces neither an induced $\vec{C}_4$ nor any new FDF triple, giving
  $$
  54\,|\mathrm{FDF}(\Gamma)| \le (N+2)^2(5N+1) = 5N(N-1)(N-2) + 36N^2 + 14N + 4,
  $$
  and hence for every $N \ge 3$,
  $$
  \frac{|\mathcal{H}(\Gamma)|}{\binom{N}{3}} \ge \frac{4}{9} - \frac{36N^2 + 14N + 4}{9N(N-1)(N-2)} = \frac{4}{9}\bigl(1 - O(N^{-1})\bigr).
  $$

> **Scope note · 结论边界说明:** This theorem settles the 1988 Fon-Der-Flaass conjecture in full exact form and rules out every potential counterexample to Turán's $(3,4)$-conjecture within the Fon-Der-Flaass construction family. Turán's 1941 conjecture for arbitrary general $K_4^{(3)}$-free $3$-graphs remains open.  
> 本结果彻底排除了图兰 $(3,4)$-问题中全部 Fon-Der-Flaass 构造类的反例，但 1941 年针对任意一般 $K_4^{(3)}$-free 3-一致超图的完整图兰猜想依然开放。

---

## Historical Progress · 历史进展对比

| Year | Author(s) | Lower bound on $|\mathcal{H}(\Gamma)|/\binom{N}{3}$ | Regime | Method |
|---|---|---:|---|---|
| 1988 | Fon-Der-Flaass | $\frac{3}{7}(1 - o(1)) \approx 0.4286$ | Asymptotic | Elementary counting |
| 2011 | Razborov | $\frac{7}{16}(1 - o(1)) = 0.4375$ | Asymptotic | Flag algebras ($\frac{4}{9}$ conditionally) |
| 2025 | Phan (`arXiv:2507.17666`) | $\frac{7}{16}(1 - o(1)) = 0.4375$ | Asymptotic | Elementary averaging |
| Nov 2026 | Bettens (`doi:10.5281/zenodo.24508905`, preprint) | $\frac{4}{9} - o(1) \approx 0.4444$ | Asymptotic | Oriented flag algebras & SDP (Lean 4) |
| **Dec 2026** | **Huang (this work)** | **Exact, zero error: $2n^3 - 3n^2 + n$ ($\forall n \in \mathbb{N}$)** | **Finite all-$n$ & all-$N$** | **Pure combinatorial structure (`CoordCore`+`Clone`+`Ferrers`, no SDP)** |

---

## Proof Architecture · 证明架构

By the exact ordered-triple identity (`GlobalLocal` $\to$ `GlobalFrozen`), $2|\mathrm{FDF}(\Gamma)| - n^2(5n-3) = H(\Gamma) - D(\Gamma)$, where $H(\Gamma) = \sum d_v^2 - 2nM - 4T - 2n^3$ depends only on the undirected shadow and $D(\Gamma) = \sum (n - o_v)(n - o_v - 1) \ge 0$ measures out-degree dispersion.

```text
Basic (107L)
 ├── GlobalLocal -> GlobalAlgebra -> GlobalCount -> GlobalFrozen    [§2. 2|FDF| - n²(5n-3) = H - D]
 ├── Core* (11 files) + Outer* (8 files)                            [§3–§4. Optimizing core, parity repair & peripheral flow -> (U1), (U2)]
 ├── Coord* (15 files)                                              [§5. Twin inflation + discrete quadratic convexity -> core existence]
 ├── Global{Sort,Bubble,Transport} + Ferrers* (12 files)            [§6. Independent-side Ferrers nesting (sole use of C⃗₄-freeness)]
 ├── Clone* (5 files)                                               [§7. Directed clone symmetrization -> (D0), (D1)]
 └── LargeScalar + Small* (18 files, SmallNumA..K)                  [§8. Exact polynomial closure (r >= 40) & 9,517 convex endpoints (2 <= r <= 39)]
        └── TargetFonDerFlaassConjecture.lean (25L)                 [Main Theorem]
```

See [`paper/blueprint.md`](paper/blueprint.md) for the complete 75-file dependency graph and theorem-to-Lean correspondence map.

---

## One-Click Independent Verification · 三行一键独立复验

Toolchain: **Lean `4.36.0`** · pinned **Mathlib [`fc4f59e5`](https://github.com/leanprover-community/mathlib4/tree/fc4f59e577feb1a4956671bc04ac18aaaf8cd842)** (locked in [`lean-toolchain`](lean-toolchain) and [`lake-manifest.json`](lake-manifest.json); do **not** run `lake update`).

```sh
lake exe cache get
lake build
lake env lean --trust=0 Audit.lean
```

[`Audit.lean`](Audit.lean) independently imports `Conjectures.TuranHypergraphs.TargetFonDerFlaassConjecture`, restates the exact theorem type using only core Lean and Mathlib `Finset` definitions (zero custom predicates), and verifies via `#print axioms` that the proof uses only the three standard axioms:
```text
'Conjectures.TuranHypergraphs.TargetFonDerFlaassConjecture' depends on axioms: [propext, Classical.choice, Quot.sound]
```

---

## Upstream Provenance & Integrity · 完整溯源与审计记录

* **Upstream repository:** [`CGandGameEngineLearner/goldbach-proofs`](https://github.com/CGandGameEngineLearner/goldbach-proofs)
* **Task ID:** `L-turan-hypergraphs-target-fon-der-flaass-conjecture` (`@u5n`)
* **PR #11745 merge commit:** [`7016e4f6e87b24c65607ad431047f56bdaade7a1`](https://github.com/CGandGameEngineLearner/goldbach-proofs/commit/7016e4f6e87b24c65607ad431047f56bdaade7a1) (2026-12-16 10:48:19 UTC / 18:48:19 CST)
* **Proof commit:** [`03b5065f0f34d84d8b969410a6500db1286b9d9d`](https://github.com/CGandGameEngineLearner/goldbach-proofs/commit/03b5065f0f34d84d8b969410a6500db1286b9d9d) · Goldbach CI v4 job `job_ce4344678d032ee8e96ba7f7` · Actions Run `1797418017966127`
* **Independent kernel replay:** `leck 0.3.7` — 75/75 modules verified (`matches_goal: true`, canonical source SHA-256 `a3a99d72fd16fb7d04385fd6dcda2fb1144ffe90dc7feb1b101367f340d54767`)
* **Zero external module dependencies:** `0` imports from any other `Conjectures.*` module; `15` elementary Mathlib imports; `0` occurrences of `sorry`, `admit`, `axiom`, `native_decide`, `unsafe`, or `partial`.
* **Manifests & checksums:** [`SHA256SUMS`](SHA256SUMS) · [`sources.json`](sources.json) · [`verification.json`](verification.json) · [`CREDITS.md`](CREDITS.md) · [`LICENSE`](LICENSE) (Apache-2.0).

---

## Citation · 引用

* **Concept DOI (all versions):** [`10.5281/zenodo.25297850`](https://doi.org/10.5281/zenodo.25297850)
* **Version `v1.0.0` DOI:** [`10.5281/zenodo.25297851`](https://doi.org/10.5281/zenodo.25297851)

See [`CITATION.cff`](CITATION.cff) or use the following BibTeX entry:

```bibtex
@misc{Huang2026FonDerFlaass,
  author       = {Huang, Haozun},
  title        = {An Exact Proof of the {F}on-{D}er-{F}laass Conjecture for {T}ur{\'a}n's $(3,4)$-Problem},
  year         = {2026},
  month        = dec,
  publisher    = {Zenodo},
  doi          = {10.5281/zenodo.25297850},
  url          = {https://doi.org/10.5281/zenodo.25297850},
  howpublished = {Standalone Lean 4 formalization and preprint, \url{https://github.com/u5n/fon-der-flaass-conjecture}},
  note         = {Version v1.0.0 (DOI: 10.5281/zenodo.25297851). Verified in Lean 4.36.0 (Mathlib fc4f59e5) and leck 0.3.7; upstream commit 7016e4f6e87b24c65607ad431047f56bdaade7a1}
}
```
