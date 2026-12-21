# Primary-Source Comparison with Bettens (2026)

This note records factual primary-source checks of Flynn Bettens, *The Minimum Asymptotic Edge Density of Fon-der-Flaass (3, 4)-Graphs is 4/9: Settling a 1988 Problem*, Zenodo preprint, 24 November 2026 ([version 1 DOI `10.5281/zenodo.24508905`](https://doi.org/10.5281/zenodo.24508905), concept DOI `10.5281/zenodo.24508904`). No third-party Lean code or certificate script was executed; all figures below come from reading the published PDF, the Zenodo archive `fdf-conjecture-proof-v1.zip`, and exact rational arithmetic on its witness expressions.

## Archive integrity and conventions

* Published files verified against Zenodo MD5 digests and internal `SHA256SUMS.txt` (117/117 entries):
  * `Bettens_2026_Fon-der-Flaass_minimum_density_4-9.pdf` (659,904 bytes, SHA-256 `e4c70cad0c58464069b3a1ca1b302c08ad16c58726bd5a0ff644bc2495437448`),
  * `fdf-conjecture-proof-v1.zip` (24,117,196 bytes, SHA-256 `860f3d40aa12fc27e444d0c8a92f9fcc2dbc3b3e9305840d53652dcc93cb2de0`).
* Both formalizations study the exact same oriented-graph class (loopless, asymmetric, no induced directed $4$-cycle). Bettens's complementary hypergraph $G(\Gamma)$ coincides with our $\mathrm{FDF}(\Gamma)$, and his Fon-Der-Flaass $(3,4)$-graph corresponds to our $\mathcal{H}(\Gamma)$.
* Bettens's Lean theorem `FdF.Bridge.fdf_conjecture` (`lean/FdF/BridgeFinal4.lean`, lines 479–482, Lean 4.33.0) proves an **asymptotic** statement: for every positive rational $\varepsilon$, there exists $N$ such that every admissible graph of order $n \ge N$ satisfies $\rho(G) \le 5/9 + \varepsilon$.

## Proof methods and quantitative thresholds

| Aspect | This repository (`v2.2.0`) | Bettens (2026, v1) |
|---|---|---|
| Main result | Exact minimum $\lvert\mathcal{H}(\Gamma)\rvert$ for every $N \ge 0$, with attainment | Sharp asymptotic density $4/9$ with finite error terms |
| Density threshold for error $\varepsilon > 0$ | $N \ge 2 + \lceil 2 / (3\varepsilon) \rceil$ | Witnessed by `fdf_of_bridge`: $N_B(\varepsilon) = \lceil (\lvert K \rvert + 2{,}995{,}200 + 2)/\varepsilon \rceil + 12$ |
| Proof method | Unified all-order combinatorial inequalities (analytic for $r \ge 15$, $39$ kernel-checked pairs for $2 \le r \le 14$), core repair, rational transfer, clone symmetrization, and Ferrers nesting | Goodman bound ($a \ge 2/3$), 6-vertex flag-algebra SDP certificate ($a \le 6626/10000$, 19,305 types), 4-vertex 3-colored stability certificates, and 207-piece rational bridge |
| Structural results | All-order nonuniqueness ($N \ge 4$ orientations, $N \ge 9$ $3$-graphs), nesting equivalence, local quadratic rigidity, sharp eight-row multipartite realizability, and balanced representation ($N \ge 7$) | Asymptotic bound only |
| Lean axioms (`--trust=0`) | Strictly `[propext, Classical.choice, Quot.sound]` (0 `native_decide`) | Same 3 standard axioms plus 22 compiled `native_decide` evaluation axioms (reported pp. 25–26) |

In `lean/FdF/Assembly.lean` (lines 205–213 and 276–306), the explicit witness expression in `fdf_of_bridge` combines the low-density error coefficient $2{,}995{,}200$ (`Order6Sound.lean`) with the window witness $K = 17/2 + \lvert K_2 \rvert + \lvert K_3 \rvert + \frac{4}{9}(\lvert K_1 \rvert / g + 1)$ where $g = 107 / 2{,}500{,}000$; exact rational evaluation of the published witnesses yields $C = \lvert K \rvert + 2{,}995{,}200 + 2 \approx 2.68 \times 10^9$ (without claiming Bettens attempted to optimize his threshold constant).

## Source count of `native_decide` in Bettens v1

Across the 72 Lean files in `fdf-conjecture-proof-v1.zip`, `native_decide` appears 24 times in total: 3 occurrences in comments (`BridgeCheck.lean`, `Order6Bridge.lean`, `Order6Fast.lean`) and **21 tactic invocations** across 8 files under `lean/FdF/`:

| File under `lean/FdF/` | Line numbers | Tactic sites | Goals discharged |
|---|---|---:|---:|
| `Assembly.lean` | 271 | 1 | 1 |
| `BridgeCheck.lean` | 67, 69, 71, 74 | 4 | 4 |
| `Order6Bridge.lean` | 118, 120, 205, 207, 209, 250, 335, 387 | 8 | 8 |
| `Order6Sound.lean` | 25 | 1 | 1 |
| `S2Blocks.lean` | 69 (twice) | 2 | 2 |
| `S2Frame.lean` | 124, 126 | 2 | 2 |
| `S2Lb.lean` | 15 | 1 | 1 |
| `S2Main.lean` | 19 (two goals via `<;>`), 28 | 2 | 3 |
| **Total** | **20 lines** | **21** | **22** |

This matches the 22 native evaluation axioms reported by Bettens (pp. 25–26). Both proofs rely on exact arithmetic for their finite checks; the difference is that the present repository evaluates every finite check strictly inside the Lean kernel (`decide +kernel`, zero `native_decide`) and establishes exact finite bounds and structural theorems at every order $N \ge 0$. For the primary-source history distinguishing the exact 1988 all-order problem from Razborov's 2010–2011 asymptotic formulation—and why an asymptotic density bound leaves an $\Omega(N^2)$ edge gap below $\varphi(N)$—see [`docs/historical-note.md`](historical-note.md).
