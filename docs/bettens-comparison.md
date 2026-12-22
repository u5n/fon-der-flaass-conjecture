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
| Sufficient threshold explicitly witnessed by the respective formalization | $N \ge 2 + \lceil 2 / (3\varepsilon) \rceil$ | Witnessed by `fdf_of_bridge`: $N_B(\varepsilon) = \lceil (\lvert K \rvert + 2{,}995{,}200 + 2)/\varepsilon \rceil + 12$ |
| Proof method | Unified all-order combinatorial inequalities (analytic for $r \ge 15$, $39$ kernel-checked pairs for $2 \le r \le 14$), core repair, rational transfer, clone symmetrization, and Ferrers nesting | Goodman bound ($a \ge 2/3$), 6-vertex flag-algebra SDP certificate ($a \le 6626/10000$, 19,305 types), 4-vertex 3-colored stability certificates, and 207-piece rational bridge |
| Structural results | All-order nonuniqueness ($N \ge 4$ orientations, $N \ge 9$ $3$-graphs), nesting equivalence, local quadratic rigidity, sharp eight-row multipartite realizability, and balanced representation ($N \ge 7$) | Quantitative stability estimates used in the asymptotic proof; no exact finite extremizer classification stated |
| Lean axioms (`--trust=0`) | Strictly `[propext, Classical.choice, Quot.sound]` (0 `native_decide`) | Same 3 standard axioms plus 22 compiled `native_decide` evaluation axioms (reported pp. 25–26) |

In `lean/FdF/Assembly.lean` (lines 205–213 and 276–306), the explicit witness expression in `fdf_of_bridge` combines the low-density error coefficient $2{,}995{,}200$ (`Order6Sound.lean`) with the window witness $K = 17/2 + \lvert K_2 \rvert + \lvert K_3 \rvert + \frac{4}{9}(\lvert K_1 \rvert / g + 1)$ where $g = 107 / 2{,}500{,}000$; exact rational evaluation of the published witnesses yields $C = \lvert K \rvert + 2{,}995{,}200 + 2 \approx 2.68 \times 10^9$.

The constant $2.68 \times 10^9$ records one sufficient witness in the published Lean assembly and does **not** measure the strongest quantitative consequence of Bettens's mathematics.

## Finite consequences via independent blow-ups

Because the class of $\vec{C}_4$-free oriented graphs is closed under replacing each vertex by $k$ independent twins, applying Bettens's asymptotic theorem to $\Gamma[k]$ and letting $k \to \infty$ immediately gives the finite inequality

```math
2F + M \le \frac{5}{27}N^3
```

at every order $N \ge 0$, where $F = \lvert\mathrm{FDF}(\Gamma)\rvert$ and $M$ is the arc count (see [`docs/historical-note.md`](historical-note.md#3-finite-consequences-of-the-asymptotic-theorem-and-residual-gaps)). At $N = 3n$ this already yields $2F \le B_{3n}$ whenever $M \ge 3n^2 - 1$. In terms of complementary density, successively sharper elementary bounds follow directly from $2F + M \le \frac{5}{27}N^3$:

* Dropping $M \ge 0$ gives leading density deficit $\frac{5}{3N}$ (sufficient threshold $N \ge 3 + \lceil 5/(3\varepsilon) \rceil$).
* Using $2F \le M(N - 2)$ gives leading density deficit $\frac{10}{9N}$ (sufficient threshold $N \ge 2 + \lceil 10/(9\varepsilon) \rceil$).
* Combining $2F + M \le \frac{5}{27}N^3$ with our Section 2 identity $2F + M = NM - O(V) - \sum_v o_v^2 \le NM - M^2/N$ (by Cauchy–Schwarz) yields $2F \le \frac{5}{27}N^3 - \alpha_0 N^2$ with $\alpha_0 = \frac{1 - \sqrt{7/27}}{2} \approx 0.245412$, improving the leading density deficit to $C_{\mathrm{CS}} = \frac{5}{3} - 3\alpha_0 = \frac{1 + \sqrt{21}}{6} \approx 0.930429$ and giving the sufficient threshold

```math
N \ge 2 + \left\lceil \frac{1 + \sqrt{21}}{6\varepsilon} \right\rceil.
```

## An additional consequence of Bettens's certificate margins

*(The following deduction is our own unformalized calculation from the intermediate inequalities and rational certificate parameters archived in Bettens v1; it is not stated as a theorem in Bettens's paper.)*

Evaluating the uniform blow-up limit of a finite $\vec{C}_4$-free oriented graph $\Gamma$ gives shadow edge density $a = 2M/N^2$, triple density $\rho = 3(2F+M)/N^3$, and out-degree variance $V = \frac{1}{N}\sum_v (o_v/N - 1/3)^2 \ge x^2$, where $x = 1/3 - M/N^2$.

1. **Bridge margin in the stability window:** In Bettens's 207-piece bridge certificate (pp. 22 and 28), exact rational evaluation of all 207 archived pieces gives minimum lower coefficient $L_{\min} = \frac{9{,}054{,}040{,}278{,}419}{12{,}000{,}000{,}000{,}000} \ge \frac{126}{167}$ and maximum ratio $\max (J/L) \le \frac{831}{200}$. Combined with Bettens's Theorem 4.1 ($f \le \frac{3}{4}d^3 - \frac{89}{500}\kappa$, $d \le \frac{57}{1000}$, and $\frac{3}{4}\cdot\frac{831}{200}\cdot\frac{57}{1000} < \frac{89}{500}$), this gives $f \le \frac{167}{168}(3V)$ and hence $\rho - \frac{5}{9} = f - 3V \le -\frac{3}{168}V \le -\frac{3}{168}x^2$.
2. **Low-density certificate ($a \le 6626/10000$, i.e., $x \ge 61/30000$):** Retaining the nonnegative multiplier $\lambda = 33{,}268{,}730{,}456 / 2^{40}$ in Bettens's order-six certificate gives $\rho \le t_* + \lambda(a - a_0)$ with $t_* = \frac{5037152369517829212725479517}{9066943647109718810296320000} < \frac{5}{9}$. Checking the concave quadratic $\frac{5}{9} - t_* + 2\lambda(x - \frac{61}{30000}) - \frac{3}{168}x^2$ at both endpoints $x = \frac{61}{30000}$ and $x = \frac{1}{3}$ shows $\rho - \frac{5}{9} \le -\frac{3}{168}x^2$ throughout $M \le N^2/3$.
3. **Resulting finite bound and leading density constant:** Multiplying by $N^3/3$ gives
   ```math
   2F + M \le \frac{5}{27}N^3 - \frac{(N^2/3 - M)^2}{168N} \qquad (M \le N^2/3).
   ```
   Completing the square in $D = N^2/3 - M$ yields $D - D^2/(168N) \le 42N$, so combined with $2F + M \le \frac{5}{27}N^3$ in the dense regime every finite order satisfies
   ```math
   2F \le \frac{5}{27}N^3 - \frac{1}{3}N^2 + 42N,
   \qquad
   \frac{\lvert\mathcal{H}(\Gamma)\rvert}{\binom{N}{3}} \ge \frac{4}{9} - \frac{6N + 1124}{9(N - 1)(N - 2)},
   ```
   yielding the sufficient threshold $N \ge 191 + \lceil 2/(3\varepsilon) \rceil$. This already recovers the asymptotically optimal $1/N$ constant $2/3$ while leaving a linear $O(N)$ allowance in the finite triple count, rather than the exact integer bound $2F \le B_N$.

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

This matches the 22 native evaluation axioms reported by Bettens (pp. 25–26). Both proofs rely on exact arithmetic for their finite checks; the present repository evaluates every finite check strictly inside the Lean kernel (`decide +kernel`, zero `native_decide`) and proves the exact finite bounds, attainment, and structural theorems at every order $N \ge 0$. See [`docs/historical-note.md`](historical-note.md) for the primary-source history of Fon-Der-Flaass (1988) and Razborov's 2010–2011 asymptotic formulation.
