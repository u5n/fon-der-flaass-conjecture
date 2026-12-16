# Small-Order Computational Checks (Stage 0)

These independent experiments verified the graph convention and the sharp all-order formula on small vertex counts prior to formalization. The Lean 4 proof in [`lean/FonDerFlaassV2/Main.lean`](../lean/FonDerFlaassV2/Main.lean) is completely self-contained and reads no search results, solver output, or graph enumerations.

The structured record [`verification/phase0/summary.json`](../verification/phase0/summary.json) links the preserved logs from both enumerations, local search runs, and MILP bounds.

## Exact enumeration for orders 1 through 6

| Vertices | Labeled inputs | Clean labeled inputs | Clean isomorphism classes | Maximizing classes | Maximum triples |
|---:|---:|---:|---:|---:|---:|
| 1 | 1 | 1 | 1 | 1 | 0 |
| 2 | 3 | 3 | 2 | 2 | 0 |
| 3 | 27 | 27 | 7 | 3 | 1 |
| 4 | 729 | 723 | 41 | 8 | 3 |
| 5 | 59,049 | 56,799 | 559 | 18 | 7 |
| 6 | 14,348,907 | 12,853,407 | 19,305 | 6 | 14 |

Isomorphism classes count **oriented graphs** up to vertex relabeling. Two independent programs (canonical one-vertex extension and full labeled enumeration over all $3^{\binom{N}{2}}$ oriented graphs) agreed on the entire triple-count histogram at every order $1 \le N \le 6$.

## Orders 7 and 8

Four random seeds (7,321, 104,729, 1,618,033, and 20,260,708) with 250 restarts and 3,000 proposals each (3,000,000 total proposals per order) were paired with an independent binary MILP solved by HiGHS (SciPy 1.17.0) over the 4-set covering constraints:

```math
\sum_{\substack{T \subset Q \\ \lvert T \rvert = 3}} x_T \le 3
\qquad\text{for every } 4\text{-set } Q.
```

| Vertices | Best triple count | Restarts reaching maximum | Binary variables | 4-set constraints | Solver objective | Solver upper bound | Relative gap |
|---:|---:|---:|---:|---:|---:|---:|---:|
| 7 | 23 | 1,000 / 1,000 | 35 | 35 | 23 | 23 | 0 |
| 8 | 36 | 997 / 1,000 | 56 | 70 | 36 | 36 | 0 |

Balanced cyclic orientations with part sizes $(3,2,2)$ and $(3,3,2)$ attain 23 and 36 triples, respectively. Again, these solver checks serve purely as empirical sanity evidence and do not enter the Lean 4 formalization.
