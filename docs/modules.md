# Reading the All-Order Proof

The **56 modules** in [`lean/FonDerFlaassV2/`](../lean/FonDerFlaassV2/) provide a single unified proof across all three residue classes $N \bmod 3$ (reusing only the Ferrers nesting and clone symmetrization theorems from the frozen 75-module v1.0.0 proof in [`lean/Conjectures/`](../lean/Conjectures/)). The frozen [entry point](../lean/Conjectures/TuranHypergraphs/TargetFonDerFlaassConjecture.lean) remains preserved byte-for-byte for historical provenance. [`Main.lean`](../lean/FonDerFlaassV2/Main.lean) collects the unified all-order results, [`Results.lean`](../Results.lean) prints their types, and [`Audit.lean`](../Audit.lean) independently restates the bounds and reports axioms for 29 selected declarations (32 together with [`Corollaries.lean`](../Corollaries.lean)).

## From counts to a unified inequality

[`Bounds.lean`](../lean/FonDerFlaassV2/Bounds.lean) defines `FDF`, `fdfExactBound2`, `fdfExactBound`, and `turan34ExactLowerBound`. Write $B(N)$ for the doubled target and $F$ for the number of triples. For $N = 3t + 2s$ with $s \in \lbrace 0, 1, 2 \rbrace$ and $t \ge 1$, [`ShiftedCore.lean`](../lean/FonDerFlaassV2/ShiftedCore.lean) proves `shiftedH3_exact`. With $H_3$ denoting `shiftedH3`, $o_v$ the out-degree, and $L = t + s$ (denoted $h = \lceil N/3 \rceil$ in the paper),

```math
6F - 3B(N) = H_3 + 3s(s - 1) - 3D, \qquad
D = \sum_v (L - o_v)(L - o_v - 1).
```

Each summand of $D$ is nonnegative because its two factors are consecutive integers. The unified graph theorem `unified_core_bound` proves $H_3 + 3s(s - 1) < 3D + 6$ uniformly for all $s \in \lbrace 0, 1, 2 \rbrace$. Because $B(N)$ is even, $6F - 3B(N)$ is a multiple of six, so being strictly below six forces $2F \le B(N)$.

[`AllOrders.lean`](../lean/FonDerFlaassV2/AllOrders.lean) applies `unified_core_bound` uniformly with $(t, s) = (n, 0)$ for $N = 3n \ge 3$, $(n, 1)$ for $N = 3n + 2 \ge 5$, and $(n - 1, 2)$ for $N = 3n + 1 \ge 7$. Orders $N \in \lbrace 0, 1, 2 \rbrace$ are trivial, and [`Cover.lean`](../lean/FonDerFlaassV2/Cover.lean) handles $N = 4$.

## Shared estimates

For three distinct vertices, `globalGood_triple_iff` in [Bounds.lean](../lean/FonDerFlaassV2/Bounds.lean) tests whether each vertex has a neighbour and at most one outgoing arc. [Cover.lean](../lean/FonDerFlaassV2/Cover.lean) applies the test to all four triples and excludes the six possible directed cyclic orders. [Nonuniqueness.lean](../lean/FonDerFlaassV2/Nonuniqueness.lean) uses it for twins. In [BalancedRepresentation.lean](../lean/FonDerFlaassV2/BalancedRepresentation.lean), a transfer exchanges outgoing arcs and missing pairs at the moved vertex. Its incoming neighbours form exactly the third part, so nonadjacent vertices agree on whether they point to it. This observation lets `transferVertex_triple` settle all triples containing that vertex with the same test.

* [`Construction.lean`](../lean/FonDerFlaassV2/Construction.lean) defines `balancedSplit` and proves `cyclicCount2_balanced`. The cyclic optimality and nonuniqueness proofs reuse this construction and count.
* [`ShiftedCore.lean`](../lean/FonDerFlaassV2/ShiftedCore.lean) proves both the nonpositive and strict estimates in `shiftedH3_flat_bounds`. [`FlatBoundary.lean`](../lean/FonDerFlaassV2/FlatBoundary.lean) uses the strict estimate at equality.
* [`ShiftedDeficit.lean`](../lean/FonDerFlaassV2/ShiftedDeficit.lean) bounds the core cost by the global degree penalty in `qsum_le_deficit`. The same bound applies in the zero-score and multipartite arguments. The one-sided Ferrers estimate in [`MultipartiteClassification.lean`](../lean/FonDerFlaassV2/MultipartiteClassification.lean) allows the second part to have fewer than $r$ vertices.

## Where the unified graph argument splits

For disjoint vertex sets $A, B$, let $e$ count internal shadow edges and missing cross pairs. A positive core has both sizes greater than $t$ and positive score

```math
(\lvert A \rvert - t)(\lvert B \rvert - t) - e.
```

[`CorePieces.lean`](../lean/FonDerFlaassV2/CorePieces.lean) orders the sides and sets $C = V \setminus (A \cup B)$, $\alpha = \lvert A \rvert - t$, $\beta = \lvert B \rvert - t$, $r = \alpha + \beta - s$, and $c = \lvert C \rvert$. The two alternatives in `unified_core_bound` are exhaustive across all $s \in \lbrace 0, 1, 2 \rbrace$.

### When a positive core exists

[`ShiftedHasCore.lean`](../lean/FonDerFlaassV2/ShiftedHasCore.lean) proves `shifted_positive_bound`, combining [`ShiftedBest.lean`](../lean/FonDerFlaassV2/ShiftedBest.lean) (which selects a score-maximizing core of minimum $R = \alpha + \beta$, yielding strict degree caps `ScoreBest.caps` and uniform shadow bounds with $v = R - 2s + 1$), [`ShiftedPositive.lean`](../lean/FonDerFlaassV2/ShiftedPositive.lean), and [`ShiftedDeficit.lean`](../lean/FonDerFlaassV2/ShiftedDeficit.lean) by core threshold $r$:

| Range | Argument |
|---|---|
| $r = 0, 1$ | Direct inequalities in [`ShiftedHasCore.lean`](../lean/FonDerFlaassV2/ShiftedHasCore.lean), using [`ShiftedShort.lean`](../lean/FonDerFlaassV2/ShiftedShort.lean) at $r = 0$. |
| Undersized side ($r \ge 2$) | [`ShiftedShortSide.lean`](../lean/FonDerFlaassV2/ShiftedShortSide.lean) resolves the forced parameters $s = 2$, $c = 0$, $\alpha = 1$, $r \ge 3$. |
| $2 \le r \le 14$, both sides $\ge r$ | [`ShiftedMiddle.lean`](../lean/FonDerFlaassV2/ShiftedMiddle.lean) combines [`ShiftedPhi.lean`](../lean/FonDerFlaassV2/ShiftedPhi.lean), the one-neighborhood averaging lemma in [`ShiftedDeletion.lean`](../lean/FonDerFlaassV2/ShiftedDeletion.lean) (`shifted_neighborhood`), and kernel-checked integer inequalities in [`ShiftedCheck.lean`](../lean/FonDerFlaassV2/ShiftedCheck.lean), [`ShiftedNumbers.lean`](../lean/FonDerFlaassV2/ShiftedNumbers.lean) (`decide +kernel`, 39 $(s,r)$ pairs across all $s \in \lbrace 0, 1, 2 \rbrace$, 0 manual exceptions), and [`ShiftedFinite.lean`](../lean/FonDerFlaassV2/ShiftedFinite.lean). |
| $r \ge 15$, both sides $\ge r$ | [`ShiftedLarge.lean`](../lean/FonDerFlaassV2/ShiftedLarge.lean) closes all larger $r$ analytically across all $s \in \lbrace 0, 1, 2 \rbrace$ via the $-Rk/2$ side saving and cubic chord identity in [`ShiftedScalar.lean`](../lean/FonDerFlaassV2/ShiftedScalar.lean). |

### Finite intervals

For a fixed $(s,r,\alpha,\beta,e)$ the independent case $k=0$ is separate. For $k>0$, both upper estimates give $D+2ck+2\le U$, where $U=\min(\mathrm{cap},z+\phi(X,e))$ is independent of $k$. The directed lower estimate gives a first possible split $k_0\ge 1$. Since $c\ge 0$, the same upper bound holds with $k_0$ in place of $k$. The lemma `tangent_test` therefore gives a necessary condition at $k_0$ for every split in the interval. When this fails, `checkE` skips the whole interval. Otherwise, `checkK` checks each remaining split. The lemma `lookup` transfers a successful Boolean check to any member of a closed integer interval, including either endpoint.

### When no positive core exists

[`ShiftedNoCore.lean`](../lean/FonDerFlaassV2/ShiftedNoCore.lean) proves `shifted_noCore_bound` uniformly for all $s \in \lbrace 0, 1, 2 \rbrace$, establishing $H_3 \le 0$ and showing that equality at $s \in \lbrace 1, 2 \rbrace$ supplies a zero-score core in the original graph via [`NoCoreBoundary.lean`](../lean/FonDerFlaassV2/NoCoreBoundary.lean):

1. [`FlatBoundary.lean`](../lean/FonDerFlaassV2/FlatBoundary.lean) resolves complete multipartite shadows; [`ShiftedMotion.lean`](../lean/FonDerFlaassV2/ShiftedMotion.lean) supplies a strictly improving vertex-copy shift otherwise.
2. [`MinBoundary.lean`](../lean/FonDerFlaassV2/MinBoundary.lean), [`MovingScore.lean`](../lean/FonDerFlaassV2/MovingScore.lean), [`MovingRound.lean`](../lean/FonDerFlaassV2/MovingRound.lean), and [`MovingBoundary.lean`](../lean/FonDerFlaassV2/MovingBoundary.lean) isolate the first rational zero crossing by integer cross multiplication and whole-class rounding.
3. [`CopySize.lean`](../lean/FonDerFlaassV2/CopySize.lean) and [`CopyBoundary.lean`](../lean/FonDerFlaassV2/CopyBoundary.lean) classify the crossing across all $s \in \lbrace 0, 1, 2 \rbrace$, including the unique denominator-two case at $s = 2$.
4. [`ShiftedZero.lean`](../lean/FonDerFlaassV2/ShiftedZero.lean), [`ZeroRepair.lean`](../lean/FonDerFlaassV2/ZeroRepair.lean), [`ShiftedTerminal.lean`](../lean/FonDerFlaassV2/ShiftedTerminal.lean), and [`ZeroComplete.lean`](../lean/FonDerFlaassV2/ZeroComplete.lean) uniformly exclude $H_3 = D = 0$ at $s = 2$ for every $t \ge 1$.

### Shared exterior and repair estimates

[`ShiftedRepair.lean`](../lean/FonDerFlaassV2/ShiftedRepair.lean), [`ShiftedOrdinary.lean`](../lean/FonDerFlaassV2/ShiftedOrdinary.lean), [`ShiftedDistance.lean`](../lean/FonDerFlaassV2/ShiftedDistance.lean), [`ShiftedSame.lean`](../lean/FonDerFlaassV2/ShiftedSame.lean), [`ShiftedPair.lean`](../lean/FonDerFlaassV2/ShiftedPair.lean), [`ShiftedPay.lean`](../lean/FonDerFlaassV2/ShiftedPay.lean), [`ShiftedShortPair.lean`](../lean/FonDerFlaassV2/ShiftedShortPair.lean), [`ShiftedShortFlow.lean`](../lean/FonDerFlaassV2/ShiftedShortFlow.lean), and [`ShiftedTiny.lean`](../lean/FonDerFlaassV2/ShiftedTiny.lean) (direct algebraic sign proof for $1 \le t \le 3$) prove the exact core repair formula and exterior discharging inequalities.

## Attainment, stability, nonuniqueness, and structural classification

For the two excluded rows, `column_card` counts a Ferrers column by identifying its initial segment. In each part of Constructions III and IV, the degrees $h$ and $h-1$ contribute zero to the deficit, and each vertex in the remaining final segment has degree $h+1$ or $h-2$ and contributes two. The common lemma `tail_penalty` gives total deficits four and six, respectively.

* [`Construction.lean`](../lean/FonDerFlaassV2/Construction.lean) and [`ConstructionOptimal.lean`](../lean/FonDerFlaassV2/ConstructionOptimal.lean): balanced cyclic attainment for every $N \ge 0$ (`fdf_exact_sharp_all_N`) and direct blow-up optimality among arbitrary part sizes $(a, b, c)$ (`cyclic_upper_bound`).
* [`Complement.lean`](../lean/FonDerFlaassV2/Complement.lean) and [`Asymptotic.lean`](../lean/FonDerFlaassV2/Asymptotic.lean): complementary Turán $(3,4)$-graph counts (`turan34_exact_all_N`) and explicit density bound $4/9 - 2/(3(N-2))$ (`turan34_asymptotic_all_N`).
* [`Nonuniqueness.lean`](../lean/FonDerFlaassV2/Nonuniqueness.lean): triangle reversal yields nonisomorphic extremal oriented graphs for every $N \ge 4$ (`fdf_arc_nonuniqueness_all_N`) and nonisomorphic extremal $3$-graphs for every $N \ge 9$, including $N = 10$, via hypergraph twin absence (`fdf_triple_nonuniqueness_all_N`).
* [`Dense.lean`](../lean/FonDerFlaassV2/Dense.lean) and [`Equality.lean`](../lean/FonDerFlaassV2/Equality.lean): exact nonnegative-defect identity (`fdf_exact_difference`) and dense equality structure for $M \ge \lfloor N^2/3 \rfloor$ (`fdf_dense_equality_structure`).
* [`Nesting.lean`](../lean/FonDerFlaassV2/Nesting.lean): Ferrers nesting equivalence on complete multipartite shadows (`clean_iff_nested`) and complete characterization of balanced tripartite extremizers (`balanced_structure_iff`).
* [`Perturbation.lean`](../lean/FonDerFlaassV2/Perturbation.lean): quadratic local stability inequality (`perturbation`), near-balanced exactness (`fdf_exact_near_balanced`), and local shadow rigidity (`local_rigidity`).
* [`MultipartiteClassification.lean`](../lean/FonDerFlaassV2/MultipartiteClassification.lean): complete ten-row algebraic if-and-only-if classification of all $\vec{C}_4$-free extremizers of order $N \ge 7$ with complete multipartite shadow (`multipartite_rigidity`, `multipartite_equality_iff`).
* [`MultipartiteRealizability.lean`](../lean/FonDerFlaassV2/MultipartiteRealizability.lean): resolves realizability across all ten shadows via nested bipartite source/sink bounds and explicit Ferrers-reversal witnesses (Constructions I--IV), proving the sharp eight-row iff classification (`multipartite_equality_realizable_iff`, `realizableSizePatterns_realized`) and exact losses of one and two triples on $(1,1,-2)$ and $(2,-2,-2)$ (`excluded_row_11m2_sharp`, `excluded_row_2m2m2_sharp`).
* [`BalancedRepresentation.lean`](../lean/FonDerFlaassV2/BalancedRepresentation.lean): single-vertex uniform transfer moves preserving cleanliness and the exact labelled triple set (`transferVertex_FDF_eq`, `TransferStep`, `ReachableInAtMostTwoTransfers`), proving that every clean complete multipartite extremizer of order $N \ge 7$ admits a balanced tripartite clean representation in at most two transfer steps (`balanced_representation_of_multipartite_extremizer`), with an explicit $K_{4,2,1}$ extremizer at $N = 7$ that is neither balanced nor balanced after any single `TransferStep` in any direction (`two_moves_needed_at_7`), together with the self-conjugate Ferrers characterization and exact $2^n$ count for balanced $K_{n,n,n}$ extremizers (`balanced_mul3_self_conjugate_ferrers`, `selfConjFerrers_is_extremizer`, `card_selfConjFerrers`).
