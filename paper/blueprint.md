# Proof Blueprint: Exact Fon-Der-Flaass Bounds at Every Order (`v2.2.2`)

This blueprint documents all **131 Lean 4 modules** under `lean/`:
* **75 frozen v1.0.0 modules** (7,187 lines) under `lean/Conjectures/TuranHypergraphs/` settling orders divisible by three (preserved byte-for-byte from upstream commit [`7016e4f6e87b24c65607ad431047f56bdaade7a1`](https://github.com/CGandGameEngineLearner/goldbach-proofs/commit/7016e4f6e87b24c65607ad431047f56bdaade7a1));
* **56 v2 modules** under `lean/FonDerFlaassV2/` providing the unified all-order proof across all $s \in \lbrace 0, 1, 2 \rbrace$ ($r \ge 15$ analytic, $2 \le r \le 14$ kernel-checked across 39 pairs), balanced cyclic attainment and blow-up optimality, quantitative density, nonuniqueness ($N \ge 4$ orientations and every $N \ge 9$ $3$-graphs), Ferrers nesting equivalence, local quadratic shadow rigidity, dense equality structure, sharp eight-row realizability of complete multipartite extremizers, and labelled-triple-preserving balanced representation for $N \ge 7$.

See [`docs/modules.md`](../docs/modules.md) for the narrative guide to the 56 v2 modules.

## 0. Unified All-Order Proof (`lean/FonDerFlaassV2/`, 56 Modules)

| Paper Section | Mathematical Statement | Lean Module(s) and Declaration(s) |
|---|---|---|
| §1 | Exact all-order bound $2\lvert\mathrm{FDF}(\Gamma)\rvert \le B_N$ and $\lvert\mathcal{H}(\Gamma)\rvert \ge \varphi(N)$ | `Main.fdf_exact_all_N`, `Main.unified_core_bound`, `Main.turan34_exact_all_N`, `AllOrders`, `Cover` |
| §1 | Balanced cyclic attainment ($\forall N \ge 0$) and cyclic blow-up optimality | `Construction.fdf_exact_sharp_all_N`, `ConstructionOptimal.cyclic_upper_bound` |
| §1 | Quantitative density $\ge \frac{4}{9} - \frac{2}{3(N-2)}$ and threshold $2 + \lceil 2/(3\varepsilon) \rceil$ | `Asymptotic`, `Main.turan34_asymptotic_all_N` |
| §2–§3 | Unified global identity ($N = 3t + 2s$, $s \in \lbrace 0, 1, 2 \rbrace$), strict caps, and exact core repair | `ShiftedCore.shiftedH3_exact`, `ShiftedBest.ScoreBest.caps`, `ShiftedRepair.shiftedRepair_eq`, `CorePieces` |
| §4 | Unified exterior discharging flow, algebraic $1 \le t \le 3$ proof, and strict equality at $s = 2$ | `ShiftedOrdinary.shiftedExterior_ordinary`, `ShiftedShort.shiftedExterior_strict`, `ShiftedDistance`, `ShiftedSame`, `ShiftedPair`, `ShiftedPay`, `ShiftedShort*`, `ShiftedTiny` |
| §5 | Unified first rational crossing ($s \in \lbrace 0, 1, 2 \rbrace$) and zero-score elimination ($s = 2$) | `ShiftedNoCore.shifted_noCore_reduction`, `ShiftedNoCore.shifted_noCore_bound`, `NoCoreBoundary`, `FlatBoundary`, `ShiftedMotion`, `MinBoundary`, `Moving*`, `Copy*`, `ShiftedZero`, `ZeroRepair`, `ZeroComplete`, `ShiftedTerminal` |
| §6–§7 | Ferrers nesting (including private one-sided `qsum_one_side`), one-neighborhood averaging, and directed symmetrization | `Fdf.qsum_ferrers`, `Fdf.qsum_clone_bounds`, `ShiftedDeletion.shifted_neighborhood` |
| §8 | Unified positive-core closure: analytic large range ($r \ge 15$) and kernel-checked finite range ($2 \le r \le 14$, 39 pairs and 379 individually tested positive splits) | `ShiftedHasCore`, `ShiftedBest`, `ShiftedPositive`, `ShiftedDeficit`, `ShiftedShortSide`, `ShiftedLarge.shiftedBest_large`, `ShiftedScalar`, `ShiftedMiddle.shiftedBest_finite`, `ShiftedPhi`, `ShiftedCheck`, `ShiftedNumbers` (`ShiftedFinite.checked`), `ShiftedFinite` |
| §9.1 | Nonuniqueness: oriented graphs ($N \ge 4$) and $3$-graphs (every $N \ge 9$) | `Nonuniqueness.fdf_arc_nonuniqueness_all_N`, `Nonuniqueness.fdf_triple_nonuniqueness_all_N` |
| §9.2 | Exact dense defect identity and equality structure ($M \ge \lfloor N^2/3 \rfloor$) | `Dense.fdf_exact_difference`, `Equality.fdf_dense_equality_structure` |
| §9.2 | Ferrers nesting equivalence and local quadratic shadow rigidity | `Nesting.clean_iff_nested`, `Nesting.balanced_structure_iff`, `Perturbation.perturbation`, `Perturbation.local_rigidity` |
| §9.3 | Sharp eight-row classification and exact losses on $(1,1,-2)$ and $(2,-2,-2)$ (Thm. 9.5) | `MultipartiteClassification`, `MultipartiteRealizability.multipartite_equality_realizable_iff`, `realizableSizePatterns_realized`, `excluded_row_11m2_sharp`, `excluded_row_2m2m2_sharp` |
| §9.3 | Labelled-triple-preserving balancing ($\le 2$ transfer steps; $K_{4,2,1}$ sharpness at $N = 7$, Thm. 9.6) and self-conjugate Ferrers characterization ($2^n$ diagrams on $K_{n,n,n}$, Rem. 9.7) | `BalancedRepresentation.transferVertex_FDF_eq`, `balanced_representation_of_multipartite_extremizer`, `two_moves_needed_at_7`, `balanced_mul3_self_conjugate_ferrers`, `selfConjFerrers_is_extremizer`, `card_selfConjFerrers` |

---

## 1. Frozen v1.0.0 Proof Architecture (75 Modules, $N = 3n$)

The proof establishes that for every integer $n \ge 0$ and every $\vec{C}_4$-free oriented graph $\Gamma$ on $3n$ vertices,

```math
2\,\lvert\mathrm{FDF}(\Gamma)\rvert \le n^2(5n-3).
```

Equivalently, setting $H(\Gamma) = \sum_v d_v^2 - 2nM - 4T - 2n^3$ (formalized as $\mathrm{h3} = 3H$) and $D(\Gamma) = \sum_v (n - o_v)(n - o_v - 1)$, the global counting identity (`GlobalCount`, `GlobalFrozen`) rewrites the conjecture as $H(\Gamma) \le D(\Gamma)$.

```mermaid
flowchart TD
    Basic["Basic (107L)<br/>bit, adj, oriented, clean, deg, arcs, squares, tri6, phi2, err, jj, cost, qsum, deficit, h3, score, pot"]

    subgraph GlobalRed["Global Reduction (4 files, 337L)"]
        GL["GlobalLocal (62L)"] --> GA["GlobalAlgebra (104L)"] --> GC["GlobalCount (120L)"] --> GF["GlobalFrozen (51L)"]
    end

    subgraph CoreOuter["Core Repair & Peripheral Inequality (19 files, 2674L)"]
        CS["CoreSums (63L)"]
        CP["CoreParity (87L)"]
        CPhi["CorePhi (121L)"]
        CSp["CoreSplit (209L)"]
        CZ["CoreZ (70L)"]
        CR["CoreRepair (411L)"]
        CC["CoreCombine (114L)"]
        OS["OuterScalar (103L)"]
        OW["OuterWeights (139L)"]
        OP["OuterPay (172L)"]
        OE["OuterExpand (220L)"]
        OC["OuterCompress (171L)"]
        OF["OuterFlow (178L)"]
        OG["OuterGuard (233L)"]
        COC["CoreOuterCompat (47L)"]
        COB["CoreOuterBridge (111L)"]
        CBC["CoreBestCaps (41L)"]
        CB["CoreBest (80L)"]
        CS --> CSp --> CZ
        CPhi --> CZ
        CP --> CR
        CSp --> CR --> CC
        CZ --> CC
        CP --> OP --> OF
        OS --> OF
        OW --> OF
        CP --> OE
        CS --> OE --> OC --> OG
        OF --> OG
        CC --> COC
        OE --> COC --> COB
        OG --> COB
        CBC --> CB
        COB --> CB
    end

    subgraph CoordFam["Positive Core Existence & Optimization (15 files, 1394L)"]
        CM["CoordMax (72L)"]
        CPa["CoordPairs (90L)"]
        CSc["CoordScale (82L)"]
        CU["CoordUniform (123L)"]
        CRo["CoordRound (104L)"]
        CEx["CoordExpand (103L)"]
        CDe["CoordDelete (86L)"]
        CJ["CoordJump (99L)"]
        CMo["CoordMove (109L)"]
        CTw["CoordTwin (92L)"]
        CPt["CoordPart (127L)"]
        CMu["CoordMultipartite (117L)"]
        CExi["CoordExistence (68L)"]
        CPi["CoordPieces (47L)"]
        OD["OuterDeficit (104L)"]
        CCo["CoordCore (75L)"]
        CM --> CSc --> CRo
        CPa --> CSc
        CM --> CU --> CRo
        CPa --> CU
        CPa --> CEx --> CB
        CM --> CDe
        CPa --> CDe --> CJ --> CPi
        CDe --> CBC
        CPa --> CMo --> CTw --> CPt --> CMu --> CExi
        CJ --> CTw
        CRo --> CExi
        CJ --> OD
        CPa --> OD
        CPi --> CCo
        CExi --> CCo
        CB --> CCo
        OD --> CCo
    end

    subgraph FerrersFam["Ferrers Independent-Side Base Case (12 files, 1259L)"]
        GS["GlobalSort (35L)"]
        GB["GlobalBubble (117L)"]
        GT["GlobalTransport (113L)"]
        FB["FerrersBasic (155L)"]
        FF["FerrersFinish (77L)"]
        FN["FerrersNesting (114L)"]
        FSl["FerrersSlots (150L)"]
        FI["FerrersInternal (84L)"]
        FBu["FerrersBudget (140L)"]
        FM["FerrersMissing (76L)"]
        FA["FerrersAssemble (131L)"]
        Fe["Ferrers (67L)"]
        FB --> FF --> FM
        FB --> FN --> FI
        FB --> FSl --> FI --> FBu --> FM --> FA --> Fe
        GB --> GT --> Fe
        FF --> GT
        FN --> GT
        GS --> Fe
    end

    subgraph CloneFam["Directed Clone Symmetrization (5 files, 720L)"]
        ClS["CloneScalar (88L)"] --> ClL["CloneLocal (115L)"] --> ClP["ClonePhi (132L)"] --> ClE["CloneEdges (107L)"] --> Cl["Clone (278L)"]
    end

    subgraph ScalarFam["Asymptotic & Finite Closure (18 files, 671L)"]
        LS["LargeScalar (101L)"]
        SCh["SmallCheck (28L)"] --> SCo["SmallConvex (76L)"]
        SCo --> SN["SmallNumA..K (11 files, 127L)"] --> SF["SmallFinite (39L)"] --> SSc["SmallScalar (24L)"]
        SCo --> SSC["SmallScalarCore (218L)"] --> SSc
        SSc --> SB["SmallBridge (58L)"] --> CCo
        LS --> SB
    end

    Root["TargetFonDerFlaassConjecture (25L)"]

    Basic --> GL
    Basic --> CS
    Basic --> CP
    Basic --> CPhi
    Basic --> OS
    Basic --> OW
    Basic --> CM
    Basic --> CPa
    Basic --> GS
    Basic --> GB
    Basic --> FB
    Basic --> ClS
    Basic --> LS
    Basic --> SCh

    CSp --> CDe
    CS --> CMo

    GF --> Root
    CCo --> Root
    Cl --> Root
    Fe --> Root
```

---

## 2. Subsystem Breakdown and Complete Module Inventory (All 75 Files)

All modules below live under `lean/Conjectures/TuranHypergraphs/TargetFonDerFlaassConjecture/` except the root entry file `lean/Conjectures/TuranHypergraphs/TargetFonDerFlaassConjecture.lean`.

### A. Core Definitions (`Basic`, 1 file, 107 lines)
| Module | Lines | Local Imports | Key Declarations |
|---|---:|---|---|
| `Basic` | 107 | *(none)* | `bit`, `adj`, `oriented`, `clean`, `symm0`, `deg`, `arcs`, `squares`, `tri6`, `phi2`, `miss`, `err`, `jj`, `cost`, `qsum`, `deficit`, `h3`, `score`, `pot`, `adj_symm0`, `bit_adj` |

### B. Global Identity and Problem Reduction (`GlobalReduction`, 4 files, 337 lines)
| Module | Lines | Local Imports | Key Declarations |
|---|---:|---|---|
| `GlobalLocal` | 62 | `Basic` | `globalGood`, `globalGoodOrd`, `globalLocal_eq` |
| `GlobalAlgebra` | 104 | `GlobalLocal` | `globalSum3`, `globalSum3_eq`, `globalDeficit_eq` |
| `GlobalCount` | 120 | `GlobalAlgebra` | `globalFDF`, `globalOrd`, `globalCount_eq` |
| `GlobalFrozen` | 51 | `GlobalCount` | `globalBound_of_ineq`, `frozen_from_ineq` |

### C. Optimizing Core, Parity Repair, and Degree–Triangle Bounds (`Core*`, 11 files, 1,354 lines)
| Module | Lines | Local Imports | Key Declarations |
|---|---:|---|---|
| `CoreSums` | 63 | `Basic` | `corePairSum`, `coreTripleSum`, `corePairSum_union`, `coreTripleSum_union` |
| `CoreParity` | 87 | `Basic` | `coreOddBit`, `coreOdd6`, `coreOdd6_eq`, `coreOddBit_twice`, `coreOddBit_flip_last` |
| `CorePhi` | 121 | `Basic` | `core_phi2_le` ($\Phi(R) \le Kf + f^2/K$) |
| `CoreSplit` | 209 | `CoreSums` | `coreMiss`, `coreCut`, `coreJ`, `coreJ_symm0`, `coreJ_arcs`, `coreJ_squares_split`, `coreJ_tri6_split`, `coreJ_phi2_split`, `coreJ_arcs_adj` |
| `CoreZ` | 70 | `CorePhi`, `CoreSplit` | `corePhi_total`, `corePhi_sides`, `coreZ_sides` |
| `CoreRepair` | 411 | `CoreParity`, `CoreSplit` | `coreFix`, `coreH6`, `coreH6_eq`, `coreH6_adj`, `coreOdd_core_change`, `coreOdd_pair_change`, `coreFix_odd6_sub`, `coreMixed_sharp`, `coreRepair_sharp` |
| `CoreCombine` | 114 | `CoreRepair`, `CoreZ` | `coreMinMissSum`, `coreFix_perfect`, `coreCombinedZ`, `coreCombined_total`, `coreCombined_sides` |
| `CoreOuterCompat` | 47 | `CoreCombine`, `OuterExpand` | `coreFix_outerPerfectAB`, `coreFix_outerSmall_sum`, `coreOuterToH6_raw` |
| `CoreOuterBridge` | 111 | `CoreOuterCompat`, `OuterGuard` | `coreOuterToH6`, `coreOuterOfExpansion`, `coreFull_total`, `coreFull_sides` |
| `CoreBestCaps` | 41 | `CoordDelete` | `coreBestCaps` |
| `CoreBest` | 80 | `CoreBestCaps`, `CoordExpand`, `CoreOuterBridge` | `coreBest_total`, `coreBest_sides` |

### D. Peripheral Inequality and Global Deficit Chain (`Outer*`, 8 files, 1,320 lines)
| Module | Lines | Local Imports | Key Declarations |
|---|---:|---|---|
| `OuterScalar` | 103 | `Basic` | `outerWeight`, `outer_point_hi`, `outer_cross_hi`, `outer_same_hi`, `outer_same_edge`, `outer_point_exact` |
| `OuterWeights` | 139 | `Basic` | `outerWeighted`, `outerWeighted_nonneg` (affine endpoint / multilinear interpolation) |
| `OuterPay` | 172 | `CoreParity` | `outerTriple`, `outerCrossFree`, `outerDemand`, `outer_pay_budget` |
| `OuterExpand` | 220 | `CoreParity`, `CoreSums` | `outerMiss`, `outerDiff`, `outerPair`, `outerPoint`, `outerU3`, `outerPerfectAB`, `outer_expand` |
| `OuterCompress` | 171 | `OuterExpand` | `outerMissingSet`, `outerType`, `outerSize`, `outerSmall`, `outerDist`, `outerDist_comp`, `outer_choose_missing`, `outerDist_limited` |
| `OuterFlow` | 178 | `OuterScalar`, `OuterPay`, `OuterWeights` | `outerOpp`, `outerChosen`, `outerLamb`, `outerExtra`, `outerBias`, `outerSameBill`, `outer_flow` |
| `OuterGuard` | 233 | `OuterCompress`, `OuterFlow` | `outerDelta`, `outer_guard` |
| `OuterDeficit` | 104 | `CoordJump`, `CoordPairs` | `deficit_nonneg`, `deficit_chain` |

### E. Self-Contained Existence of a Positive Core & Master Core Assembly (`Coord*`, 15 files, 1,394 lines)
| Module | Lines | Local Imports | Key Declarations |
|---|---:|---|---|
| `CoordMax` | 72 | `Basic` | `hasCore`, `bestCore`, `coord_opt`, `coord_bounds` |
| `CoordPairs` | 90 | `Basic` | `links`, `links_diag`, `links_missing`, `arcs_union`, `score_linear`, `score_add`, `score_swap`, `pot_swap` |
| `CoordScale` | 82 | `CoordPairs`, `CoordMax` | `coordLift`, `lift_oriented`, `lift_score`, `lift_h3` |
| `CoordUniform` | 123 | `CoordPairs`, `CoordMax` | `coord_forces_right`, `coord_flat_value`, `coord_flat_round` |
| `CoordRound` | 104 | `CoordScale`, `CoordUniform` | `coordFixed`, `coord_round` |
| `CoordExpand` | 103 | `CoordPairs` | `coord_extend_value`, `coord_extend` |
| `CoordDelete` | 86 | `CoordPairs`, `CoordMax`, `CoreSplit` | `score_erase_left`, `coord_delta_aux`, `coord_delta` |
| `CoordJump` | 99 | `CoordDelete` | `coord_score_move`, `coordConditional`, `coord_no_jump`, `coord_h3_cap` |
| `CoordMove` | 109 | `CoordPairs`, `CoreSums` | `coordRemap`, `coord_remap_oriented`, `coordContribution`, `coord_move_tri`, `coord_move_h3` |
| `CoordTwin` | 92 | `CoordMove`, `CoordJump` | `coordFlat`, `coordCopy`, `coordTwo`, `coord_two_convex`, `coord_best_flat` |
| `CoordPart` | 127 | `CoordTwin` | `coordClass`, `coordPartCost`, `coord_flat_tri`, `coord_flat_h3`, `coord_class_small` |
| `CoordMultipartite` | 117 | `CoordPart` | `coord_cost_mono`, `coord_flat_cost`, `coord_flat_nonpos` |
| `CoordExistence` | 68 | `CoordMultipartite`, `CoordRound` | `coord_big_positive`, `coord_positive` |
| `CoordPieces` | 47 | `CoordJump` | `coord_pieces`, `coord_pot_bound`, `coord_err_swap` |
| `CoordCore` | 75 | `CoordPieces`, `CoordExistence`, `CoreBest`, `OuterDeficit`, `SmallBridge` | `coord_conditional`, `coordDirected`, `coord_complete` |

### F. Independent-Side Directed Dispersion Bound (`Ferrers*` + Helpers, 12 files, 1,259 lines)
| Module | Lines | Local Imports | Key Declarations |
|---|---:|---|---|
| `GlobalSort` | 35 | `Basic` | `globalSortedEnum`, `globalSortedEnumAnti` |
| `GlobalBubble` | 117 | `Basic` | `globalX`, `globalP`, `globalL`, `globalBubble` |
| `GlobalTransport` | 113 | `GlobalBubble`, `FerrersFinish`, `FerrersNesting` | `globalIdx`, `ferrers_cut_sum_eq` |
| `FerrersBasic` | 155 | `Basic` | `fdef`, `fT`, `fMiss`, `fIn`, `fInternalLoss`, `ferrers_cost_sum`, `ferrers_qsum_integral`, `ferrers_cut` |
| `FerrersFinish` | 77 | `FerrersBasic` | `ferrers_sum_squares`, `ferrers_finish`, `fPrefix`, `ferrers_sum_cut` |
| `FerrersNesting` | 114 | `FerrersBasic` | `fFill`, `fGap`, `fInv`, `ferrers_fill_sdiff_gap`, `ferrers_inv_le_gap` (uses `clean G`) |
| `FerrersSlots` | 150 | `FerrersBasic` | `fslot`, `ferrers_slot_shift`, `ferrers_slot_sum`, `ferrers_slot_partition`, `ferrers_slot_arc_bound` |
| `FerrersInternal` | 84 | `FerrersSlots`, `FerrersNesting` | `fAhead`, `fBehind`, `fLate`, `fLateOut`, `fEarlyOut`, `ferrers_deg_split`, `ferrers_arc_cost` |
| `FerrersBudget` | 140 | `FerrersInternal` | `ferrers_pivot_budget`, `ferrers_early_budget`, `ferrers_slack_budget`, `ferrers_pivot_real`, `ferrers_pivot_full` |
| `FerrersMissing` | 76 | `FerrersBudget`, `FerrersFinish` | `fPrior`, `ferrers_missing_swap`, `ferrers_missing_pay` |
| `FerrersAssemble` | 131 | `FerrersMissing` | `ferrers_internal_row`, `ferrers_no_arcs_independent`, `ferrers_assemble` |
| `Ferrers` | 67 | `FerrersAssemble`, `GlobalTransport`, `GlobalSort` | `ferrers_sorted_prefix_card`, `qsum_ferrers` |

### G. Directed Clone Symmetrization (`Clone*`, 5 files, 720 lines)
| Module | Lines | Local Imports | Key Declarations |
|---|---:|---|---|
| `CloneScalar` | 88 | `Basic` | `clone_cost_support`, `clone_cost_jensen`, `clone_cost_drop`, `clone_oriented_pull`, `clone_clean_pull` |
| `CloneLocal` | 115 | `CloneScalar` | `clonePatch`, `cloneLift`, `cloneD`, `cloneQ`, `cloneSplit`, `clone_qsum_eq`, `clone_q_mean` |
| `ClonePhi` | 132 | `CloneLocal` | `cloneLin`, `cloneTri`, `cloneK`, `clone_k_sum`, `clone_phi_mean` |
| `CloneEdges` | 107 | `ClonePhi` | `clone_arc_mean`, `clone_miss_mean`, `clone_err_mean` |
| `Clone` | 278 | `CloneEdges` | `clonePotential`, `clone_split_bound`, `clone_potential_mean`, `clone_phi_cap`, `clone_potential_bound`, `qsum_clone_bounds` |

### H. Asymptotic ($r \ge 40$) and Finite ($2 \le r \le 39$) Scalar Closure (`LargeScalar`, `Small*`, 18 files, 671 lines)
| Module | Lines | Local Imports | Key Declarations |
|---|---:|---|---|
| `LargeScalar` | 101 | `Basic` | `large_scalar` |
| `SmallCheck` | 28 | `Basic` | `smallBase`, `smallD`, `smallDA`, `smallDB`, `smallDen`, `smallS`, `smallT`, `smallPoly`, `smallHCap`, `smallHPoly`, `smallQMin`, `smallLo`, `smallElo` |
| `SmallConvex` | 76 | `SmallCheck` | `smallF0`, `smallF1`, `smallF2`, `smallPiece`, `smallCellFast`, `smallRFast`, `smallPieceSound` |
| `SmallNumA`–`SmallNumK` | 127 | `SmallConvex` | `smallNumA` ($2 \le r \le 22$), `smallNumB` ($23 \le r \le 26$), `smallNumC` ($27 \le r \le 29$), `smallNumD` ($30 \le r \le 31$), `smallNumE` ($32 \le r \le 33$), `smallNumF`–`smallNumK` ($r = 34, \dots, 39$), verified by `decide +kernel` (9,583 $(r,\alpha,e)$ triples scanned; 9,517 active interval-endpoint cells) |
| `SmallFinite` | 39 | `SmallNumA`–`SmallNumK` | `smallRFastChecked` |
| `SmallScalarCore` | 218 | `SmallConvex` | `smallScalarCore` |
| `SmallScalar` | 24 | `SmallScalarCore`, `SmallFinite` | `smallScalar` |
| `SmallBridge` | 58 | `SmallScalar`, `LargeScalar` | `allScalar` |

### I. Top-Level Entry (`ROOT`, 1 file, 25 lines)
| Module | Lines | Local Imports | Key Declarations |
|---|---:|---|---|
| `TargetFonDerFlaassConjecture` | 25 | `CoordCore`, `Clone`, `Ferrers`, `GlobalFrozen` | `Conjectures.TuranHypergraphs.TargetFonDerFlaassConjecture` |

---

## 3. Paper-to-Lean Correspondence Map

| Paper Section | Mathematical Statement | Lean Module(s) & Declaration(s) |
|---|---|---|
| §1 | Main Theorem: $2\lvert\mathrm{FDF}(\Gamma)\rvert \le n^2(5n-3)$ on $3n$ vertices | `TargetFonDerFlaassConjecture` |
| §1 | Corollary: Arbitrary $N$ bound and density $\ge \frac{4}{9}(1-o(1))$ | `Corollaries.lean` (standalone packaging extension) |
| §2 | Global ordered-triple identity $2\lvert\mathrm{FDF}\rvert - n^2(5n-3) = H - D$ | `GlobalLocal.globalLocal_eq`, `GlobalAlgebra.globalSum3_eq`, `GlobalCount.globalCount_eq`, `GlobalFrozen.frozen_from_ineq` |
| §3 | Maximizing core $(A,B)$, degree caps $D_A, D_B$, and $e \le D_i(r-D_i)$ | `CoordMax.coord_opt`, `CoordMax.coord_bounds`, `CoordDelete.coord_delta`, `CoreBestCaps.coreBestCaps` |
| §3 | General degree–triangle bound $\Phi(R) \le Kf + f^2/K$ & side split | `CorePhi.core_phi2_le`, `CoreSplit.coreJ_phi2_split`, `CoreZ.corePhi_total`, `CoreZ.corePhi_sides`, `CoreZ.coreZ_sides` |
| §3 | Core repair parity identity and sharp lower bound on $H(G') - H(G)$ | `CoreParity.coreOdd6_eq`, `CoreRepair.coreOdd_core_change`, `CoreRepair.coreRepair_sharp` |
| §4 | Subset extension quadratic inequality & multilinear lifting | `CoordExpand.coord_extend`, `OuterWeights.outerWeighted_nonneg` |
| §4 | Peripheral expansion, compression, triple discharging & guard $H(G') \le r\alpha\beta - 2r\sum u_z$ | `OuterExpand.outer_expand`, `OuterCompress.outer_choose_missing`, `OuterPay.outer_pay_budget`, `OuterFlow.outer_flow`, `OuterGuard.outer_guard` |
| §4 | Combined shadow upper bounds on $H + 2(n-r)k$ | `CoreCombine.coreCombined_total`, `CoreCombine.coreCombined_sides`, `CoreBest.coreBest_total`, `CoreBest.coreBest_sides` |
| §5 | Twin inflation, discrete quadratic convexity, complete multipartite shadow & fiber rounding | `CoordScale.lift_h3`, `CoordJump.coord_no_jump`, `CoordTwin.coord_two_convex`, `CoordTwin.coord_best_flat`, `CoordPart.coord_flat_h3`, `CoordMultipartite.coord_flat_nonpos`, `CoordRound.coord_round`, `CoordExistence.coord_positive` |
| §6 | Layer-cake decomposition, column-bubble transport, $\vec{C}_4$-free nesting, slot accounting ($b=0$) | `FerrersBasic.ferrers_qsum_integral`, `FerrersBasic.ferrers_cut`, `GlobalBubble.globalBubble`, `GlobalTransport.ferrers_cut_sum_eq`, `FerrersNesting.ferrers_inv_le_gap`, `FerrersSlots.ferrers_slot_partition`, `FerrersMissing.ferrers_missing_pay`, `Ferrers.qsum_ferrers` |
| §7 | Directed clone symmetrization & combined potential drift ($b \ge 0$) | `CloneScalar.clone_clean_pull`, `CloneScalar.clone_cost_jensen`, `CloneLocal.clone_q_mean`, `ClonePhi.clone_phi_mean`, `CloneEdges.clone_err_mean`, `Clone.clone_potential_mean`, `Clone.qsum_clone_bounds` |
| §8 | Global Cauchy–Schwarz deficit chain & exact polynomial closure for $r \ge 40$ | `OuterDeficit.deficit_chain`, `LargeScalar.large_scalar` |
| §8 | Shift elimination of $n$, quadratic convexity reduction, and finite kernel verification for $2 \le r \le 39$ | `SmallConvex.smallPieceSound`, `SmallScalarCore.smallScalarCore`, `SmallFinite.smallRFastChecked`, `SmallNumA`–`SmallNumK`, `SmallBridge.allScalar` |
| §8 | Final assembly of all ingredients | `CoordCore.coord_complete`, `TargetFonDerFlaassConjecture` |
