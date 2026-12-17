import Conjectures.TuranHypergraphs.TargetFonDerFlaassConjecture
import FonDerFlaassV2.Main

/-!
# Public results

The frozen v1 theorem settles orders divisible by three. The v2 modules prove
the exact bound, attainment, complementary Turán `(3,4)`-graph lower bound,
and explicit density threshold at every order `N ≥ 0`, together with all-order
nonuniqueness, Ferrers nesting equivalence, local quadratic shadow rigidity,
dense equality structure, sharp 8-row realizability of complete multipartite
extremizers, and labelled-triple-preserving balanced representation for `N ≥ 7`.
-/

#check Conjectures.TuranHypergraphs.TargetFonDerFlaassConjecture
#check FonDerFlaassV2.fdf_exact_all_N
#check FonDerFlaassV2.fdf_exact_all_N_card
#check FonDerFlaassV2.fdf_exact_sharp_all_N
#check FonDerFlaassV2.cyclic_upper_bound
#check FonDerFlaassV2.turan34_exact_all_N
#check FonDerFlaassV2.turan34_exact_sharp_all_N
#check FonDerFlaassV2.turan34_asymptotic_all_N
#check FonDerFlaassV2.fdf_arc_nonuniqueness_all_N
#check FonDerFlaassV2.fdf_triple_nonuniqueness_all_N
#check FonDerFlaassV2.fdf_dense_equality_structure
#check FonDerFlaassV2.clean_iff_nested
#check FonDerFlaassV2.balanced_structure_iff
#check FonDerFlaassV2.perturbation
#check FonDerFlaassV2.local_rigidity
#check FonDerFlaassV2.multipartite_equality_iff
#check FonDerFlaassV2.multipartite_equality_realizable_iff
#check FonDerFlaassV2.realizableSizePatterns_realized
#check FonDerFlaassV2.excluded_row_11m2_sharp
#check FonDerFlaassV2.excluded_row_2m2m2_sharp
#check FonDerFlaassV2.transferVertex_FDF_eq
#check FonDerFlaassV2.balanced_representation_of_multipartite_extremizer
#check FonDerFlaassV2.two_moves_needed_at_7
#check FonDerFlaassV2.balanced_mul3_self_conjugate_ferrers
#check FonDerFlaassV2.selfConjFerrers_is_extremizer
#check FonDerFlaassV2.card_selfConjFerrers
