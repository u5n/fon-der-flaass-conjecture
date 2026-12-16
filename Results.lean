import Conjectures.TuranHypergraphs.TargetFonDerFlaassConjecture
import FonDerFlaassV2.Main

/-!
# Public results

The frozen v1 theorem settles orders divisible by three. The v2 modules prove
the exact bound, attainment, complementary Turán `(3,4)`-graph lower bound,
and explicit density threshold at every order `N ≥ 0`, together with all-order
nonuniqueness, Ferrers nesting equivalence, local quadratic shadow rigidity,
dense equality structure, and complete multipartite classification for `N ≥ 7`.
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
