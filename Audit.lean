import Mathlib.Data.Finset.Powerset
import Conjectures.TuranHypergraphs.TargetFonDerFlaassConjecture
import FonDerFlaassV2.Main

/-!
# Independent statement and dependency audit

Both top-level theorems expand the graph hypotheses and the triple predicate
using only core Lean and Mathlib `Finset` primitives (zero custom predicates).
Assigning the imported proofs directly checks definitional equality, and
`#print axioms` prints the exact logical dependency list of every headline
v1 and v2 declaration.
-/

set_option pp.universes false

theorem audit_target_fon_der_flaass_conjecture :
    (by
      classical
      exact
        ∀ (n : ℕ) (Γ : Fin (3 * n) → Fin (3 * n) → Prop),
          (∀ u, ¬ Γ u u) →
          (∀ u v, Γ u v → ¬ Γ v u) →
          (¬ ∃ a b c d : Fin (3 * n), a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧
            Γ a b ∧ Γ b c ∧ Γ c d ∧ Γ d a ∧ ¬ Γ a c ∧ ¬ Γ c a ∧ ¬ Γ b d ∧ ¬ Γ d b) →
          let FDF : Finset (Finset (Fin (3 * n))) :=
            ((Finset.univ : Finset (Fin (3 * n))).powersetCard 3).filter (fun e =>
              (∀ u ∈ e, ∃ v ∈ e, Γ u v ∨ Γ v u) ∧
              (∀ u ∈ e, ∀ v ∈ e, ∀ w ∈ e, Γ u v → Γ u w → v = w))
          2 * FDF.card ≤ n ^ 2 * (5 * n - 3)) :=
  Conjectures.TuranHypergraphs.TargetFonDerFlaassConjecture

theorem audit_fdf_exact_all_N :
    (by
      classical
      exact
        ∀ (N : ℕ) (Γ : Fin N → Fin N → Prop),
          ((∀ u, ¬ Γ u u) ∧ (∀ u v, Γ u v → ¬ Γ v u)) →
          (¬ ∃ a b c d : Fin N, a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧
            Γ a b ∧ Γ b c ∧ Γ c d ∧ Γ d a ∧ ¬ Γ a c ∧ ¬ Γ c a ∧ ¬ Γ b d ∧ ¬ Γ d b) →
          let triples : Finset (Finset (Fin N)) :=
            ((Finset.univ : Finset (Fin N)).powersetCard 3).filter (fun e =>
              (∀ u ∈ e, ∃ v ∈ e, Γ u v ∨ Γ v u) ∧
              (∀ u ∈ e, ∀ v ∈ e, ∀ w ∈ e, Γ u v → Γ u w → v = w))
          let n := N / 3
          2 * triples.card ≤
            match N % 3 with
            | 0 => n ^ 2 * (5 * n - 3)
            | 1 => n * (5 * n ^ 2 + 2 * n - 1)
            | _ => n * (n + 1) * (5 * n + 2)) :=
  FonDerFlaassV2.fdf_exact_all_N

#check @audit_target_fon_der_flaass_conjecture
#check @audit_fdf_exact_all_N

#print axioms Conjectures.TuranHypergraphs.TargetFonDerFlaassConjecture
#print axioms audit_target_fon_der_flaass_conjecture
#print axioms audit_fdf_exact_all_N
#print axioms FonDerFlaassV2.fdf_exact_all_N
#print axioms FonDerFlaassV2.fdf_exact_all_N_card
#print axioms FonDerFlaassV2.fdf_exact_sharp_all_N
#print axioms FonDerFlaassV2.cyclic_upper_bound
#print axioms FonDerFlaassV2.turan34_exact_all_N
#print axioms FonDerFlaassV2.turan34_exact_sharp_all_N
#print axioms FonDerFlaassV2.turan34_asymptotic_all_N
#print axioms FonDerFlaassV2.fdf_arc_nonuniqueness_all_N
#print axioms FonDerFlaassV2.fdf_triple_nonuniqueness_all_N
#print axioms FonDerFlaassV2.fdf_dense_equality_structure
#print axioms FonDerFlaassV2.clean_iff_nested
#print axioms FonDerFlaassV2.balanced_structure_iff
#print axioms FonDerFlaassV2.perturbation
#print axioms FonDerFlaassV2.fdf_exact_near_balanced
#print axioms FonDerFlaassV2.local_rigidity
#print axioms FonDerFlaassV2.multipartite_rigidity
#print axioms FonDerFlaassV2.multipartite_equality_iff
#print axioms FonDerFlaassV2.multipartite_equality_realizable_iff
#print axioms FonDerFlaassV2.realizableSizePatterns_realized
#print axioms FonDerFlaassV2.excluded_row_11m2_sharp
#print axioms FonDerFlaassV2.excluded_row_2m2m2_sharp
#print axioms FonDerFlaassV2.balanced_representation_of_multipartite_extremizer
#print axioms FonDerFlaassV2.two_moves_needed_at_7
#print axioms FonDerFlaassV2.balanced_mul3_self_conjugate_ferrers
#print axioms FonDerFlaassV2.selfConjFerrers_is_extremizer
#print axioms FonDerFlaassV2.card_selfConjFerrers
