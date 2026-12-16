import Mathlib.Data.Finset.Powerset
import Conjectures.TuranHypergraphs.TargetFonDerFlaassConjecture

/-!
Independent statement and axiom audit for
`Conjectures.TuranHypergraphs.TargetFonDerFlaassConjecture`.

This file restates the exact theorem type using only core Lean and Mathlib
`Finset` primitives (zero custom predicates or hidden definitions), verifies
definitional equality against the imported theorem, and prints its full axiom
dependency list.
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

#check @audit_target_fon_der_flaass_conjecture
#print axioms Conjectures.TuranHypergraphs.TargetFonDerFlaassConjecture
#print axioms audit_target_fon_der_flaass_conjecture
