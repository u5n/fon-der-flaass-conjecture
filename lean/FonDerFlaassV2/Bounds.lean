import Conjectures.TuranHypergraphs.TargetFonDerFlaassConjecture.GlobalCount

open Finset
open scoped BigOperators Classical

noncomputable section

namespace FonDerFlaassV2

def FDF (N : ℕ) (G : Fin N → Fin N → Prop) : Finset (Finset (Fin N)) :=
  Fdf.globalFDF G univ

/-- On three distinct vertices the defining conditions are three adjacency
tests and three exclusions of a pair of outgoing arcs. -/
theorem globalGood_triple_iff {V : Type} [DecidableEq V] {G : V → V → Prop}
    (ho : Fdf.oriented G)
    {x y z : V} (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) :
    Fdf.globalGood G {x, y, z} ↔
    (Fdf.adj G x y ∨ Fdf.adj G x z) ∧ (Fdf.adj G y x ∨ Fdf.adj G y z) ∧
    (Fdf.adj G z x ∨ Fdf.adj G z y) ∧
    ¬ (G x y ∧ G x z) ∧ ¬ (G y x ∧ G y z) ∧ ¬ (G z x ∧ G z y) := by
  simp [Fdf.globalGood, Fdf.adj, ho.1, hxy, hxz, hyz, Ne.symm hxy, Ne.symm hxz,
    Ne.symm hyz]
  constructor
  · rintro ⟨⟨p1, p2, p3⟩, ⟨q1, _⟩, ⟨q2, _⟩, q3, _⟩
    exact ⟨p1, p2, p3, q1, q2, q3⟩
  · rintro ⟨p1, p2, p3, q1, q2, q3⟩
    exact ⟨⟨p1, p2, p3⟩, ⟨q1, fun h k => q1 k h⟩, ⟨q2, fun h k => q2 k h⟩, q3, fun h k => q3 k h⟩

def fdfExactBound2 (N : ℕ) : ℕ :=
  let n := N / 3
  match N % 3 with
  | 0 => n ^ 2 * (5 * n - 3)
  | 1 => n * (5 * n ^ 2 + 2 * n - 1)
  | _ => n * (n + 1) * (5 * n + 2)

def fdfExactBound (N : ℕ) : ℕ := fdfExactBound2 N / 2

def turan34ExactLowerBound (N : ℕ) : ℕ := N.choose 3 - fdfExactBound N

@[simp] theorem fdfExactBound2_mul3 (n : ℕ) :
    fdfExactBound2 (3 * n) = n ^ 2 * (5 * n - 3) := by
  have hd : 3 * n / 3 = n := by omega
  have hm : 3 * n % 3 = 0 := by omega
  simp [fdfExactBound2, hd, hm]

@[simp] theorem fdfExactBound2_mul3_add1 (n : ℕ) :
    fdfExactBound2 (3 * n + 1) = n * (5 * n ^ 2 + 2 * n - 1) := by
  have hd : (3 * n + 1) / 3 = n := by omega
  have hm : (3 * n + 1) % 3 = 1 := by omega
  simp [fdfExactBound2, hd, hm]

@[simp] theorem fdfExactBound2_mul3_add2 (n : ℕ) :
    fdfExactBound2 (3 * n + 2) = n * (n + 1) * (5 * n + 2) := by
  have hd : (3 * n + 2) / 3 = n := by omega
  have hm : (3 * n + 2) % 3 = 2 := by omega
  simp [fdfExactBound2, hd, hm]

theorem cast_fdfExactBound2_mul3 (n : ℕ) :
    (fdfExactBound2 (3 * n) : ℤ) = (n : ℤ) ^ 2 * (5 * n - 3) := by
  rw [fdfExactBound2_mul3]
  by_cases hz : n = 0
  · simp [hz]
  · have hs : 3 ≤ 5 * n := by omega
    push_cast [Nat.cast_sub hs]
    rfl

theorem cast_fdfExactBound2_mul3_add1 (n : ℕ) :
    (fdfExactBound2 (3 * n + 1) : ℤ) =
      (n : ℤ) * (5 * n ^ 2 + 2 * n - 1) := by
  rw [fdfExactBound2_mul3_add1]
  by_cases hz : n = 0
  · simp [hz]
  · have hs : 1 ≤ 5 * n ^ 2 + 2 * n := by omega
    push_cast [Nat.cast_sub hs]
    rfl

theorem cast_fdfExactBound2_mul3_add2 (n : ℕ) :
    (fdfExactBound2 (3 * n + 2) : ℤ) =
      (n : ℤ) * (n + 1) * (5 * n + 2) := by
  rw [fdfExactBound2_mul3_add2]
  push_cast
  rfl

end FonDerFlaassV2
