import FonDerFlaassV2.Complement

open Finset Fdf
open scoped Classical
noncomputable section

namespace FonDerFlaassV2

/-- If every triple were good, the six possible cyclic orders would all be
forbidden, yet the degree and non-isolation tests force one of them. -/
theorem not_four_good {V : Type} {G : V → V → Prop}
    (ho : oriented G) (hc : clean G) (a b c d : V)
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
    (h1 : globalGood G {a,b,c}) (h2 : globalGood G {a,b,d})
    (h3 : globalGood G {a,c,d}) (h4 : globalGood G {b,c,d}) : False := by
  have noCycle {w x y z : V} (hwx : w ≠ x) (hwy : w ≠ y) (hwz : w ≠ z)
      (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) :
      ¬ (G w x ∧ G x y ∧ G y z ∧ G z w ∧ ¬ G w y ∧ ¬ G y w ∧ ¬ G x z ∧ ¬ G z x) :=
    fun edges => hc ⟨w, x, y, z, hwx, hwy, hwz, hxy, hxz, hyz, edges⟩
  have abcd := noCycle hab hac had hbc hbd hcd
  have abdc := noCycle hab had hac hbd hbc hcd.symm
  have acbd := noCycle hac hab had hbc.symm hcd hbd
  have acdb := noCycle hac had hab hcd hbc.symm hbd.symm
  have adbc := noCycle had hab hac hbd.symm hcd.symm hbc
  have adcb := noCycle had hac hab hcd.symm hbd.symm hbc.symm
  rw [globalGood_triple_iff ho hab hac hbc] at h1
  rw [globalGood_triple_iff ho hab had hbd] at h2
  rw [globalGood_triple_iff ho hac had hcd] at h3
  rw [globalGood_triple_iff ho hbc hbd hcd] at h4
  simp only [adj] at h1 h2 h3 h4
  rcases h1 with ⟨(h | h) | (h | h), rest⟩ <;> grind only

private theorem triple_in_complement {N : ℕ} (G : Fin N → Fin N → Prop)
    (a b c : Fin N) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (h : ¬ globalGood G {a,b,c}) : {a,b,c} ∈ complement N G := by
  apply mem_filter.mpr
  refine ⟨mem_powersetCard.mpr ⟨subset_univ _, ?_⟩, h⟩
  exact card_eq_three.mpr ⟨a,b,c,hab,hac,hbc,rfl⟩

theorem complement_covers_four {N : ℕ} (G : Fin N → Fin N → Prop)
    (ho : oriented G) (hc : clean G) (a b c d : Fin N)
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) :
    {a,b,c} ∈ complement N G ∨ {a,b,d} ∈ complement N G ∨
      {a,c,d} ∈ complement N G ∨ {b,c,d} ∈ complement N G := by
  by_cases h1 : globalGood G {a,b,c}
  · by_cases h2 : globalGood G {a,b,d}
    · by_cases h3 : globalGood G {a,c,d}
      · right; right; right
        apply triple_in_complement G b c d hbc hbd hcd
        intro h4
        exact not_four_good ho hc a b c d hab hac had hbc hbd hcd
          (by convert h1 using 1; ext x; simp)
          (by convert h2 using 1; ext x; simp)
          (by convert h3 using 1; ext x; simp)
          (by convert h4 using 1; ext x; simp)
      · exact Or.inr (Or.inr (Or.inl (triple_in_complement G a c d hac had hcd h3)))
    · exact Or.inr (Or.inl (triple_in_complement G a b d hab had hbd h2))
  · exact Or.inl (triple_in_complement G a b c hab hac hbc h1)

theorem fdf_exact_four (G : Fin 4 → Fin 4 → Prop) (ho : oriented G) (hc : clean G) :
    2 * (FDF 4 G).card ≤ fdfExactBound2 4 := by
  have h := complement_covers_four G ho hc 0 1 2 3 (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)
  have hne : (complement 4 G).Nonempty := by
    rcases h with h | h | h | h <;> exact ⟨_, h⟩
  have hp := card_pos.mpr hne
  have hs := fdf_add_complement_card 4 G
  norm_num [Nat.choose] at hs
  norm_num [fdfExactBound2]
  omega

end FonDerFlaassV2
