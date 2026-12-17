import FonDerFlaassV2.MultipartiteRealizability

/-!
# Labelled-triple-preserving balancing of multipartite extremizers

For every clean oriented graph `G` of order `N ≥ 7` with a complete
multipartite undirected shadow attaining `2 |FDF(G)| = fdfExactBound2 N`,
`MultipartiteRealizability.multipartite_equality_realizable_iff` restricts the
ordered part sizes to eight exact rows. This module proves that at most two
single-vertex part transfers convert any such orientation into a clean
orientation `H` on a *balanced* complete tripartite shadow on the same vertex
set while preserving the *entire labelled triple set* `FDF N H = FDF N G`
(`balanced_representation_of_multipartite_extremizer`).

We also construct the explicit `K_{4,2,1}` extremizer at `N = 7` proving that
two transfer moves are strictly necessary (`two_moves_needed_at_7`).
-/

open Finset Fdf
open scoped BigOperators Classical
noncomputable section

namespace FonDerFlaassV2

variable {N : ℕ}

/-! ### Single-vertex uniform transfer move -/

/-- Eligibility predicate for transferring `x` from `X` to `Y` in a complete
tripartite orientation on `(X, Y, Z)`: `x ∈ X` beats all of `Y` and loses to
all of `Z`. -/
def TransferEligible (G : Fin N → Fin N → Prop) (X Y Z : Finset (Fin N)) (x : Fin N) : Prop :=
  TripartiteClasses G X Y Z ∧ x ∈ X ∧ (∀ y ∈ Y, G x y) ∧ (∀ z ∈ Z, G z x)

/-- Reoriented graph after moving `x` from `X` to `Y`: `x` now beats `X \ {x}`,
is nonadjacent to `Y`, keeps losing to `Z`, and all pairs not incident to `x`
are unchanged. -/
def transferVertex (G : Fin N → Fin N → Prop) (X : Finset (Fin N)) (x : Fin N)
    (u v : Fin N) : Prop :=
  if u = x then v ∈ X ∧ v ≠ x
  else if v = x then G u x
  else G u v

theorem transferVertex_oriented {G : Fin N → Fin N → Prop} {X Y Z : Finset (Fin N)} {x : Fin N}
    (ho : oriented G) (he : TransferEligible G X Y Z x) :
    oriented (transferVertex G X x) := by
  obtain ⟨ht, hxX, _, _⟩ := he
  constructor
  · intro u
    unfold transferVertex
    by_cases h1 : u = x
    · simp [h1]
    · simp [h1, ho.1 u]
  · intro u v huv hvu
    unfold transferVertex at huv hvu
    by_cases hux : u = x
    · subst hux
      simp only [ite_true] at huv
      have hvx : v ≠ u := huv.2
      simp only [hvx, ite_false, ite_true] at hvu
      exact ht.indepA huv.1 hxX (.inl hvu)
    · by_cases hvx : v = x
      · subst hvx
        simp only [hux, ite_false, ite_true] at huv
        simp only [ite_true] at hvu
        exact ht.indepA hvu.1 hxX (.inl huv)
      · simp only [hux, hvx, ite_false] at huv hvu
        exact ho.2 u v huv hvu

theorem transferVertex_adj {G : Fin N → Fin N → Prop} {X Y Z : Finset (Fin N)} {x : Fin N}
    (ho : oriented G) (he : TransferEligible G X Y Z x) (u v : Fin N) :
    adj (transferVertex G X x) u v ↔
      if u = x then v ∉ insert x Y
      else if v = x then u ∉ insert x Y
      else adj G u v := by
  obtain ⟨ht, hxX, hxY, hZx⟩ := he
  have hmem : ∀ w : Fin N, w ∈ X ∨ w ∈ Y ∨ w ∈ Z := by
    intro w
    have hw : w ∈ X ∪ Y ∪ Z := by rw [← ht.1]; exact mem_univ w
    rcases mem_union.mp hw with hXY | hZ
    · rcases mem_union.mp hXY with hX | hY
      · exact Or.inl hX
      · exact Or.inr (Or.inl hY)
    · exact Or.inr (Or.inr hZ)
  by_cases hux : u = x
  · subst hux
    simp only [ite_true, adj, transferVertex, mem_insert, not_or]
    constructor
    · rintro (⟨hvX, hvu⟩ | hvu)
      · refine ⟨hvu, fun hvY => disjoint_left.mp ht.2.1 hvX hvY⟩
      · by_cases hvu' : v = u
        · subst hvu'; simp only [ite_true] at hvu; exact absurd rfl hvu.2
        · simp only [hvu', ite_false] at hvu
          exact ⟨hvu', fun hvY => ho.2 u v (hxY v hvY) hvu⟩
    · rintro ⟨hvu, hvY⟩
      rcases hmem v with hvX | hvY' | hvZ
      · exact Or.inl ⟨hvX, hvu⟩
      · exact False.elim (hvY hvY')
      · refine Or.inr ?_; simp [hvu, hZx v hvZ]
  · by_cases hvx : v = x
    · subst hvx
      simp only [hux, ite_false, ite_true, adj, transferVertex, mem_insert, not_or, not_false_eq_true, true_and]
      constructor
      · rintro (huv | ⟨huX, _⟩)
        · exact fun huY => ho.2 v u (hxY u huY) huv
        · exact fun huY => disjoint_left.mp ht.2.1 huX huY
      · intro huY
        rcases hmem u with huX | huY' | huZ
        · exact Or.inr ⟨huX, hux⟩
        · exact False.elim (huY huY')
        · exact Or.inl (hZx u huZ)
    · simp [adj, transferVertex, hux, hvx]

theorem transferVertex_classes {G : Fin N → Fin N → Prop} {X Y Z : Finset (Fin N)} {x : Fin N}
    (ho : oriented G) (he : TransferEligible G X Y Z x) :
    TripartiteClasses (transferVertex G X x) (X.erase x) (insert x Y) Z := by
  have ⟨ht, hxX, _, _⟩ := he
  have hxY : x ∉ Y := disjoint_left.mp ht.2.1 hxX
  have hxZ : x ∉ Z := disjoint_left.mp ht.2.2.1 (mem_union_left Y hxX)
  have hU : univ = X.erase x ∪ insert x Y ∪ Z := by
    rw [ht.1]
    ext w
    simp only [mem_union, mem_erase, mem_insert]
    by_cases hwx : w = x
    · subst hwx; simp [hxX]
    · simp [hwx]
  have hd : Disjoint (X.erase x) (insert x Y) := by
    rw [disjoint_left]
    intro w hwX hwY
    obtain ⟨hwx, hwX'⟩ := mem_erase.mp hwX
    rcases mem_insert.mp hwY with rfl | hwY'
    · exact hwx rfl
    · exact disjoint_left.mp ht.2.1 hwX' hwY'
  have hu : Disjoint (X.erase x ∪ insert x Y) Z := by
    rw [disjoint_left]
    intro w hw hwZ
    rcases mem_union.mp hw with hwX | hwY
    · exact disjoint_left.mp ht.2.2.1 (mem_union_left Y (erase_subset _ _ hwX)) hwZ
    · rcases mem_insert.mp hwY with rfl | hwY'
      · exact hxZ hwZ
      · exact disjoint_left.mp ht.2.2.1 (mem_union_right X hwY') hwZ
  refine ⟨hU, hd, hu, ?_, ?_, ?_⟩
  · intro u huX
    have hux : u ≠ x := (mem_erase.mp huX).1
    have huX' : u ∈ X := (mem_erase.mp huX).2
    ext v
    simp only [coordClass, mem_filter, mem_univ, true_and, transferVertex_adj ho he]
    by_cases hvx : v = x
    · subst hvx
      have huY : u ∉ insert v Y := by
        simp only [mem_insert, not_or]
        exact ⟨hux, disjoint_left.mp ht.2.1 huX'⟩
      simp [hux, huY]
    · simp only [hux, hvx, ite_false, mem_erase]
      have hc := congrArg (fun S => v ∈ S) (ht.2.2.2.1 u huX')
      simpa [coordClass, hvx] using hc
  · intro u huY
    ext v
    simp only [coordClass, mem_filter, mem_univ, true_and, transferVertex_adj ho he]
    by_cases hux : u = x
    · subst hux; by_cases hvx : v = u <;> simp [hvx]
    · have huY' : u ∈ Y := (mem_insert.mp huY).resolve_left hux
      by_cases hvx : v = x
      · subst hvx; simp [hux, huY]
      · simp only [hux, hvx, ite_false, mem_insert, false_or]
        have hc := congrArg (fun S => v ∈ S) (ht.2.2.2.2.1 u huY')
        simpa [coordClass] using hc
  · intro u huZ
    have hux : u ≠ x := fun h => hxZ (h ▸ huZ)
    ext v
    simp only [coordClass, mem_filter, mem_univ, true_and, transferVertex_adj ho he]
    by_cases hvx : v = x
    · subst hvx
      have huY : u ∉ insert v Y := by
        simp only [mem_insert, not_or]
        exact ⟨hux, fun h => disjoint_left.mp ht.2.2.1 (mem_union_right X h) huZ⟩
      simp [hux, huY, hxZ]
    · simp only [hux, hvx, ite_false]
      have hc := congrArg (fun S => v ∈ S) (ht.2.2.2.2.2 u huZ)
      simpa [coordClass] using hc

private theorem transferVertex_no_c4_at_x {G : Fin N → Fin N → Prop} {X Y Z : Finset (Fin N)}
    {x b d : Fin N} (ho : oriented G) (he : TransferEligible G X Y Z x)
    (hxb : x ≠ b) (hxd : x ≠ d)
    (g1 : transferVertex G X x x b) (g4 : transferVertex G X x d x)
    (nbd : ¬transferVertex G X x b d) (ndb : ¬transferVertex G X x d b) : False := by
  have ⟨ht, hxX, hxY, _⟩ := he
  simp only [transferVertex, ite_true] at g1
  simp only [transferVertex, hxd.symm, ite_false, ite_true] at g4
  have hdZ : d ∈ Z := by
    have hdU : d ∈ X ∪ Y ∪ Z := by rw [← ht.1]; exact mem_univ d
    rcases mem_union.mp hdU with hdXY | hdZ
    · rcases mem_union.mp hdXY with hdX | hdY
      · exact False.elim (ht.indepA hdX hxX (.inl g4))
      · exact False.elim (ho.2 x d (hxY d hdY) g4)
    · exact hdZ
  have hadj : adj G b d := ht.adjAC g1.1 hdZ
  rcases hadj with hbd | hdb
  · exact nbd (by simp [transferVertex, hxb.symm, hxd.symm, hbd])
  · exact ndb (by simp [transferVertex, hxb.symm, hxd.symm, hdb])

theorem transferVertex_clean {G : Fin N → Fin N → Prop} {X Y Z : Finset (Fin N)} {x : Fin N}
    (ho : oriented G) (hc : clean G) (he : TransferEligible G X Y Z x) :
    clean (transferVertex G X x) := by
  rintro ⟨a, b, c, d, hab, hac, had, hbc, hbd, hcd, g1, g2, g3, g4, n1, n2, n3, n4⟩
  by_cases ha : a = x
  · subst ha; exact transferVertex_no_c4_at_x ho he hab had g1 g4 n3 n4
  by_cases hb : b = x
  · subst hb; exact transferVertex_no_c4_at_x ho he hbc hab.symm g2 g1 n2 n1
  by_cases hc' : c = x
  · subst hc'; exact transferVertex_no_c4_at_x ho he hcd hbc.symm g3 g2 n4 n3
  by_cases hd : d = x
  · subst hd; exact transferVertex_no_c4_at_x ho he had.symm hcd.symm g4 g3 n1 n2
  simp only [transferVertex, ha, hb, hc', hd, ite_false] at g1 g2 g3 g4 n1 n2 n3 n4
  exact hc ⟨a, b, c, d, hab, hac, had, hbc, hbd, hcd, g1, g2, g3, g4, n1, n2, n3, n4⟩

/-- The single-vertex transfer move preserves the *entire labelled triple set*
`FDF N G` (not merely its cardinality). -/
theorem transferVertex_FDF_eq {G : Fin N → Fin N → Prop} {X Y Z : Finset (Fin N)} {x : Fin N}
    (ho : oriented G) (he : TransferEligible G X Y Z x) :
    FDF N (transferVertex G X x) = FDF N G := by
  have ⟨ht, hxX, hxY, hZx⟩ := he
  have hpart : ∀ w : Fin N, w ∈ X ∨ w ∈ Y ∨ w ∈ Z := by
    intro w
    have hw : w ∈ X ∪ Y ∪ Z := by rw [← ht.1]; exact mem_univ w
    rcases mem_union.mp hw with hXY | hZ
    · rcases mem_union.mp hXY with hX | hY
      · exact Or.inl hX
      · exact Or.inr (Or.inl hY)
    · exact Or.inr (Or.inr hZ)
  let G' := transferVertex G X x
  have ho' := transferVertex_oriented ho he
  -- Helper: test `globalGood` on a triple `{x, u, v}`
  have htriple : ∀ u v : Fin N, x ≠ u → x ≠ v → u ≠ v →
      (globalGood G' {x, u, v} ↔ globalGood G {x, u, v}) := by
    intro u v hxu hxv huv
    have hux : u ≠ x := hxu.symm
    have hvx : v ≠ x := hxv.symm
    have hvu : v ≠ u := huv.symm
    have hG'_uv : G' u v ↔ G u v := by simp [G', transferVertex, hux, hvx]
    have hG'_vu : G' v u ↔ G v u := by simp [G', transferVertex, hux, hvx]
    have hG'_ux : G' u x ↔ G u x := by simp [G', transferVertex, hux]
    have hG'_vx : G' v x ↔ G v x := by simp [G', transferVertex, hvx]
    have hG'_xu : G' x u ↔ u ∈ X := by simp [G', transferVertex, hux]
    have hG'_xv : G' x v ↔ v ∈ X := by simp [G', transferVertex, hvx]
    -- Determine all 6 arc booleans in `G` and `G'` by parts of `u` and `v`
    have hno_xx : ∀ (R : Fin N → Fin N → Prop), oriented R → ∀ w, ¬R w w := fun _ hR => hR.1
    rcases hpart u with huX | huY | huZ <;> rcases hpart v with hvX | hvY | hvZ
    · -- `u, v ∈ X`: excluded in both (isolated in `G`, out-degree 2 at `x` in `G'`)
      have h1 : ¬G x u := fun h => ht.indepA hxX huX (.inl h)
      have h2 : ¬G u x := fun h => ht.indepA huX hxX (.inl h)
      have h3 : ¬G x v := fun h => ht.indepA hxX hvX (.inl h)
      have h4 : ¬G v x := fun h => ht.indepA hvX hxX (.inl h)
      constructor
      · intro hg; exact absurd (hg.2 x (by simp) u (by simp) v (by simp)
          (hG'_xu.mpr huX) (hG'_xv.mpr hvX)) huv
      · intro hg
        obtain ⟨w, hw, hxw | hwx⟩ := hg.1 x (by simp)
        simp only [mem_insert, mem_singleton] at hw
        rcases hw with rfl | rfl | rfl
        · exact False.elim (ho.1 _ hxw)
        · exact False.elim (h1 hxw)
        · exact False.elim (h3 hxw)
        simp only [mem_insert, mem_singleton] at hw
        rcases hw with rfl | rfl | rfl
        · exact False.elim (ho.1 _ hwx)
        · exact False.elim (h2 hwx)
        · exact False.elim (h4 hwx)
    · -- `u ∈ X, v ∈ Y`: included in both (in-star or directed path)
      have h1 : ¬G x u := fun h => ht.indepA hxX huX (.inl h)
      have h2 : ¬G u x := fun h => ht.indepA huX hxX (.inl h)
      have h3 : G x v := hxY v hvY
      have h4 : ¬G v x := ho.2 x v h3
      have h5 : G' x u := hG'_xu.mpr huX
      have h6 : ¬G' u x := fun h => h2 (hG'_ux.mp h)
      have h7 : ¬G' x v := fun h => disjoint_left.mp ht.2.1 (hG'_xv.mp h) hvY
      have h8 : ¬G' v x := fun h => h4 (hG'_vx.mp h)
      have hadj : G u v ∨ G v u := ht.adjAB huX hvY
      constructor <;> intro _
      · refine ⟨fun w hw => ?_, fun a ha b hb c hc hab hac => ?_⟩
        · simp only [mem_insert, mem_singleton] at hw
          rcases hw with rfl | rfl | rfl
          · exact ⟨v, by simp, Or.inl h3⟩
          · rcases hadj with h | h
            · exact ⟨v, by simp, Or.inl h⟩
            · exact ⟨v, by simp, Or.inr h⟩
          · exact ⟨x, by simp, Or.inr h3⟩
        · simp only [mem_insert, mem_singleton] at ha hb hc
          rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;>
            rcases hc with rfl | rfl | rfl <;>
            first | rfl | exact False.elim (ho.1 _ hab) | exact False.elim (ho.1 _ hac) |
              exact False.elim (h1 hab) | exact False.elim (h1 hac) |
              exact False.elim (h2 hab) | exact False.elim (h2 hac) |
              exact False.elim (h4 hab) | exact False.elim (h4 hac)
      · refine ⟨fun w hw => ?_, fun a ha b hb c hc hab hac => ?_⟩
        · simp only [mem_insert, mem_singleton] at hw
          rcases hw with rfl | rfl | rfl
          · exact ⟨u, by simp, Or.inl h5⟩
          · exact ⟨x, by simp, Or.inr h5⟩
          · rcases hadj with h | h
            · exact ⟨u, by simp, Or.inr (hG'_uv.mpr h)⟩
            · exact ⟨u, by simp, Or.inl (hG'_vu.mpr h)⟩
        · simp only [mem_insert, mem_singleton] at ha hb hc
          rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;>
            rcases hc with rfl | rfl | rfl <;>
            first | rfl | exact False.elim (ho'.1 _ hab) | exact False.elim (ho'.1 _ hac) |
              exact False.elim (h6 hab) | exact False.elim (h6 hac) |
              exact False.elim (h7 hab) | exact False.elim (h7 hac) |
              exact False.elim (h8 hab) | exact False.elim (h8 hac)
    · -- `u ∈ X, v ∈ Z`: both equivalent to `G u v`
      have h1 : ¬G x u := fun h => ht.indepA hxX huX (.inl h)
      have h2 : ¬G u x := fun h => ht.indepA huX hxX (.inl h)
      have h4 : G v x := hZx v hvZ
      have h3 : ¬G x v := ho.2 v x h4
      have h5 : G' x u := hG'_xu.mpr huX
      have h6 : ¬G' u x := fun h => h2 (hG'_ux.mp h)
      have h7 : ¬G' x v := fun h => disjoint_left.mp ht.2.2.1 (mem_union_left Y (hG'_xv.mp h)) hvZ
      have h8 : G' v x := hG'_vx.mpr h4
      have hadj : G u v ∨ G v u := ht.adjAC huX hvZ
      have hiff1 : globalGood G' {x, u, v} ↔ G u v := by
        constructor
        · intro hg
          rcases hadj with h | h
          · exact h
          · exact False.elim (hxu (hg.2 v (by simp) x (by simp) u (by simp) h8 (hG'_vu.mpr h)))
        · intro huv_g
          have hvu_ng : ¬G' v u := fun h => ho.2 u v huv_g (hG'_vu.mp h)
          refine ⟨fun w hw => ?_, fun a ha b hb c hc hab hac => ?_⟩
          · simp only [mem_insert, mem_singleton] at hw
            rcases hw with rfl | rfl | rfl
            · exact ⟨u, by simp, Or.inl h5⟩
            · exact ⟨x, by simp, Or.inr h5⟩
            · exact ⟨x, by simp, Or.inl h8⟩
          · simp only [mem_insert, mem_singleton] at ha hb hc
            rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;>
              rcases hc with rfl | rfl | rfl <;>
              first | rfl | exact False.elim (ho'.1 _ hab) | exact False.elim (ho'.1 _ hac) |
                exact False.elim (h6 hab) | exact False.elim (h6 hac) |
                exact False.elim (h7 hab) | exact False.elim (h7 hac) |
                exact False.elim (hvu_ng hab) | exact False.elim (hvu_ng hac)
      have hiff2 : globalGood G {x, u, v} ↔ G u v := by
        constructor
        · intro hg
          rcases hadj with h | h
          · exact h
          · exact False.elim (hxu (hg.2 v (by simp) x (by simp) u (by simp) h4 h))
        · intro huv_g
          have hvu_ng : ¬G v u := ho.2 u v huv_g
          refine ⟨fun w hw => ?_, fun a ha b hb c hc hab hac => ?_⟩
          · simp only [mem_insert, mem_singleton] at hw
            rcases hw with rfl | rfl | rfl
            · exact ⟨v, by simp, Or.inr h4⟩
            · exact ⟨v, by simp, Or.inl huv_g⟩
            · exact ⟨x, by simp, Or.inl h4⟩
          · simp only [mem_insert, mem_singleton] at ha hb hc
            rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;>
              rcases hc with rfl | rfl | rfl <;>
              first | rfl | exact False.elim (ho.1 _ hab) | exact False.elim (ho.1 _ hac) |
                exact False.elim (h1 hab) | exact False.elim (h1 hac) |
                exact False.elim (h2 hab) | exact False.elim (h2 hac) |
                exact False.elim (hvu_ng hab) | exact False.elim (hvu_ng hac)
      exact hiff1.trans hiff2.symm
    · -- `u ∈ Y, v ∈ X`: symmetric to `u ∈ X, v ∈ Y`
      have h1 : G x u := hxY u huY
      have h2 : ¬G u x := ho.2 x u h1
      have h3 : ¬G x v := fun h => ht.indepA hxX hvX (.inl h)
      have h4 : ¬G v x := fun h => ht.indepA hvX hxX (.inl h)
      have h5 : ¬G' x u := fun h => disjoint_left.mp ht.2.1 (hG'_xu.mp h) huY
      have h6 : ¬G' u x := fun h => h2 (hG'_ux.mp h)
      have h7 : G' x v := hG'_xv.mpr hvX
      have h8 : ¬G' v x := fun h => h4 (hG'_vx.mp h)
      have hadj : G v u ∨ G u v := ht.adjAB hvX huY
      constructor <;> intro _
      · refine ⟨fun w hw => ?_, fun a ha b hb c hc hab hac => ?_⟩
        · simp only [mem_insert, mem_singleton] at hw
          rcases hw with rfl | rfl | rfl
          · exact ⟨u, by simp, Or.inl h1⟩
          · exact ⟨x, by simp, Or.inr h1⟩
          · rcases hadj with h | h
            · exact ⟨u, by simp, Or.inl h⟩
            · exact ⟨u, by simp, Or.inr h⟩
        · simp only [mem_insert, mem_singleton] at ha hb hc
          rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;>
            rcases hc with rfl | rfl | rfl <;>
            first | rfl | exact False.elim (ho.1 _ hab) | exact False.elim (ho.1 _ hac) |
              exact False.elim (h2 hab) | exact False.elim (h2 hac) |
              exact False.elim (h3 hab) | exact False.elim (h3 hac) |
              exact False.elim (h4 hab) | exact False.elim (h4 hac)
      · refine ⟨fun w hw => ?_, fun a ha b hb c hc hab hac => ?_⟩
        · simp only [mem_insert, mem_singleton] at hw
          rcases hw with rfl | rfl | rfl
          · exact ⟨v, by simp, Or.inl h7⟩
          · rcases hadj with h | h
            · exact ⟨v, by simp, Or.inr (hG'_vu.mpr h)⟩
            · exact ⟨v, by simp, Or.inl (hG'_uv.mpr h)⟩
          · exact ⟨x, by simp, Or.inr h7⟩
        · simp only [mem_insert, mem_singleton] at ha hb hc
          rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;>
            rcases hc with rfl | rfl | rfl <;>
            first | rfl | exact False.elim (ho'.1 _ hab) | exact False.elim (ho'.1 _ hac) |
              exact False.elim (h5 hab) | exact False.elim (h5 hac) |
              exact False.elim (h6 hab) | exact False.elim (h6 hac) |
              exact False.elim (h8 hab) | exact False.elim (h8 hac)
    · -- `u, v ∈ Y`: excluded in both (out-degree 2 at `x` in `G`, isolated in `G'`)
      have h1 : G x u := hxY u huY
      have h2 : G x v := hxY v hvY
      have h5 : ¬G' x u := fun h => disjoint_left.mp ht.2.1 (hG'_xu.mp h) huY
      have h6 : ¬G' u x := fun h => ho.2 x u h1 (hG'_ux.mp h)
      have h7 : ¬G' x v := fun h => disjoint_left.mp ht.2.1 (hG'_xv.mp h) hvY
      have h8 : ¬G' v x := fun h => ho.2 x v h2 (hG'_vx.mp h)
      constructor
      · intro hg
        obtain ⟨w, hw, hxw | hwx⟩ := hg.1 x (by simp)
        simp only [mem_insert, mem_singleton] at hw
        rcases hw with rfl | rfl | rfl
        · exact False.elim (ho'.1 _ hxw)
        · exact False.elim (h5 hxw)
        · exact False.elim (h7 hxw)
        simp only [mem_insert, mem_singleton] at hw
        rcases hw with rfl | rfl | rfl
        · exact False.elim (ho'.1 _ hwx)
        · exact False.elim (h6 hwx)
        · exact False.elim (h8 hwx)
      · intro hg; exact absurd (hg.2 x (by simp) u (by simp) v (by simp) h1 h2) huv
    · -- `u ∈ Y, v ∈ Z`: both equivalent to `G u v`
      have h1 : G x u := hxY u huY
      have h2 : ¬G u x := ho.2 x u h1
      have h4 : G v x := hZx v hvZ
      have h3 : ¬G x v := ho.2 v x h4
      have h5 : ¬G' x u := fun h => disjoint_left.mp ht.2.1 (hG'_xu.mp h) huY
      have h6 : ¬G' u x := fun h => h2 (hG'_ux.mp h)
      have h7 : ¬G' x v := fun h => disjoint_left.mp ht.2.2.1 (mem_union_left Y (hG'_xv.mp h)) hvZ
      have h8 : G' v x := hG'_vx.mpr h4
      have hadj : G u v ∨ G v u := ht.adjBC huY hvZ
      have hiff1 : globalGood G' {x, u, v} ↔ G u v := by
        constructor
        · intro hg
          rcases hadj with h | h
          · exact h
          · exact False.elim (hxu (hg.2 v (by simp) x (by simp) u (by simp) h8 (hG'_vu.mpr h)))
        · intro huv_g
          have hvu_ng : ¬G' v u := fun h => ho.2 u v huv_g (hG'_vu.mp h)
          refine ⟨fun w hw => ?_, fun a ha b hb c hc hab hac => ?_⟩
          · simp only [mem_insert, mem_singleton] at hw
            rcases hw with rfl | rfl | rfl
            · exact ⟨v, by simp, Or.inr h8⟩
            · exact ⟨v, by simp, Or.inl (hG'_uv.mpr huv_g)⟩
            · exact ⟨x, by simp, Or.inl h8⟩
          · simp only [mem_insert, mem_singleton] at ha hb hc
            rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;>
              rcases hc with rfl | rfl | rfl <;>
              first | rfl | exact False.elim (ho'.1 _ hab) | exact False.elim (ho'.1 _ hac) |
                exact False.elim (h5 hab) | exact False.elim (h5 hac) |
                exact False.elim (h6 hab) | exact False.elim (h6 hac) |
                exact False.elim (hvu_ng hab) | exact False.elim (hvu_ng hac)
      have hiff2 : globalGood G {x, u, v} ↔ G u v := by
        constructor
        · intro hg
          rcases hadj with h | h
          · exact h
          · exact False.elim (hxu (hg.2 v (by simp) x (by simp) u (by simp) h4 h))
        · intro huv_g
          have hvu_ng : ¬G v u := ho.2 u v huv_g
          refine ⟨fun w hw => ?_, fun a ha b hb c hc hab hac => ?_⟩
          · simp only [mem_insert, mem_singleton] at hw
            rcases hw with rfl | rfl | rfl
            · exact ⟨u, by simp, Or.inl h1⟩
            · exact ⟨x, by simp, Or.inr h1⟩
            · exact ⟨x, by simp, Or.inl h4⟩
          · simp only [mem_insert, mem_singleton] at ha hb hc
            rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;>
              rcases hc with rfl | rfl | rfl <;>
              first | rfl | exact False.elim (ho.1 _ hab) | exact False.elim (ho.1 _ hac) |
                exact False.elim (h2 hab) | exact False.elim (h2 hac) |
                exact False.elim (h3 hab) | exact False.elim (h3 hac) |
                exact False.elim (hvu_ng hab) | exact False.elim (hvu_ng hac)
      exact hiff1.trans hiff2.symm
    · -- `u ∈ Z, v ∈ X`: both equivalent to `G v u`
      have h2 : G u x := hZx u huZ
      have h1 : ¬G x u := ho.2 u x h2
      have h3 : ¬G x v := fun h => ht.indepA hxX hvX (.inl h)
      have h4 : ¬G v x := fun h => ht.indepA hvX hxX (.inl h)
      have h5 : ¬G' x u := fun h => disjoint_left.mp ht.2.2.1 (mem_union_left Y (hG'_xu.mp h)) huZ
      have h6 : G' u x := hG'_ux.mpr h2
      have h7 : G' x v := hG'_xv.mpr hvX
      have h8 : ¬G' v x := fun h => h4 (hG'_vx.mp h)
      have hadj : G v u ∨ G u v := ht.adjAC hvX huZ
      have hiff1 : globalGood G' {x, u, v} ↔ G v u := by
        constructor
        · intro hg
          rcases hadj with h | h
          · exact h
          · exact False.elim (hxv (hg.2 u (by simp) x (by simp) v (by simp) h6 (hG'_uv.mpr h)))
        · intro hvu_g
          have huv_ng : ¬G' u v := fun h => ho.2 v u hvu_g (hG'_uv.mp h)
          refine ⟨fun w hw => ?_, fun a ha b hb c hc hab hac => ?_⟩
          · simp only [mem_insert, mem_singleton] at hw
            rcases hw with rfl | rfl | rfl
            · exact ⟨v, by simp, Or.inl h7⟩
            · exact ⟨x, by simp, Or.inl h6⟩
            · exact ⟨x, by simp, Or.inr h7⟩
          · simp only [mem_insert, mem_singleton] at ha hb hc
            rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;>
              rcases hc with rfl | rfl | rfl <;>
              first | rfl | exact False.elim (ho'.1 _ hab) | exact False.elim (ho'.1 _ hac) |
                exact False.elim (h5 hab) | exact False.elim (h5 hac) |
                exact False.elim (h8 hab) | exact False.elim (h8 hac) |
                exact False.elim (huv_ng hab) | exact False.elim (huv_ng hac)
      have hiff2 : globalGood G {x, u, v} ↔ G v u := by
        constructor
        · intro hg
          rcases hadj with h | h
          · exact h
          · exact False.elim (hxv (hg.2 u (by simp) x (by simp) v (by simp) h2 h))
        · intro hvu_g
          have huv_ng : ¬G u v := ho.2 v u hvu_g
          refine ⟨fun w hw => ?_, fun a ha b hb c hc hab hac => ?_⟩
          · simp only [mem_insert, mem_singleton] at hw
            rcases hw with rfl | rfl | rfl
            · exact ⟨u, by simp, Or.inr h2⟩
            · exact ⟨x, by simp, Or.inl h2⟩
            · exact ⟨u, by simp, Or.inl hvu_g⟩
          · simp only [mem_insert, mem_singleton] at ha hb hc
            rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;>
              rcases hc with rfl | rfl | rfl <;>
              first | rfl | exact False.elim (ho.1 _ hab) | exact False.elim (ho.1 _ hac) |
                exact False.elim (h1 hab) | exact False.elim (h1 hac) |
                exact False.elim (h4 hab) | exact False.elim (h4 hac) |
                exact False.elim (huv_ng hab) | exact False.elim (huv_ng hac)
      exact hiff1.trans hiff2.symm
    · -- `u ∈ Z, v ∈ Y`: both equivalent to `G v u`
      have h2 : G u x := hZx u huZ
      have h1 : ¬G x u := ho.2 u x h2
      have h3 : G x v := hxY v hvY
      have h4 : ¬G v x := ho.2 x v h3
      have h5 : ¬G' x u := fun h => disjoint_left.mp ht.2.2.1 (mem_union_left Y (hG'_xu.mp h)) huZ
      have h6 : G' u x := hG'_ux.mpr h2
      have h7 : ¬G' x v := fun h => disjoint_left.mp ht.2.1 (hG'_xv.mp h) hvY
      have h8 : ¬G' v x := fun h => h4 (hG'_vx.mp h)
      have hadj : G v u ∨ G u v := ht.adjBC hvY huZ
      have hiff1 : globalGood G' {x, u, v} ↔ G v u := by
        constructor
        · intro hg
          rcases hadj with h | h
          · exact h
          · exact False.elim (hxv (hg.2 u (by simp) x (by simp) v (by simp) h6 (hG'_uv.mpr h)))
        · intro hvu_g
          have huv_ng : ¬G' u v := fun h => ho.2 v u hvu_g (hG'_uv.mp h)
          refine ⟨fun w hw => ?_, fun a ha b hb c hc hab hac => ?_⟩
          · simp only [mem_insert, mem_singleton] at hw
            rcases hw with rfl | rfl | rfl
            · exact ⟨u, by simp, Or.inr h6⟩
            · exact ⟨x, by simp, Or.inl h6⟩
            · exact ⟨u, by simp, Or.inl (hG'_vu.mpr hvu_g)⟩
          · simp only [mem_insert, mem_singleton] at ha hb hc
            rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;>
              rcases hc with rfl | rfl | rfl <;>
              first | rfl | exact False.elim (ho'.1 _ hab) | exact False.elim (ho'.1 _ hac) |
                exact False.elim (h5 hab) | exact False.elim (h5 hac) |
                exact False.elim (h8 hab) | exact False.elim (h8 hac) |
                exact False.elim (huv_ng hab) | exact False.elim (huv_ng hac)
      have hiff2 : globalGood G {x, u, v} ↔ G v u := by
        constructor
        · intro hg
          rcases hadj with h | h
          · exact h
          · exact False.elim (hxv (hg.2 u (by simp) x (by simp) v (by simp) h2 h))
        · intro hvu_g
          have huv_ng : ¬G u v := ho.2 v u hvu_g
          refine ⟨fun w hw => ?_, fun a ha b hb c hc hab hac => ?_⟩
          · simp only [mem_insert, mem_singleton] at hw
            rcases hw with rfl | rfl | rfl
            · exact ⟨v, by simp, Or.inl h3⟩
            · exact ⟨x, by simp, Or.inl h2⟩
            · exact ⟨x, by simp, Or.inr h3⟩
          · simp only [mem_insert, mem_singleton] at ha hb hc
            rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;>
              rcases hc with rfl | rfl | rfl <;>
              first | rfl | exact False.elim (ho.1 _ hab) | exact False.elim (ho.1 _ hac) |
                exact False.elim (h1 hab) | exact False.elim (h1 hac) |
                exact False.elim (h4 hab) | exact False.elim (h4 hac) |
                exact False.elim (huv_ng hab) | exact False.elim (huv_ng hac)
      exact hiff1.trans hiff2.symm
    · -- `u, v ∈ Z`: in-star at `x` in both `G` and `G'`
      have h2 : G u x := hZx u huZ
      have h1 : ¬G x u := ho.2 u x h2
      have h4 : G v x := hZx v hvZ
      have h3 : ¬G x v := ho.2 v x h4
      have huv_n : ¬G u v := fun h => ht.indepC huZ hvZ (.inl h)
      have hvu_n : ¬G v u := fun h => ht.indepC hvZ huZ (.inl h)
      have h5 : ¬G' x u := fun h => disjoint_left.mp ht.2.2.1 (mem_union_left Y (hG'_xu.mp h)) huZ
      have h6 : G' u x := hG'_ux.mpr h2
      have h7 : ¬G' x v := fun h => disjoint_left.mp ht.2.2.1 (mem_union_left Y (hG'_xv.mp h)) hvZ
      have h8 : G' v x := hG'_vx.mpr h4
      have huv_n' : ¬G' u v := fun h => huv_n (hG'_uv.mp h)
      have hvu_n' : ¬G' v u := fun h => hvu_n (hG'_vu.mp h)
      constructor <;> intro _
      · refine ⟨fun w hw => ?_, fun a ha b hb c hc hab hac => ?_⟩
        · simp only [mem_insert, mem_singleton] at hw
          rcases hw with rfl | rfl | rfl
          · exact ⟨u, by simp, Or.inr h2⟩
          · exact ⟨x, by simp, Or.inl h2⟩
          · exact ⟨x, by simp, Or.inl h4⟩
        · simp only [mem_insert, mem_singleton] at ha hb hc
          rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;>
            rcases hc with rfl | rfl | rfl <;>
            first | rfl | exact False.elim (ho.1 _ hab) | exact False.elim (ho.1 _ hac) |
              exact False.elim (h1 hab) | exact False.elim (h1 hac) |
              exact False.elim (huv_n hab) | exact False.elim (huv_n hac) |
              exact False.elim (hvu_n hab) | exact False.elim (hvu_n hac)
      · refine ⟨fun w hw => ?_, fun a ha b hb c hc hab hac => ?_⟩
        · simp only [mem_insert, mem_singleton] at hw
          rcases hw with rfl | rfl | rfl
          · exact ⟨u, by simp, Or.inr h6⟩
          · exact ⟨x, by simp, Or.inl h6⟩
          · exact ⟨x, by simp, Or.inl h8⟩
        · simp only [mem_insert, mem_singleton] at ha hb hc
          rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;>
            rcases hc with rfl | rfl | rfl <;>
            first | rfl | exact False.elim (ho'.1 _ hab) | exact False.elim (ho'.1 _ hac) |
              exact False.elim (h5 hab) | exact False.elim (h5 hac) |
              exact False.elim (huv_n' hab) | exact False.elim (huv_n' hac) |
              exact False.elim (hvu_n' hab) | exact False.elim (hvu_n' hac)
  -- Compare membership in `FDF` for every 3-element subset `e`
  ext e
  simp only [FDF, globalFDF, mem_filter, mem_powersetCard, subset_univ, true_and]
  refine and_congr_right fun hcard => ?_
  by_cases hxe : x ∈ e
  · obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := card_eq_three.mp hcard
    simp only [mem_insert, mem_singleton] at hxe
    rcases hxe with rfl | rfl | rfl
    · exact htriple b c hab hac hbc
    · rw [show ({a, x, c} : Finset (Fin N)) = {x, a, c} by ext w; simp; tauto]
      exact htriple a c hab.symm hbc hac
    · rw [show ({a, b, x} : Finset (Fin N)) = {x, a, b} by ext w; simp; tauto]
      exact htriple a b hac.symm hbc.symm hab
  · have heq : ∀ u ∈ e, ∀ v ∈ e, G' u v ↔ G u v := fun u hu v hv => by
      have hux : u ≠ x := fun h => hxe (h ▸ hu)
      have hvx : v ≠ x := fun h => hxe (h ▸ hv)
      simp [G', transferVertex, hux, hvx]
    unfold globalGood
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨fun u hu => let ⟨v, hv, h⟩ := h1 u hu; ⟨v, hv, h.elim (fun g => .inl ((heq u hu v hv).mp g))
              (fun g => .inr ((heq v hv u hu).mp g))⟩,
             fun u hu v hv w hw g1 g2 => h2 u hu v hv w hw ((heq u hu v hv).mpr g1) ((heq u hu w hw).mpr g2)⟩
    · rintro ⟨h1, h2⟩
      exact ⟨fun u hu => let ⟨v, hv, h⟩ := h1 u hu; ⟨v, hv, h.elim (fun g => .inl ((heq u hu v hv).mpr g))
              (fun g => .inr ((heq v hv u hu).mpr g))⟩,
             fun u hu v hv w hw g1 g2 => h2 u hu v hv w hw ((heq u hu v hv).mp g1) ((heq u hu w hw).mp g2)⟩

/-! ### Converting balanced `TripartiteClasses` to `Balanced` and `Tripartite` -/

private theorem TripartiteClasses.swapAB {G : Fin N → Fin N → Prop} {A B C : Finset (Fin N)}
    (ht : TripartiteClasses G A B C) : TripartiteClasses G B A C := by
  obtain ⟨hU, hd, hu, hA, hB, hC⟩ := ht
  refine ⟨?_, hd.symm, ?_, hB, hA, hC⟩
  · rw [hU, union_comm A B]
  · rwa [union_comm B A]

private theorem TripartiteClasses.rot {G : Fin N → Fin N → Prop} {A B C : Finset (Fin N)}
    (ht : TripartiteClasses G A B C) : TripartiteClasses G B C A :=
  ht.swapAB.swapBC

private theorem balanced_of_classes {G : Fin N → Fin N → Prop} {A B C : Finset (Fin N)}
    (ht : TripartiteClasses G A B C)
    (h1 : C.card ≤ B.card) (h2 : B.card ≤ A.card) (h3 : A.card ≤ C.card + 1) :
    ∃ p : Fin N → Fin 3, Balanced p ∧ Tripartite G p := by
  have hsum : A.card + B.card + C.card = N := by
    have := congrArg Finset.card ht.1
    rw [card_univ, Fintype.card_fin, card_union_of_disjoint ht.2.2.1,
      card_union_of_disjoint ht.2.1] at this
    exact this.symm
  let p : Fin N → Fin 3 := fun v => if v ∈ A then 0 else if v ∈ B then 1 else 2
  have hp0 : (univ.filter fun v => p v = 0) = A := by
    ext v; simp only [mem_filter, mem_univ, true_and, p]
    split_ifs with hA hB <;> simp [hA]
  have hp1 : (univ.filter fun v => p v = 1) = B := by
    ext v; simp only [mem_filter, mem_univ, true_and, p]
    split_ifs with hA hB
    · simp only [Fin.zero_ne_one, false_iff]
      exact disjoint_left.mp ht.2.1 hA
    · simp [hB]
    · simp [hB]
  have hp2 : (univ.filter fun v => p v = 2) = C := by
    ext v; simp only [mem_filter, mem_univ, true_and, p]
    have hvU : v ∈ A ∪ B ∪ C := by rw [← ht.1]; exact mem_univ v
    split_ifs with hA hB
    · simp only [show (0 : Fin 3) ≠ 2 by decide, false_iff]
      exact disjoint_left.mp ht.2.2.1 (mem_union_left B hA)
    · simp only [show (1 : Fin 3) ≠ 2 by decide, false_iff]
      exact disjoint_left.mp ht.2.2.1 (mem_union_right A hB)
    · simp only [true_iff]
      rcases mem_union.mp hvU with hAB | hC
      · rcases mem_union.mp hAB with h | h
        · exact False.elim (hA h)
        · exact False.elim (hB h)
      · exact hC
  refine ⟨p, ?_, ?_⟩
  · intro i
    obtain ⟨h0, h1', h2', _⟩ := partSizes_eq N
    rcases show i = 0 ∨ i = 1 ∨ i = 2 by omega with rfl | rfl | rfl
    · rw [hp0, h0]; omega
    · rw [hp1, h1']; omega
    · rw [hp2, h2']; omega
  · intro u v
    have hp_val : ∀ w : Fin N,
        (w ∈ A → p w = 0) ∧ (w ∈ B → p w = 1) ∧ (w ∈ C → p w = 2) := by
      intro w
      refine ⟨fun h => by simp [p, h],
              fun h => by simp [p, h, disjoint_right.mp ht.2.1 h],
              fun h => ?_⟩
      have h1' : w ∉ A := fun hA => disjoint_left.mp ht.2.2.1 (mem_union_left B hA) h
      have h2' : w ∉ B := fun hB => disjoint_left.mp ht.2.2.1 (mem_union_right A hB) h
      simp [p, h1', h2']
    have huU : u ∈ A ∪ B ∪ C := by rw [← ht.1]; exact mem_univ u
    have hvU : v ∈ A ∪ B ∪ C := by rw [← ht.1]; exact mem_univ v
    rcases mem_union.mp huU with huAB | huC <;> rcases mem_union.mp hvU with hvAB | hvC
    · rcases mem_union.mp huAB with huA | huB <;> rcases mem_union.mp hvAB with hvA | hvB
      · rw [(hp_val u).1 huA, (hp_val v).1 hvA]; simp [ht.indepA huA hvA]
      · rw [(hp_val u).1 huA, (hp_val v).2.1 hvB]; simp [ht.adjAB huA hvB]
      · rw [(hp_val u).2.1 huB, (hp_val v).1 hvA]
        have hba : adj G u v := Or.symm (ht.adjAB hvA huB)
        simp [hba]
      · rw [(hp_val u).2.1 huB, (hp_val v).2.1 hvB]; simp [ht.indepB huB hvB]
    · rcases mem_union.mp huAB with huA | huB
      · rw [(hp_val u).1 huA, (hp_val v).2.2 hvC]; simp [ht.adjAC huA hvC]
      · rw [(hp_val u).2.1 huB, (hp_val v).2.2 hvC]; simp [ht.adjBC huB hvC]
    · rcases mem_union.mp hvAB with hvA | hvB
      · rw [(hp_val u).2.2 huC, (hp_val v).1 hvA]
        have hca : adj G u v := Or.symm (ht.adjAC hvA huC)
        simp [hca]
      · rw [(hp_val u).2.2 huC, (hp_val v).2.1 hvB]
        have hcb : adj G u v := Or.symm (ht.adjBC hvB huC)
        simp [hcb]
    · rw [(hp_val u).2.2 huC, (hp_val v).2.2 hvC]; simp [ht.indepC huC hvC]

private theorem balanced_of_classes_any_order {G : Fin N → Fin N → Prop} {X Y Z : Finset (Fin N)}
    (ht : TripartiteClasses G X Y Z)
    (hXY : X.card ≤ Y.card + 1) (hYX : Y.card ≤ X.card + 1)
    (hXZ : X.card ≤ Z.card + 1) (hZX : Z.card ≤ X.card + 1)
    (hYZ : Y.card ≤ Z.card + 1) (hZY : Z.card ≤ Y.card + 1) :
    ∃ p : Fin N → Fin 3, Balanced p ∧ Tripartite G p := by
  by_cases h1 : Y.card ≤ X.card
  · by_cases h2 : Z.card ≤ Y.card
    · exact balanced_of_classes ht h2 h1 hXZ
    · by_cases h3 : Z.card ≤ X.card
      · exact balanced_of_classes ht.swapBC (by omega) h3 hXY
      · exact balanced_of_classes ht.swapBC.swapAB h1 (by omega) hZY
  · by_cases h2 : Z.card ≤ X.card
    · exact balanced_of_classes ht.swapAB h2 (by omega) hYZ
    · by_cases h3 : Z.card ≤ Y.card
      · exact balanced_of_classes ht.swapAB.swapBC (by omega) h3 hYX
      · exact balanced_of_classes ht.swapAB.swapBC.swapAB (by omega) (by omega) hZX

/-! ### Main balancing theorem (at most two transfer moves) -/

/-- Every clean complete multipartite extremizer of order `N ≥ 7` admits a
clean orientation `H` on a balanced complete tripartite shadow on the *same*
labelled vertex set with `FDF N H = FDF N G`, obtained in at most two single-vertex
transfer moves. -/
theorem balanced_representation_of_multipartite_extremizer (hN : 7 ≤ N)
    (G : Fin N → Fin N → Prop) (ho : oriented G) (hc : clean G)
    (hf : coordFlat G univ) (he : 2 * (FDF N G).card = fdfExactBound2 N) :
    ∃ (H : Fin N → Fin N → Prop) (p : Fin N → Fin 3),
      oriented H ∧ clean H ∧ Balanced p ∧ Tripartite H p ∧
      FDF N H = FDF N G := by
  obtain ⟨A, B, C, ht, hC1, hCB, hBA, hpat, hD⟩ :=
    (multipartite_equality_realizable_iff hN G ho hc).mp ⟨hf, he⟩
  by_cases hbal : A.card ≤ C.card + 1
  · obtain ⟨p, hp, htp⟩ := balanced_of_classes ht hCB hBA hbal
    exact ⟨G, p, ho, hc, hp, htp, rfl⟩
  -- Five unbalanced realizable rows
  have hh3 : 3 ≤ high N := by unfold high; omega
  have hunbal :
      ((C.card : ℤ) = high N - 1 ∨ (C.card : ℤ) = high N - 2) ∧
      (((A.card : ℤ) = high N ∧ (B.card : ℤ) = high N) ∨
       ((A.card : ℤ) = high N + 1 ∧ ((B.card : ℤ) = high N - 1 ∨ (B.card : ℤ) = high N))) := by
    rcases hpat with ⟨_, ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩⟩ |
      ⟨_, ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩⟩ |
      ⟨_, ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩⟩ <;> omega
  have hAne : A.Nonempty := card_pos.mp (by omega)
  have hBne : B.Nonempty := card_pos.mp (by omega)
  have hCne : C.Nonempty := card_pos.mp (by omega)
  -- Choose a sink `x` on `(A, B)`
  obtain ⟨x, hxAB, hx_noA, hx_noB⟩ :
      ∃ x : Fin N, (x ∈ A ∨ x ∈ B) ∧ (∀ a ∈ A, ¬G x a) ∧ (∀ b ∈ B, ¬G x b) := by
    rcases clean_bipartite_exists_sink ho hc hAne hBne
      (fun _ hu _ hv => ht.indepA hu hv) (fun _ hu _ hv => ht.indepB hu hv)
      (fun _ hu _ hv => ht.adjAB hu hv) with ⟨x, hx, hno⟩ | ⟨x, hx, hno⟩
    · exact ⟨x, Or.inl hx, fun a ha hg => ht.indepA hx ha (.inl hg), hno⟩
    · exact ⟨x, Or.inr hx, hno, fun b hb hg => ht.indepB hx hb (.inl hg)⟩
  have hx_le : deg G univ x ≤ (C.card : ℤ) := by
    rw [ht.deg_split x, deg_eq_zero_of_none hx_noA, deg_eq_zero_of_none hx_noB]
    have := deg_le_card_part G C x
    omega
  -- `x` beats all of `C`, and every `v ≠ x` has degree in `{h - 1, h}`
  have hx_info : (∀ c ∈ C, G x c) ∧
      (∀ v : Fin N, v ≠ x → deg G univ v = high N ∨ deg G univ v = high N - 1) := by
    rcases hunbal.1 with hC' | hC'
    · rw [ite_eq_right (by omega : ¬(high N - (C.card : ℤ) = 2))] at hD
      have hall : ∀ v : Fin N, deg G univ v = high N ∨ deg G univ v = high N - 1 := by
        intro v
        have hz := (sum_eq_zero_iff_of_nonneg (fun w _ => deficit_term_nonneg (high N) (deg G univ w))).mp hD v (mem_univ _)
        rcases mul_eq_zero.mp hz with h1 | h1 <;> omega
      refine ⟨all_of_deg_eq_card ?_, fun v _ => hall v⟩
      have hx_deg := hall x
      have hsp := ht.deg_split x
      rw [deg_eq_zero_of_none hx_noA, deg_eq_zero_of_none hx_noB] at hsp
      omega
    · rw [ite_eq_left (by omega : high N - (C.card : ℤ) = 2)] at hD
      have htx : 2 ≤ (high N - deg G univ x) * (high N - deg G univ x - 1) := by nlinarith
      have hle_x : (high N - deg G univ x) * (high N - deg G univ x - 1) ≤ deficit G univ (high N) :=
        single_le_sum (fun w _ => deficit_term_nonneg (high N) (deg G univ w)) (mem_univ x)
      have htx_eq : (high N - deg G univ x) * (high N - deg G univ x - 1) = 2 := by omega
      have hx_deg : deg G univ x = high N - 2 := by nlinarith
      have hother : ∀ v : Fin N, v ≠ x → deg G univ v = high N ∨ deg G univ v = high N - 1 := by
        intro v hvx
        have hpair := sum_le_sum_of_subset_of_nonneg (subset_univ ({x, v} : Finset (Fin N)))
          (fun w _ _ => deficit_term_nonneg (high N) (deg G univ w))
        rw [sum_pair hvx.symm] at hpair
        change (high N - deg G univ x) * (high N - deg G univ x - 1) +
          (high N - deg G univ v) * (high N - deg G univ v - 1) ≤ deficit G univ (high N) at hpair
        have h0 : (high N - deg G univ v) * (high N - deg G univ v - 1) = 0 := by
          have := deficit_term_nonneg (high N) (deg G univ v)
          omega
        rcases mul_eq_zero.mp h0 with h1 | h1 <;> omega
      refine ⟨all_of_deg_eq_card ?_, hother⟩
      have hsp := ht.deg_split x
      rw [deg_eq_zero_of_none hx_noA, deg_eq_zero_of_none hx_noB] at hsp
      omega
  rcases hxAB with hxA | hxB
  · -- Case 1: `x ∈ A` — one move from `A` to `C` balances all 5 rows
    have helig : TransferEligible G A C B x :=
      ⟨ht.swapBC, hxA, hx_info.1, fun b hb => (ht.adjAB hxA hb).resolve_left (hx_noB b hb)⟩
    have ho1 := transferVertex_oriented ho helig
    have hc1 := transferVertex_clean ho hc helig
    have hcl1 := transferVertex_classes ho helig
    have hF1 := transferVertex_FDF_eq ho helig
    have hAc : (A.erase x).card = A.card - 1 := card_erase_of_mem hxA
    have hCc : (insert x C).card = C.card + 1 :=
      card_insert_of_notMem (disjoint_left.mp ht.2.2.1 (mem_union_left B hxA))
    obtain ⟨p, hp, htp⟩ := balanced_of_classes_any_order hcl1
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    exact ⟨transferVertex G A x, p, ho1, hc1, hp, htp, hF1⟩
  · -- `x ∈ B`
    rcases hunbal.2 with ⟨hAe, hBe⟩ | ⟨hAe, hBe⟩
    · -- Case 2: `A.card = B.card = h` — one move from `B` to `C` balances
      have helig : TransferEligible G B C A x :=
        ⟨ht.rot, hxB, hx_info.1, fun a ha => (ht.adjAB ha hxB).resolve_right (hx_noA a ha)⟩
      have ho1 := transferVertex_oriented ho helig
      have hc1 := transferVertex_clean ho hc helig
      have hcl1 := transferVertex_classes ho helig
      have hF1 := transferVertex_FDF_eq ho helig
      have hBc : (B.erase x).card = B.card - 1 := card_erase_of_mem hxB
      have hCc : (insert x C).card = C.card + 1 :=
        card_insert_of_notMem (disjoint_left.mp ht.2.2.1 (mem_union_right A hxB))
      obtain ⟨p, hp, htp⟩ := balanced_of_classes_any_order hcl1
        (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      exact ⟨transferVertex G B x, p, ho1, hc1, hp, htp, hF1⟩
    · -- Case 3: `A.card = h + 1`, `B.card ∈ {h - 1, h}`: find `y ∈ A` beating all `B` and losing to all `C`
      obtain ⟨y, hyA, hyB, hCy⟩ : ∃ y ∈ A, (∀ b ∈ B, G y b) ∧ (∀ c ∈ C, G c y) := by
        rcases hBe with hBh1 | hBh
        · -- `B.card = h - 1`: take a sink `y` on `(A, C)`
          rcases clean_bipartite_exists_sink ho hc hAne hCne
            (fun _ hu _ hv => ht.indepA hu hv) (fun _ hu _ hv => ht.indepC hu hv)
            (fun _ hu _ hv => ht.adjAC hu hv) with ⟨y, hyA, hnoC⟩ | ⟨y, hyC, hnoA⟩
          · have hyx : y ≠ x := fun h => disjoint_left.mp ht.2.1 (h ▸ hyA) hxB
            have hy_deg := hx_info.2 y hyx
            have hyB : ∀ b ∈ B, G y b := all_of_deg_eq_card (by
              have hsp := ht.deg_split y
              rw [deg_eq_zero_of_none (fun a ha hg => ht.indepA hyA ha (.inl hg)),
                deg_eq_zero_of_none hnoC] at hsp
              have := deg_le_card_part G B y
              omega)
            exact ⟨y, hyA, hyB, fun c hc' => (ht.adjAC hyA hc').resolve_left (hnoC c hc')⟩
          · exfalso
            have hyx : y ≠ x := fun h => disjoint_left.mp ht.2.2.1 (mem_union_right A hxB) (h ▸ hyC)
            have hy_deg := hx_info.2 y hyx
            have hsp := ht.deg_split y
            rw [deg_eq_zero_of_none hnoA,
              deg_eq_zero_of_none (fun c hc' hg => ht.indepC hyC hc' (.inl hg))] at hsp
            have hB_le : deg G B y ≤ ((B.erase x).card : ℤ) :=
              deg_erase_le hxB (ho.2 x y (hx_info.1 y hyC))
            have hBe' : (B.erase x).card = B.card - 1 := card_erase_of_mem hxB
            omega
        · -- `B.card = h`: take a source `y` on `(A, B)`
          rcases clean_bipartite_exists_source ho hc hAne hBne
            (fun _ hu _ hv => ht.indepA hu hv) (fun _ hu _ hv => ht.indepB hu hv)
            (fun _ hu _ hv => ht.adjAB hu hv) with ⟨y, hyA, hyB⟩ | ⟨y, hyB, hyA⟩
          · have hyx : y ≠ x := fun h => disjoint_left.mp ht.2.1 (h ▸ hyA) hxB
            have hy_deg := hx_info.2 y hyx
            have hnoC : ∀ c ∈ C, ¬G y c := by
              intro c hc' hyc
              have hsp := ht.deg_split y
              rw [deg_eq_zero_of_none (fun a ha hg => ht.indepA hyA ha (.inl hg)),
                deg_eq_card_of_all hyB] at hsp
              have h1 : 1 ≤ deg G C y := by
                have := single_le_sum (f := fun z => bit (G y z)) (fun _ _ => bit_nonneg _) hc'
                unfold deg; unfold bit at this; simp only [hyc, ite_true] at this; exact this
              omega
            exact ⟨y, hyA, hyB, fun c hc' => (ht.adjAC hyA hc').resolve_left (hnoC c hc')⟩
          · exfalso
            have hyx : y ≠ x := by
              intro h; subst h
              obtain ⟨a, haA⟩ := hAne
              exact hx_noA a haA (hyA a haA)
            have hy_deg := hx_info.2 y hyx
            have hsp := ht.deg_split y
            rw [deg_eq_card_of_all hyA] at hsp
            have h1 := deg_nonneg G B y
            have h2 := deg_nonneg G C y
            omega
      -- Move 1: transfer `y` from `A` to `B`
      have helig1 : TransferEligible G A B C y := ⟨ht, hyA, hyB, hCy⟩
      let G₁ := transferVertex G A y
      have ho1 := transferVertex_oriented ho helig1
      have hc1 := transferVertex_clean ho hc helig1
      have hcl1 := transferVertex_classes ho helig1
      have hF1 := transferVertex_FDF_eq ho helig1
      have hAc1 : (A.erase y).card = A.card - 1 := card_erase_of_mem hyA
      have hBc1 : (insert y B).card = B.card + 1 :=
        card_insert_of_notMem (disjoint_left.mp ht.2.1 hyA)
      by_cases hBC_eq : B.card = C.card
      · -- Row `(1, -1, -1)`: Move 1 already yields balanced sizes `(h, h, h - 1)`
        obtain ⟨p, hp, htp⟩ := balanced_of_classes_any_order hcl1
          (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        exact ⟨G₁, p, ho1, hc1, hp, htp, hF1⟩
      · -- Move 2: transfer `x ∈ insert y B` to `C`
        have hxy : x ≠ y := fun h => disjoint_left.mp ht.2.1 (h ▸ hyA) hxB
        have helig2 : TransferEligible G₁ (insert y B) C (A.erase y) x := by
          refine ⟨hcl1.rot, mem_insert_of_mem hxB, ?_, ?_⟩
          · intro c hc'
            have hcy : c ≠ y := fun h => disjoint_left.mp ht.2.2.1 (mem_union_left B hyA) (h ▸ hc')
            simp only [G₁, transferVertex, hxy, hcy, ite_false]
            exact hx_info.1 c hc'
          · intro a ha
            have hay : a ≠ y := (mem_erase.mp ha).1
            have haA : a ∈ A := (mem_erase.mp ha).2
            simp only [G₁, transferVertex, hay, hxy, ite_false]
            exact (ht.adjAB haA hxB).resolve_right (hx_noA a haA)
        let G₂ := transferVertex G₁ (insert y B) x
        have ho2 := transferVertex_oriented ho1 helig2
        have hc2 := transferVertex_clean ho1 hc1 helig2
        have hcl2 := transferVertex_classes ho1 helig2
        have hF2 := (transferVertex_FDF_eq ho1 helig2).trans hF1
        have hBc2 : ((insert y B).erase x).card = B.card := by
          rw [card_erase_of_mem (mem_insert_of_mem hxB), hBc1]; omega
        have hCc2 : (insert x C).card = C.card + 1 :=
          card_insert_of_notMem (disjoint_left.mp ht.2.2.1 (mem_union_right A hxB))
        obtain ⟨p, hp, htp⟩ := balanced_of_classes_any_order hcl2
          (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        exact ⟨G₂, p, ho2, hc2, hp, htp, hF2⟩

/-! ### Sharpness: two transfer moves are strictly necessary at `N = 7` -/

/-- Sharpness witness on `K_{4,2,1}` (`N = 7`): an explicit clean extremizer
attaining `2 |FDF(G)| = 46 = B_7` for which no vertex of `A` is eligible for a
direct transfer from `A` to `C` (the only single move that could reduce `(4, 2, 1)`
to balanced sizes `(3, 2, 2)`). -/
theorem two_moves_needed_at_7 :
    ∃ (G : Fin 7 → Fin 7 → Prop) (A B C : Finset (Fin 7)),
      oriented G ∧ clean G ∧ TripartiteClasses G A B C ∧
      A.card = 4 ∧ B.card = 2 ∧ C.card = 1 ∧
      2 * (FDF 7 G).card = fdfExactBound2 7 ∧
      (∀ x ∈ A, ¬TransferEligible G A C B x) := by
  have hsum : 4 + 2 + 1 = 7 := rfl
  let r : Fin 4 → ℕ := fun i => if i.val < 3 then 1 else 0
  let s : Fin 2 → ℕ := fun j => if j.val = 0 then 1 else 0
  let u : Fin 1 → ℕ := fun _ => 3
  have hr_anti : Antitone r := by intro i j hij; dsimp [r]; split_ifs <;> omega
  have hs_anti : Antitone s := by intro i j hij; dsimp [s]; split_ifs <;> omega
  have hu_anti : Antitone u := fun _ _ _ => le_rfl
  obtain ⟨ho, hcl, htri, hA4, hB2, hC1, hdef⟩ :=
    ferrersOnFin_props hsum hr_anti hs_anti hu_anti
  let G := ferrersOnFin hsum r s u
  let e := equivSum3 hsum
  let A : Finset (Fin 7) := univ.filter fun x => triTag (e x) = 0
  let B : Finset (Fin 7) := univ.filter fun x => triTag (e x) = 1
  let C : Finset (Fin 7) := univ.filter fun x => triTag (e x) = 2
  change A.card = 4 at hA4
  change B.card = 2 at hB2
  change C.card = 1 at hC1
  have hD2 : deficit G univ (high 7) = 2 := by
    have hh7 : high 7 = 3 := by unfold high; norm_num
    rw [hh7, hdef]
    have hd_all : ∀ z : Fin 4 ⊕ (Fin 2 ⊕ Fin 1),
        deg (ferrersTri r s u) univ z =
        match z with
        | .inl _ => 2
        | .inr (.inl ⟨0, _⟩) => 3
        | .inr (.inl ⟨1, _⟩) => 1
        | .inr (.inr _) => 2 := by
      rintro (i | j | l)
      · rcases show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 by omega with rfl | rfl | rfl | rfl <;>
          (unfold deg; rw [Fintype.sum_sum_type, Fintype.sum_sum_type,
             Fin.sum_univ_four, Fin.sum_univ_two, Fin.sum_univ_one]
           simp [ferrersTri, r, u, bit])
      · rcases show j = 0 ∨ j = 1 by omega with rfl | rfl <;>
          (unfold deg; rw [Fintype.sum_sum_type, Fintype.sum_sum_type,
             Fin.sum_univ_four, Fin.sum_univ_two, Fin.sum_univ_one]
           simp [ferrersTri, r, s, bit])
      · rcases show l = 0 by omega with rfl
        unfold deg; rw [Fintype.sum_sum_type, Fintype.sum_sum_type,
          Fin.sum_univ_four, Fin.sum_univ_two, Fin.sum_univ_one]
        simp [ferrersTri, s, u, bit]
    simp_rw [hd_all]
    simp [Fin.sum_univ_two]
  have hF : 2 * (FDF 7 G).card = fdfExactBound2 7 := by
    have hiff := (multipartite_equality_realizable_iff (by omega : 7 ≤ 7) G ho hcl).mpr
      ⟨A, B, C, htri, by omega, by omega, by omega, ?_, ?_⟩
    · exact hiff.2
    · unfold realizableSizePatterns shift high
      rw [hA4, hB2, hC1]; norm_num
    · rw [hD2, hC1]; unfold high; norm_num
  refine ⟨G, A, B, C, ho, hcl, htri, hA4, hB2, hC1, hF, ?_⟩
  intro x hxA hElig
  have hxe : ∃ i : Fin 4, e x = .inl i := by
    have h0 := (mem_filter.mp hxA).2
    cases hx : e x with
    | inl i => exact ⟨i, rfl⟩
    | inr y => rw [hx] at h0; cases y <;> simp [triTag] at h0
  obtain ⟨i, hi⟩ := hxe
  let b1 : Fin 7 := e.symm (.inr (.inl 1))
  have hb1B : b1 ∈ B := mem_filter.mpr ⟨mem_univ _, by simp [b1, triTag]⟩
  have hxb1 : G x b1 := by
    dsimp [G, ferrersOnFin, b1]; rw [hi, Equiv.apply_symm_apply]
    simp only [ferrersTri, r]; split_ifs <;> omega
  exact ho.2 x b1 hxb1 (hElig.2.2.2 b1 hb1B)

end FonDerFlaassV2
