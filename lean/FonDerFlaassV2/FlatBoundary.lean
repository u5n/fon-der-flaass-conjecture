import FonDerFlaassV2.ShiftedCore
import FonDerFlaassV2.ShiftedDefs

/-!
# Equality on a complete multipartite shadow

If one class exceeds the threshold and a second class attains it, those
classes are an error-free zero core. Excluding that case makes the
multipartite upper estimate strict.
-/

open Finset Fdf
open scoped BigOperators Classical
noncomputable section
namespace FonDerFlaassV2

variable {V : Type} {G : V → V → Prop} {S : Finset V} {t s : ℤ}

private theorem smaller_class (hf : coordFlat G S) (hn : ¬hasCore G S t)
    (hw : ¬WeakCore G S t) {x y : V} (hx : x ∈ S)
    (ha : t < ((coordClass G S x).card : ℤ)) (hy : y ∈ S \ coordClass G S x) :
    ((coordClass G S y).card : ℤ) < t := by
  have hsub := coord_class_out hf hx hy
  apply lt_of_le_of_ne (coord_class_small hf hn hx ha hy)
  intro he
  have hm : miss G (coordClass G S x) (coordClass G S y) = 0 := by
    refine sum_eq_zero fun u hu => sum_eq_zero fun v hv => ?_
    have hne : v ∉ coordClass G S u := by
      rw [coord_class_eq hf hx hu]
      exact (mem_sdiff.mp (hsub hv)).2
    exact ite_eq_right (fun h => hne (mem_filter.mpr ⟨(mem_filter.mp hv).1, h⟩))
  apply hw
  refine ⟨coordClass G S x,coordClass G S y,filter_subset _ _,filter_subset _ _,
    (sdiff_disjoint.mono_left hsub).symm,ha.le,he.ge,by omega,?_⟩
  rw [score, err, coord_class_arcs hf hx, coord_class_arcs hf (mem_sdiff.mp hy).1, hm, he]
  ring

theorem shiftedH3_flat_weak (ho : oriented G) (ht : 0 < t) (hs : 0 < s)
    (hN : (S.card : ℤ) = 3*t + 2*s) (hf : coordFlat G S) (hn : ¬hasCore G S t)
    (hpos : 0 ≤ shiftedH3 G S t s) : WeakCore G S t := by
  by_contra hwk
  let q (x : V) : ℤ := (coordClass G S x).card
  let g (x : V) := shiftedPart t s (q x)
  have total : 6*(t+s)*t^2 ≤ ∑ x ∈ S, g x := by
    rw [shiftedH3_flat_eq ho S t s hN hf] at hpos
    exact sub_nonneg.mp hpos
  have cap (W : Finset V) (b : ℤ) (hb : b ≤ t) (h : ∀ x ∈ W, q x ≤ b) :
      (∑ x ∈ W, g x) ≤ (W.card : ℤ) * shiftedPart t s b := by
    rw [← nsmul_eq_mul, ← sum_const]
    refine sum_le_sum fun x hx => ?_
    have he := h x hx
    unfold g shiftedPart
    linarith only [mul_nonneg (sub_nonneg.mpr he) (show 0 ≤ 3*t+3*s-q x-b by omega)]
  have part (x : V) (hx : x ∈ S) :
      (∑ y ∈ coordClass G S x, g y) = q x * shiftedPart t s (q x) := by
    rw [show q x = ((coordClass G S x).card : ℤ) from rfl, ← nsmul_eq_mul, ← sum_const]
    exact sum_congr rfl fun y hy => by simp only [g, q, coord_class_eq hf hx hy]
  by_cases h : ∀ x ∈ S, q x ≤ t
  · have upper := cap S t le_rfl h
    rw [hN] at upper
    unfold shiftedPart at upper
    linarith only [upper, total, mul_pos (mul_pos (add_pos ht hs) hs) (show 0 < t+2*s by omega)]
  simp only [not_forall,not_le] at h
  obtain ⟨x,hx,hxlarge⟩ := h
  let X := coordClass G S x
  let W := S \ X
  let a := q x
  have ha : t < a := hxlarge
  have hu : X ∪ W = S := union_sdiff_of_subset (filter_subset _ _)
  have hd : Disjoint X W := sdiff_disjoint.symm
  have hw : (W.card : ℤ) = 3*t+2*s-a := by
    have hc := card_union_of_disjoint hd
    rw [hu] at hc
    change (W.card : ℤ) = 3*t+2*s-X.card
    omega
  have hW (y : V) (hy : y ∈ W) : q y < t := smaller_class hf hn hwk hx ha hy
  have hsplit : (∑ z ∈ S, g z) = a * shiftedPart t s a + ∑ z ∈ W, g z := by
    have e := sum_union (f:=g) hd
    rw [hu, show (∑ z ∈ X, g z) = a * shiftedPart t s a from part x hx] at e
    exact e
  rw [hsplit] at total
  by_cases hsmall : a ≤ t+2*s
  · have upper := cap W (t-1) (by omega) (fun y hy => by have := hW y hy; omega)
    have pos : 0 < (W.card : ℤ) := by omega
    have inc : shiftedPart t s (t-1) < shiftedPart t s t := by
      unfold shiftedPart
      linarith only [ht,hs]
    have strict := upper.trans_lt (mul_lt_mul_of_pos_left inc pos)
    rw [hw] at strict
    have hrem := mul_nonneg (mul_nonneg (show 0 ≤ a+s by omega)
      (show 0 ≤ 2*s+t-a by omega)) (show 0 ≤ 2*s+2*t-a by omega)
    unfold shiftedPart at strict total
    linarith only [hrem,strict,total]
  by_cases hlow : ∀ y ∈ W, q y ≤ 2*t+2*s-a
  · have upper := cap W _ (by omega : 2*t+2*s-a ≤ t) hlow
    rw [hw] at upper
    have hrem := mul_pos (mul_pos ht (show 0 < a+s by omega)) (show 0 < a-t-2*s by omega)
    unfold shiftedPart at upper total
    linarith only [hrem,upper,total]
  simp only [not_forall,not_le] at hlow
  obtain ⟨y,hy,hbig⟩ := hlow
  let Y := coordClass G S y
  let T := W \ Y
  let b := q y
  let c := (T.card : ℤ)
  have hyS := (mem_sdiff.mp hy).1
  have hb : b < t := hW y hy
  have hb' : 2*t+2*s-a < b := hbig
  have hd' : Disjoint Y T := sdiff_disjoint.symm
  have hu' : Y ∪ T = W := union_sdiff_of_subset (coord_class_out hf hx hy)
  have hc : c = 3*t+2*s-a-b := by
    have hcard := card_union_of_disjoint hd'
    rw [hu'] at hcard
    change (T.card : ℤ) = 3*t+2*s-a-Y.card
    omega
  have hT (z : V) (hz : z ∈ T) : q z ≤ c := by
    obtain ⟨hzW,hzy⟩ := mem_sdiff.mp hz
    have hzS := (mem_sdiff.mp hzW).1
    have h1 := coord_class_out hf hx hzW
    have h2 := coord_class_out hf hyS (mem_sdiff.mpr ⟨hzS,hzy⟩)
    exact Int.ofNat_le.mpr (card_le_card (show coordClass G S z ⊆ T from
      fun _ hv => mem_sdiff.mpr ⟨h1 hv,(mem_sdiff.mp (h2 hv)).2⟩))
  have e := sum_union (f:=g) hd'
  rw [hu', show (∑ z ∈ Y, g z) = b * shiftedPart t s b from part y hyS] at e
  rw [e] at total
  have upper := cap T c (by omega) hT
  change (∑ z ∈ T, g z) ≤ c * shiftedPart t s c at upper
  rw [hc] at upper
  have hrem := mul_pos (mul_pos (sub_pos.mpr ha) (sub_pos.mpr hb)) (show 0 < a+b-2*t-2*s by omega)
  unfold shiftedPart at upper total
  linarith only [hrem,upper,total]

end FonDerFlaassV2
