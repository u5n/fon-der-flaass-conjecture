import Conjectures.TuranHypergraphs.TargetFonDerFlaassConjecture.Basic

/-!
# Finite scalar comparisons at all three shifts

The score is maximal and ties are broken by minimum size. Hence the
degree bounds on the two sides are β-1 and α-1. Rounding each up to at
least one permits use of the same degree--triangle formula throughout.
-/

namespace FonDerFlaassV2.ShiftedFinite

def base (r : ℤ) : ℤ := r*(r-1)*(2*r-1)/3

def phi (x f : ℤ) : ℤ := min (f*(f+1)) (min (2*x*f) (x*f+f*f/x))

/-- Test consecutive integer offsets without allocating a list. -/
def allCount (lo : ℤ) (test : ℤ → Bool) : ℕ → Bool
  | 0 => true
  | n + 1 => test (lo + n) && allCount lo test n

/-- Check the closed interval, including the empty case `hi < lo`. -/
def allFrom (lo hi : ℤ) (test : ℤ → Bool) : Bool :=
  allCount lo test (hi + 1 - lo).toNat

private theorem lookup_count {lo : ℤ} {test : ℤ → Bool} {m i : ℕ}
    (h : allCount lo test m = true) (hi : i < m) : test (lo + i) = true := by
  induction m with
  | zero => omega
  | succ m ih =>
    rw [allCount, Bool.and_eq_true] at h
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with hlt | rfl
    · exact ih h.2 hlt
    · exact h.1

theorem lookup {lo hi x : ℤ} {test : ℤ → Bool}
    (h : allFrom lo hi test = true) (hlo : lo ≤ x) (hhi : x ≤ hi) : test x = true := by
  have hp := lookup_count (i := (x - lo).toNat) h (by omega)
  rwa [show lo + ((x - lo).toNat : ℤ) = x by omega] at hp

/-- Deleting a single open neighborhood of size q leaves at least f errors
by Ferrers. The weighted average of degree squares and edges covered by
neighborhoods then rules out the required value of Z. -/
def independent (r e X cap z d0 : ℤ) : Bool :=
  let L := max 0 d0
  let top := z+phi X e
  decide (cap < L+2 ∨ top < L+2) ||
    (decide (0<e) && allFrom 1 X fun q =>
      let h := r-q
      let b := 2*(h-1)
      let f := max 0 ((base h-top+2+b-1)/b)
      decide (2≤h ∧ 2*e*(2*q^2+3*(e-f)) < 5*q*(L+2-z)))

/-- Minimum of the fixed integer tangent at the two exterior endpoints. -/
def uniformLower (s r δ k cmax : ℤ) : ℤ :=
  let l := max 0 (δ/(3*r-s))
  l*(2*δ-(3*r-s)*(l+1)) + min 0 (cmax*(2*k+l*(2*s-2-3*l-cmax)))

/-- The missing cross edges have been absorbed on the larger side.
Only the two assignments of the internal counts remain. -/
def checkK (s r β e X Y cap z d0 δ k : ℤ) : Bool :=
  let sides := max (phi X k+phi Y (e-k)) (phi Y k+phi X (e-k))
  let U := min cap (z+sides)
  let B := d0 - min (3*r-s-2) (r-s+β-2+2*X)*k
  decide (U < max 0 B+2) || decide (U < uniformLower s r δ k ((U-2)/(2*k))+2)

def checkE (s r α β e : ℤ) : Bool :=
  let G := (r-s)*α*β+s*(s-1)
  let cap := G-(r-s)*e
  let z := G-2*r*e
  let d0 := base r-2*(r-1)*e
  let K := 3*r-s-2
  let X := max 1 (β-1)
  let Y := max 1 (α-1)
  let δ := r*(3*r-s)-(r-s+α)*(r-s+β)-e
  -- Bound the whole positive-k range before testing individual splits.
  let U := min cap (z + phi X e)
  let k0 := max 1 ((d0 - U + 2 + K - 1) / K)
  independent r e X cap z d0 &&
    (decide (U < 2 ∨ U < uniformLower s r δ k0 ((U - 2) / (2 * k0)) + 2) ||
      allFrom k0 (e / 2) (checkK s r β e X Y cap z d0 δ))

def checkR (s r : ℤ) : Bool :=
  allFrom 1 ((r+s)/2) fun α =>
    let β := r+s-α
    let den := 5*r+s-6
    let emin := max 0 ((2*(base r - ((r-s)*α*β+s*(s-1))+2)+den-1)/den)
    allFrom emin (α*β-1) fun e => checkE s r α β e

end FonDerFlaassV2.ShiftedFinite
