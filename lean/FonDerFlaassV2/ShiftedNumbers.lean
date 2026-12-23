import FonDerFlaassV2.ShiftedCheck

/-! # Kernel verification of the 39 shift and threshold pairs -/

namespace FonDerFlaassV2.ShiftedFinite

private theorem ranges : allFrom 0 2 (fun s => allFrom 2 14 (checkR s)) = true := by
  decide +kernel

theorem checked (s r : ℤ) (hs : s = 0 ∨ s = 1 ∨ s = 2) (hr : 2 ≤ r) (hR : r ≤ 14) :
    checkR s r = true := by
  exact lookup (lookup ranges (show 0 ≤ s by omega) (by omega)) hr hR

end FonDerFlaassV2.ShiftedFinite
