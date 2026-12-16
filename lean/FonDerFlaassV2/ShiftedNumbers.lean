import FonDerFlaassV2.ShiftedCheck
import Mathlib.Tactic.IntervalCases

/-! # Kernel evaluation of the two finite ranges -/

namespace FonDerFlaassV2.ShiftedFinite

set_option maxHeartbeats 64000000
set_option maxRecDepth 100000

private theorem range_one (r : ℤ) (hr : 2 ≤ r) (hR : r ≤ 24) :
    checkR 1 r = true := by
  interval_cases r <;> decide +kernel

private theorem range_two (r : ℤ) (hr : 25 ≤ r) (hR : r ≤ 34) :
    checkR 1 r = true := by
  interval_cases r <;> decide +kernel

private theorem range_three (r : ℤ) (hr : 35 ≤ r) (hR : r ≤ 40) :
    checkR 1 r = true := by
  interval_cases r <;> decide +kernel

private theorem range_four (r : ℤ) (hr : 2 ≤ r) (hR : r ≤ 14) :
    checkR 2 r = true := by
  interval_cases r <;> decide +kernel

private theorem range_five (r : ℤ) (hr : 15 ≤ r) (hR : r ≤ 22) :
    checkR 2 r = true := by
  interval_cases r <;> decide +kernel

private theorem range_six (r : ℤ) (hr : 23 ≤ r) (hR : r ≤ 29) :
    checkR 2 r = true := by
  interval_cases r <;> decide +kernel

private theorem range_seven (r : ℤ) (hr : 30 ≤ r) (hR : r ≤ 35) :
    checkR 2 r = true := by
  interval_cases r <;> decide +kernel

private theorem range_eight (r : ℤ) (hr : 36 ≤ r) (hR : r ≤ 40) :
    checkR 2 r = true := by
  interval_cases r <;> decide +kernel

theorem checked (s r : ℤ) (hs : s = 1 ∨ s = 2) (hr : 2 ≤ r) (hR : r ≤ 40) :
    checkR s r = true := by
  rcases hs with rfl | rfl
  · by_cases h : r ≤ 24
    · exact range_one r hr h
    by_cases h' : r ≤ 34
    · exact range_two r (by omega) h'
    exact range_three r (by omega) hR
  by_cases h : r ≤ 14
  · exact range_four r hr h
  by_cases h' : r ≤ 22
  · exact range_five r (by omega) h'
  by_cases h'' : r ≤ 29
  · exact range_six r (by omega) h''
  by_cases h''' : r ≤ 35
  · exact range_seven r (by omega) h'''
  exact range_eight r (by omega) hR

end FonDerFlaassV2.ShiftedFinite
