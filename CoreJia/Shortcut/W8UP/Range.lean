module
public import Shortcut.W8UP.Lifts

@[expose] public section


/-! # The window actually reached by Theorem 8.221

If the budget `B` is beaten by `d/2 - 1/9` then `d` is above `55/126` and `B` is at least
`3/28`; in that range all the linear comparisons of the three-layer argument hold. -/

set_option autoImplicit false
noncomputable section
open Erdos361.W0Contract

namespace Shortcut.W8UP

/-- The scalar envelope confines `d` once `B < d/2 - 1/9`. -/
theorem d_range {d B : ℝ} (h1 : 1 / 3 ≤ d) (h2 : d ≤ 1 / 2) (hB : envelope d ≤ B)
    (hlt : B < d / 2 - 1 / 9) : 55 / 126 < d ∧ 3 / 28 ≤ B := by
  have e6 := env_six h1 h2
  have e5 := Leanify.ScalarR4.envelope_ge_M5 h1
  rcases le_total d (2 / 5) with h | h
  · rw [min_eq_left h] at e5
    exact absurd hlt (by linarith)
  · rw [min_eq_right h] at e5
    have e7 := Leanify.ScalarR4.envelope_ge_M7 (d := d) (by linarith)
    rcases le_total d (3 / 7) with h' | h'
    · rw [min_eq_left h'] at e7
      exact absurd hlt (by linarith)
    · rw [min_eq_right h'] at e7
      constructor <;> linarith

/-- The four linear comparisons used at the end of the three-layer argument. -/
theorem final_bounds {d B : ℝ} (hd : 55 / 126 < d) (hd2 : d ≤ 4 / 9) (hB1 : 3 / 28 ≤ B)
    (hB2 : d - 1 / 3 ≤ B) :
    2 * d - 1 / 2 + (4 * d - 1) / 3 ≤ 6 * B ∧ 13 * d - 19 / 6 ≤ 24 * B ∧
      5 * d - 5 / 4 ≤ 9 * B ∧ 13 * d / 3 - 17 / 18 ≤ 9 * B := by
  rcases le_total d (37 / 84) with h | h
  · refine ⟨by linarith, by linarith, by linarith, by linarith⟩
  · refine ⟨by linarith, by linarith, by linarith, by linarith⟩

end Shortcut.W8UP
end

#print axioms Shortcut.W8UP.d_range
#print axioms Shortcut.W8UP.final_bounds
