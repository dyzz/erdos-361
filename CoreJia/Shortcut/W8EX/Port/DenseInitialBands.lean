module
-- W8EX port: verbatim copy of `CoreJia.DenseInitialBands` (port436), module/namespace renamed (tools/port.py).
public import Shortcut.W8EX.Port.OrdinaryBands
public import Mathlib.Algebra.Order.Floor.Semiring

@[expose] public section

namespace CoreJia
end CoreJia

@[expose] public section


/-! The initial-window ordinary payment at every reciprocal index.
Both menu entries are actual ordinary lower bounds on the original group.
There is no finite tail truncation or assumed ordinary supremizer. -/
noncomputable section
namespace Shortcut.W8EX.CoreJia.DenseInitialBands
open _root_.CoreJia
open Erdos361.Final Erdos361.W0Contract Erdos361.W0Foundations
open OrdinaryBands

theorem menu_quadratic {A b d : ℝ} (hA : 0 ≤ A) (hb : 0 ≤ b)
    (hd : 0 ≤ d) (hd5 : d ≤ 1/5)
    (hcross : (5/8 : ℝ)*(A+b)^2 ≤ A) :
    (5/8 : ℝ)*d^2 ≤ max A (d-b) := by
  exact by by_cases hlow : d ≤ A+b
           · apply le_trans _ (le_max_left _ _)
             have hp := mul_nonneg (sub_nonneg.mpr hlow) (show 0 ≤ A+b+d by linarith)
             nlinarith only [hp,hcross]
           · apply le_trans _ (le_max_right _ _)
             have hhigh : A+b ≤ d := le_of_lt (lt_of_not_ge hlow)
             have hc : 0 ≤ 1-(5/8 : ℝ)*(d+(A+b)) := by linarith
             have hp := mul_nonneg (sub_nonneg.mpr hhigh) hc
             nlinarith only [hp,hcross]

theorem reciprocal_menu_quadratic {r d : ℝ} (hr : 5 ≤ r)
    (hd : 0 ≤ d) (hd5 : d ≤ 1/5) :
    (5/8 : ℝ)*d^2 ≤ max (1/((r+1)*(r+2))) (d-1/(r+1)) := by
  have hr1 : 0 < r+1 := by linarith
  have hr2 : 0 < r+2 := by linarith
  apply menu_quadratic (by positivity) (by positivity) hd hd5
  have he : 1/((r+1)*(r+2))+1/(r+1) = (r+3)/((r+1)*(r+2)) := by
    field_simp
    ring
  rw [he]
  apply (mul_le_mul_iff_left₀
    (show 0 < 8*((r+1)*(r+2))^2 by positivity)).mp
  field_simp
  nlinarith only [mul_nonneg (sub_nonneg.mpr hr) (show 0 ≤ r+3 by linarith)]

theorem reciprocal_window {d : ℝ} (hd : 0 < d) (hd5 : d ≤ 1/5) :
    ∃ r : ℕ, 5 ≤ r ∧ 1/((r : ℝ)+1) ≤ d ∧ d ≤ 1/(r : ℝ) := by
  let r : ℕ := Nat.floor (1/d)
  have hinv : (5 : ℝ) ≤ 1/d := (le_div_iff₀ hd).mpr (by linarith)
  have hr : 5 ≤ r := Nat.le_floor hinv
  have hr0 : (0 : ℝ) < r := by exact_mod_cast (show 0 < r by omega)
  have hrf : (r : ℝ) ≤ 1/d := Nat.floor_le (one_div_nonneg.mpr hd.le)
  have hfr : 1/d < (r : ℝ)+1 := Nat.lt_floor_add_one _
  refine ⟨r,hr,?_,?_⟩
  · apply (div_le_iff₀ (show 0 < (r : ℝ)+1 by positivity)).mpr
    have h := (div_lt_iff₀ hd).mp hfr
    nlinarith only [h]
  · apply (le_div_iff₀ hr0).mpr
    have h := (le_div_iff₀ hd).mp hrf
    nlinarith only [h]

variable {Q : Type*} [Fintype Q] [AddCommGroup Q]

theorem ordinary_lower_five_eighths (η : Q) {d : ℝ}
    (hd : 0 < d) (hd5 : d ≤ 1/5) :
    (5/8 : ℝ)*d^2 ≤ ordinarySup η d := by
  obtain ⟨r,hr,hlo,hhi⟩ := reciprocal_window hd hd5
  have hconst := lower_reciprocal_band η (r+1) (by omega)
    (show 1/((r+1 : ℕ) : ℝ) ≤ d by simpa using hlo)
  have hoff := band_lower η r (by omega) (a := 1/((r : ℝ)+1))
    (b := d) le_rfl hlo hhi le_rfl
  have hm := reciprocal_menu_quadratic (show (5 : ℝ) ≤ r by exact_mod_cast hr) hd.le hd5
  apply hm.trans
  apply max_le
  · have he : (((r+1 : ℕ) : ℝ)*(((r+1 : ℕ) : ℝ)+1)) =
        ((r : ℝ)+1)*((r : ℝ)+2) := by push_cast; ring
    rwa [he] at hconst
  · exact hoff

/-- Smooth price used by the all-layer birth envelope. -/
theorem ordinary_lower_initial (η : Q) {d : ℝ}
    (hd : 0 < d) (hd5 : d ≤ 1/5) :
    d^2/(2*(1-d)) ≤ ordinarySup η d := by
  apply le_trans _ (ordinary_lower_five_eighths η hd hd5)
  apply (div_le_iff₀ (show 0 < 2*(1-d) by linarith)).mpr
  nlinarith only [mul_nonneg (sq_nonneg d) (show 0 ≤ 1/5-d by linarith)]

end Shortcut.W8EX.CoreJia.DenseInitialBands

