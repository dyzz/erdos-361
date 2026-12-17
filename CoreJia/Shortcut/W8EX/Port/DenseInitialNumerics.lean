module
-- W8EX port: verbatim copy of `CoreJia.DenseInitialNumerics` (port436), module/namespace renamed (tools/port.py).
public import Shortcut.W8EX.Port.TriangleBounds
public import Mathlib.Algebra.Order.Floor.Semiring

@[expose] public section

namespace CoreJia
end CoreJia

@[expose] public section


/-! Exact all-natural triangle bounds for the initial dense window.
The original finite staircase is retained throughout; there is no cutoff
on the reciprocal index or on the number of layers. -/
noncomputable section
open scoped BigOperators
namespace Shortcut.W8EX.CoreJia.DenseInitialNumerics
open _root_.CoreJia
open SmallHoleBudget TriangleBounds

theorem finite_triangle_zero {d b : ℝ} (hb : 0 ≤ b) (hdb : d ≤ b) (n : ℕ) :
    finiteHoleSum d b n = 0 := by
  apply Finset.sum_eq_zero
  intro i _
  apply max_eq_left
  nlinarith only [hdb,mul_nonneg (Nat.cast_nonneg i) hb]

/-- The exact finite staircase dominates its integral by half of its
initial height. The fractional part contributes a nonnegative correction. -/
theorem staircase_quadratic_lower {m : ℕ} (hmN : 0 < m)
    {d : ℝ} (hd : 0 ≤ d) (hd1 : d < 1) :
    (m : ℝ)*d^2/2+d/2 ≤ d+finiteHoleSum d (1/(m : ℝ)) (m-1) := by
  have hm : (0 : ℝ) < m := by exact_mod_cast hmN
  let k : ℕ := Nat.floor ((m : ℝ)*d)
  have hklo : (k : ℝ) ≤ (m : ℝ)*d := Nat.floor_le (mul_nonneg hm.le hd)
  have hkhi : (m : ℝ)*d < (k : ℝ)+1 := Nat.lt_floor_add_one _
  have hkmR : (k : ℝ) < m := by nlinarith only [hklo,mul_pos hm (sub_pos.mpr hd1)]
  have hkm : k ≤ m-1 := by
    have : k < m := by exact_mod_cast hkmR
    omega
  have hprod : 0 ≤ ((m : ℝ)*d-k)*((k : ℝ)+1-(m : ℝ)*d) :=
    mul_nonneg (sub_nonneg.mpr hklo) (sub_nonneg.mpr hkhi.le)
  have hcalc : (m : ℝ)*d^2/2+d/2 ≤
      d+(k : ℝ)*d-(k : ℝ)*((k : ℝ)+1)*(1/(m : ℝ))/2 := by
    apply (mul_le_mul_iff_left₀ (show 0 < 2*(m : ℝ) by positivity)).mp
    field_simp
    nlinarith only [hprod]
  have hp := partial_le_triangle d (1/(m : ℝ)) hkm
  linarith

/-- The half-density endpoint is paid either by the SAME finite staircase,
or by the smooth ordinary-band price. This holds for every natural m. -/
theorem half_endpoint_envelope {m : ℕ} (hmN : 0 < m)
    {d : ℝ} (hd : 0 ≤ d) (hd1 : d < 1) :
    d/2+finiteHoleSum d ((1-d)/(m : ℝ)) (m-1) ≤
      max (d+finiteHoleSum d (1/(m : ℝ)) (m-1))
        (((m : ℝ)+1)*d^2/(2*(1-d))) := by
  have hm : (0 : ℝ) < m := by exact_mod_cast hmN
  have hT : 0 < 1-d := by linarith
  have hupper := scaled_triangle_bound (d := d) hT hm (m-1)
  have hlower := staircase_quadratic_lower hmN hd hd1
  by_cases hsmall : 4*(m : ℝ)*d^2 ≤ (1-d)^2
  · apply le_trans _ (le_max_left _ _)
    by_cases hfirst : (m : ℝ)*d ≤ 1-d
    · have hdb : d ≤ (1-d)/(m : ℝ) := (le_div_iff₀ hm).mpr (by nlinarith only [hfirst])
      rw [finite_triangle_zero (div_nonneg hT.le hm.le) hdb]
      have hs : 0 ≤ finiteHoleSum d (1/(m : ℝ)) (m-1) :=
        Finset.sum_nonneg (fun _ _ => le_max_left _ _)
      linarith
    · have hmd : 0 < (m : ℝ)*d := by nlinarith only [hfirst,hT]
      have hp₁ := mul_le_mul_of_nonneg_right hsmall hmd.le
      have hp₂ := mul_le_mul_of_nonneg_right (le_of_lt (lt_of_not_ge hfirst)) hT.le
      have hp₃ : (m : ℝ)*d*(1-d)^2 ≤ (m : ℝ)*d*(1-d) := by
        have ht : (1-d)^2 ≤ 1-d := by nlinarith only [hd,hT]
        exact mul_le_mul_of_nonneg_left ht hmd.le
      have hcalc : (m : ℝ)*d^2/(2*(1-d))+(1-d)/(8*(m : ℝ)) ≤
          (m : ℝ)*d^2/2+d/2 := by
        apply (mul_le_mul_iff_left₀
          (show 0 < 8*(m : ℝ)*(1-d) by positivity)).mp
        field_simp
        nlinarith only [hp₁,hp₂,hp₃,mul_nonneg hmd.le hT.le]
      linarith
  · apply le_trans _ (le_max_right _ _)
    have hlarge : (1-d)^2 ≤ 4*(m : ℝ)*d^2 := le_of_lt (lt_of_not_ge hsmall)
    have hcorr : (1-d)/(8*(m : ℝ)) ≤ d^2/(2*(1-d)) := by
      apply (div_le_div_iff₀ (by positivity : 0 < 8*(m : ℝ))
        (by positivity : 0 < 2*(1-d))).mpr
      nlinarith only [hlarge]
    have he : (m : ℝ)*d^2/(2*(1-d))+d^2/(2*(1-d)) =
        ((m : ℝ)+1)*d^2/(2*(1-d)) := by ring
    linarith

end Shortcut.W8EX.CoreJia.DenseInitialNumerics

