module
-- W8EX port: verbatim copy of `CoreJia.DenseThirdBounds` (port436), module/namespace renamed (tools/port.py).
public import Shortcut.W8EX.Port.OrdinaryBands
public import Shortcut.W8EX.Port.TriangleBounds

@[expose] public section

namespace CoreJia
end CoreJia

@[expose] public section


/-! Exact continuous payment on [1/4,1/3]. The real parameter m is
unbounded; all ordinary entries come from actual single completions. -/
noncomputable section
namespace Shortcut.W8EX.CoreJia.DenseThirdBounds
open _root_.CoreJia
open Erdos361.Final Erdos361.W0Contract Erdos361.W0Foundations
open OrdinaryBands TriangleBounds SmallHoleBudget

theorem large_hole_third {m d : ℝ} (hm : 16 ≤ m) :
    d/2+m*(9*d/16-1/8) ≤ (m+1)*max (1/20) (d-1/4) := by
  have hm0 : 0 ≤ m := by linarith
  by_cases hlo : d ≤ 3/10
  · apply le_trans _ (mul_le_mul_of_nonneg_left (le_max_left _ _) (by linarith))
    have hp := mul_nonneg hm0 (sub_nonneg.mpr hlo)
    nlinarith only [hm,hlo,hp]
  · apply le_trans _ (mul_le_mul_of_nonneg_left (le_max_right _ _) (by linarith))
    have hhi : 3/10 ≤ d := le_of_lt (lt_of_not_ge hlo)
    have hp := mul_nonneg hm0 (sub_nonneg.mpr hhi)
    nlinarith only [hm,hhi,hp]

theorem small_hole_third_correction {m d : ℝ} (hm : 16 ≤ m)
    (hd : 1/4 ≤ d) (hd3 : d ≤ 1/3) :
    (7*d-2)/6+(2*(1+d)/3)/(8*m) ≤ 3*d^2/(4*(1+d)) := by
  have hm0 : 0 < m := by linarith
  have hd0 : 0 < 1+d := by linarith
  have hc : (2*(1+d)/3)/(8*m) ≤ (2*(1+d)/3)/128 := by
    apply div_le_div_of_nonneg_left (by positivity) (by norm_num)
    linarith
  have hbase : (7*d-2)/6+(2*(1+d)/3)/128 ≤ 3*d^2/(4*(1+d)) := by
    apply (mul_le_mul_iff_left₀ (show 0 < 192*(1+d) by positivity)).mp
    field_simp
    nlinarith only [mul_nonneg (sub_nonneg.mpr hd3)
      (show 0 ≤ 189+81*d by linarith)]
  linarith

theorem small_hole_third_endpoint {m d : ℝ} (hm : 16 ≤ m)
    (hd : 1/4 ≤ d) (hd3 : d ≤ 1/3) (n : ℕ) :
    d-(1-2*d)/3+finiteHoleSum d ((1-(1-2*d)/3)/m) n ≤
      (m+1)*(3*d^2/(4*(1+d))) := by
  have hm0 : 0 < m := by linarith
  have hB : 0 < 2*(1+d)/3 := by linarith
  have hs := scaled_triangle_bound (d := d) hB hm0 n
  have hc := small_hole_third_correction hm hd hd3
  have he₁ : 1-(1-2*d)/3=2*(1+d)/3 := by ring
  have he₂ : m*d^2/(2*(2*(1+d)/3))=m*(3*d^2/(4*(1+d))) := by
    field_simp
    ring
  rw [he₁]
  rw [he₂] at hs
  nlinarith only [hs,hc]

variable {Q : Type*} [Fintype Q] [AddCommGroup Q]

theorem ordinary_lower_third (η : Q) {d : ℝ}
    (hd : 1/4 ≤ d) (hd3 : d ≤ 1/3) :
    3*d^2/(4*(1+d)) ≤ ordinarySup η d := by
  have hden : 0 < 4*(1+d) := by linarith
  by_cases h₁ : d ≤ 2/7
  · apply le_trans _ (lower_twentieth η hd)
    apply (div_le_iff₀ hden).mpr
    have hp := mul_nonneg (sub_nonneg.mpr h₁) (show 0 ≤ d+2/7 by linarith)
    nlinarith only [hp,hd]
  · have hd2 : 2/7 ≤ d := le_of_lt (lt_of_not_ge h₁)
    by_cases h₂ : d ≤ 17/56
    · apply le_trans _ (lower_two_seventh_bands η hd2)
      apply (div_le_iff₀ hden).mpr
      have hp := mul_nonneg (sub_nonneg.mpr h₂)
        (show 0 ≤ 14*(17/56+d)-1 by linarith)
      nlinarith only [hp]
    · apply le_trans _ (lower_quarter_offset η hd hd3)
      apply (div_le_iff₀ hden).mpr
      have hd17 : 17/56 ≤ d := le_of_lt (lt_of_not_ge h₂)
      have hp := mul_nonneg (sub_nonneg.mpr hd17) (show 0 ≤ d+17/56 by linarith)
      nlinarith only [hp,hd17]

theorem ordinary_menu_third (η : Q) {d : ℝ}
    (hd : 1/4 ≤ d) (hd3 : d ≤ 1/3) :
    max (1/20 : ℝ) (d-1/4) ≤ ordinarySup η d :=
  max_le (lower_twentieth η hd) (lower_quarter_offset η hd hd3)

end Shortcut.W8EX.CoreJia.DenseThirdBounds

