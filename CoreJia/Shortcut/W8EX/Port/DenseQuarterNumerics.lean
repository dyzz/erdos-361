module
public import Mathlib.Tactic.NormNum.Parity
public import Mathlib.Tactic.NormNum.Prime
public import Mathlib.Tactic.NormNum.IsCoprime
public import Mathlib.Tactic.NormNum.GCD
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Data.List.GetD
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Data.Fin.Tuple.Sort
-- W8EX port: verbatim copy of `CoreJia.DenseQuarterNumerics` (port436), module/namespace renamed (tools/port.py).
public import Mathlib.Tactic.Abel
public import Mathlib.Tactic.ApplyFun
public import Mathlib.Tactic.ByContra
public import Mathlib.Tactic.Choose
public import Mathlib.Tactic.Convert
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.GCongr
public import Mathlib.Tactic.IntervalCases
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.NthRewrite
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Push
public import Mathlib.Tactic.Rify
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.SimpRw
public import Mathlib.Tactic.SplitIfs
public import Mathlib.Tactic.Tauto
public import Mathlib.Tactic.Zify
public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Order.Floor.Semiring
public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.Nat.Factors
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.List.Sort
public import Mathlib.Basic.Real.Basic

@[expose] public section

namespace CoreJia
end CoreJia

@[expose] public section


/-! Exact numerical payments for the closed first-quarter dense window.
The layer parameter is real, with m ≥ 18; no integrality is used.
The two estimates correspond to G4_DENSE_ENTIRE_FIRST_QUARTER §§3–4.
All variation in the cutoff is handled by rational differences, without
derivative assumptions or a finite grid. -/
noncomputable section
namespace Shortcut.W8EX.CoreJia.DenseQuarterNumerics
open _root_.CoreJia

/-- The large-hole linear numerator is paid for every real cutoff.
Its sharp breakpoint at m=18 is retained. -/
theorem linear_numerator_bound {m d : ℝ} (hm : 18 ≤ m) :
    d/2+m*(13*d/36-1/18) ≤ (m+1)*max (1/30) (d-1/5) := by
  have hm0 : 0 ≤ m := by linarith
  have hm1 : 0 ≤ m+1 := by linarith
  by_cases hd : d ≤ 7/30
  · have hstep := mul_nonneg hm0 (sub_nonneg.mpr hd)
    have hlinear : d/2+m*(13*d/36-1/18) ≤ (m+1)*(1/30) := by
      nlinarith only [hm,hd,hstep]
    exact hlinear.trans
      (mul_le_mul_of_nonneg_left (le_max_left (1/30) (d-1/5)) hm1)
  · have hd' : 7/30 ≤ d := le_of_lt (lt_of_not_ge hd)
    have hstep := mul_nonneg hm0 (sub_nonneg.mpr hd')
    have hlinear : d/2+m*(13*d/36-1/18) ≤ (m+1)*(d-1/5) := by
      nlinarith only [hm,hd',hstep]
    exact hlinear.trans
      (mul_le_mul_of_nonneg_left (le_max_right (1/30) (d-1/5)) hm1)


private def smooth (m d : ℝ) : ℝ :=
  m*d^2/(1+3*d)+(5*d-1)/4+(1+3*d)/(16*m)

private theorem fraction_difference {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    b^2/(1+3*b)-a^2/(1+3*a) =
      (b-a)*(a+b+3*a*b)/((1+3*a)*(1+3*b)) := by
  have hna : 1+3*a ≠ 0 := ne_of_gt (by positivity)
  have hnb : 1+3*b ≠ 0 := ne_of_gt (by positivity)
  field_simp
  ring

/-- The rational quadratic has nonnegative increments bounded by one
quarter of the interval length throughout the larger interval [0,1/3]. -/
private theorem fraction_increment {a b : ℝ}
    (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1/3) :
    0 ≤ b^2/(1+3*b)-a^2/(1+3*a) ∧
      b^2/(1+3*b)-a^2/(1+3*a) ≤ (b-a)/4 := by
  have hb0 : 0 ≤ b := ha.trans hab
  have ha3 : a ≤ 1/3 := hab.trans hb
  have hab3 : a*b ≤ (1/3:ℝ)*(1/3) :=
    mul_le_mul ha3 hb hb0 (by norm_num)
  have hden : 0 < (1+3*a)*(1+3*b) := by positivity
  have hnum : 4*(a+b+3*a*b) ≤ (1+3*a)*(1+3*b) := by
    nlinarith only [ha3,hb,hab3]
  rw [fraction_difference ha hb0]
  constructor
  · exact div_nonneg
      (mul_nonneg (sub_nonneg.mpr hab) (by positivity)) hden.le
  · apply (div_le_iff₀ hden).mpr
    have hscaled := mul_le_mul_of_nonneg_left hnum (sub_nonneg.mpr hab)
    nlinarith only [hscaled]

private theorem smooth_mono {m a b : ℝ} (hm : 18 ≤ m)
    (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1/3) :
    smooth m a ≤ smooth m b := by
  have hm0 : 0 ≤ m := by linarith
  have hratio : a^2/(1+3*a) ≤ b^2/(1+3*b) := by
    linarith only [(fraction_increment ha hab hb).1]
  have hg : m*a^2/(1+3*a) ≤ m*b^2/(1+3*b) := by
    simpa only [← mul_div_assoc] using mul_le_mul_of_nonneg_left hratio hm0
  have hlast : (1+3*a)/(16*m) ≤ (1+3*b)/(16*m) :=
    div_le_div_of_nonneg_right (by linarith) (by positivity)
  dsimp only [smooth]
  linarith only [hg,hlast,hab]

private theorem smooth_increment {m a b : ℝ} (hm : 18 ≤ m)
    (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1/3) :
    smooth m b-smooth m a ≤ (m+1)*(b-a) := by
  have hm0 : 0 < m := by linarith
  have hcorr : 3/(16*m) ≤ (1/96:ℝ) := by
    apply (div_le_iff₀ (by positivity : 0 < 16*m)).mpr
    nlinarith only [hm]
  have hslope : m/4+5/4+3/(16*m) ≤ m+1 := by
    linarith only [hm,hcorr]
  have hg := mul_le_mul_of_nonneg_left (fraction_increment ha hab hb).2 hm0.le
  have he : smooth m b-smooth m a =
      m*(b^2/(1+3*b)-a^2/(1+3*a))+(5/4+3/(16*m))*(b-a) := by
    dsimp only [smooth]
    ring
  rw [he]
  calc
    m*(b^2/(1+3*b)-a^2/(1+3*a))+(5/4+3/(16*m))*(b-a) ≤
        m*((b-a)/4)+(5/4+3/(16*m))*(b-a) :=
      _root_.add_le_add hg le_rfl
    _ = (m/4+5/4+3/(16*m))*(b-a) := by ring
    _ ≤ (m+1)*(b-a) :=
      mul_le_mul_of_nonneg_right hslope (sub_nonneg.mpr hab)

private theorem smooth_breakpoint_margin {m : ℝ} (hm : 18 ≤ m) :
    smooth m (7/30)+91/9792 ≤ (m+1)/30 := by
  exact by have hm0 : 0 < m := by linarith
           have hcorr : 17/(160*m) ≤ (17/2880:ℝ) := by
             apply (div_le_iff₀ (by positivity : 0 < 160*m)).mpr
             nlinarith only [hm]
           have he : smooth m (7/30) = 49*m/1530+1/24+17/(160*m) := by
             dsimp only [smooth]
             field_simp
             ring
           rw [he]
           linarith only [hm,hcorr]

/-- The small-hole convex endpoint is paid by the same two-band envelope.
Both cutoff endpoints and m=18 are included. -/
theorem smooth_numerator_bound {m d : ℝ} (hm : 18 ≤ m)
    (hd : 1/5 ≤ d) (hd4 : d ≤ 1/4) :
    m*d^2/(1+3*d)+(5*d-1)/4+(1+3*d)/(16*m) ≤
      (m+1)*max (1/30) (d-1/5) := by
  change smooth m d ≤ (m+1)*max (1/30) (d-1/5)
  have hm1 : 0 ≤ m+1 := by linarith
  have hbase : smooth m (7/30) ≤ (m+1)/30 := by
    linarith only [smooth_breakpoint_margin hm]
  by_cases hside : d ≤ 7/30
  · have hmon := smooth_mono hm (show 0 ≤ d by linarith) hside (by norm_num)
    have hpay : smooth m d ≤ (m+1)*(1/30) := by linarith only [hmon,hbase]
    exact hpay.trans
      (mul_le_mul_of_nonneg_left (le_max_left (1/30) (d-1/5)) hm1)
  · have hstep := smooth_increment hm (by norm_num : (0:ℝ) ≤ 7/30)
      (le_of_lt (lt_of_not_ge hside)) (show d ≤ 1/3 by linarith)
    have hpay : smooth m d ≤ (m+1)*(d-1/5) := by nlinarith only [hstep,hbase]
    exact hpay.trans
      (mul_le_mul_of_nonneg_left (le_max_right (1/30) (d-1/5)) hm1)

end Shortcut.W8EX.CoreJia.DenseQuarterNumerics

