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
-- W8EX port: verbatim copy of `CoreJia.PhaseMeasure_Mg0` (port436), module/namespace renamed (tools/port.py).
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
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
public import Mathlib.MeasureTheory.Function.Floor
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.MeasureTheory.Measure.Real
public import Mathlib.MeasureTheory.PiSystem
public import Mathlib.Analysis.Normed.Group.Tannery

@[expose] public section

namespace CoreJia
end CoreJia

/-! merged module `CoreJia.PhaseMeasure_Mg0` (cj_cluster): `CoreJia.PeriodicAveraging`, `CoreJia.DominatedMeasureConvergence` -/

section
-- from `CoreJia.PeriodicAveraging`
@[expose] public section


/-! High-frequency interval averaging from the bounded primitive of a
zero-mean periodic function. The frequency need not be an integer.
-/
noncomputable section
open Set MeasureTheory Filter Function
open scoped Topology
namespace Shortcut.W8EX.CoreJia.PeriodicAveraging
open _root_.CoreJia

private theorem zero_mean_primitive_bound (f : ℝ → ℝ)
    (hf : Periodic f 1) (hi : IntervalIntegrable f volume 0 1)
    (hmean : (∫ x in (0 : ℝ)..1, f x) = 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ, |∫ x in (0 : ℝ)..t, f x| ≤ C := by
  let A : Set ℝ := (fun t => ∫ x in (0 : ℝ)..t, f x) '' Icc 0 1
  refine ⟨|sInf A| + |sSup A|, add_nonneg (abs_nonneg _) (abs_nonneg _), ?_⟩
  intro t
  have hlo := hf.sInf_add_zsmul_le_integral_of_pos hi (by norm_num : (0 : ℝ) < 1) t
  have hhi := hf.integral_le_sSup_add_zsmul_of_pos hi (by norm_num : (0 : ℝ) < 1) t
  simp only [hmean, smul_zero, add_zero] at hlo hhi
  apply abs_le.mpr
  constructor
  · have ha := neg_abs_le (sInf A)
    have hb := abs_nonneg (sSup A)
    change sInf A ≤ _ at hlo
    linarith
  · have ha := abs_nonneg (sInf A)
    have hb := le_abs_self (sSup A)
    change _ ≤ sSup A at hhi
    linarith

/-- The mean of a periodic function controls every fixed real interval at
arbitrarily high positive frequencies, with no pointwise equidistribution
claim at rational times. -/
theorem tendsto_interval_average (f : ℝ → ℝ)
    (hf : Periodic f 1) (hi : IntervalIntegrable f volume 0 1)
    (freq : ℕ → ℝ) (hfreq : Tendsto freq atTop atTop) (a b : ℝ) :
    Tendsto (fun n => ∫ t in a..b, f (freq n * t)) atTop
      (𝓝 ((b-a) * ∫ x in (0 : ℝ)..1, f x)) := by
  let c : ℝ := ∫ x in (0 : ℝ)..1, f x
  let g : ℝ → ℝ := fun x => f x-c
  have hg : Periodic g 1 := by
    intro x
    dsimp [g]
    rw [hf x]
  have hgi : IntervalIntegrable g volume 0 1 := hi.sub intervalIntegrable_const
  have hgmean : (∫ x in (0 : ℝ)..1, g x) = 0 := by
    rw [show g = fun x => f x-c from rfl,
      intervalIntegral.integral_sub hi intervalIntegrable_const]
    simp [c]
  obtain ⟨C, hC, hbound⟩ := zero_mean_primitive_bound g hg hgi hgmean
  have hgi_all : ∀ x y, IntervalIntegrable g volume x y :=
    hg.intervalIntegrable₀ (by norm_num) hgi
  have hgsub (x y : ℝ) : (∫ t in x..y, g t) =
      (∫ t in (0 : ℝ)..y, g t) - ∫ t in (0 : ℝ)..x, g t :=
    (intervalIntegral.integral_interval_sub_left (hgi_all 0 y) (hgi_all 0 x)).symm
  have hnum (x y : ℝ) : |∫ t in x..y, g t| ≤ 2*C := by
    rw [hgsub]
    exact (abs_sub _ _).trans (by linarith [hbound y, hbound x])
  have hpositive : ∀ᶠ n in atTop, 0 < freq n := hfreq.eventually (eventually_gt_atTop 0)
  have hzero : Tendsto (fun n => ∫ t in a..b, g (freq n*t)) atTop (𝓝 0) := by
    apply squeeze_zero_norm' (a := fun n => (2*C) / freq n) ?_
      (tendsto_const_nhds.div_atTop hfreq)
    filter_upwards [hpositive] with n hn
    rw [intervalIntegral.integral_comp_mul_left _ hn.ne', smul_eq_mul,
      Real.norm_eq_abs, abs_mul, abs_inv, abs_of_pos hn]
    have hn0 : 0 ≤ (freq n)⁻¹ := inv_nonneg.mpr hn.le
    simpa only [div_eq_mul_inv, mul_comm] using
      mul_le_mul_of_nonneg_left (hnum (freq n*a) (freq n*b)) hn0
  have heq : ∀ᶠ n in atTop,
      (∫ t in a..b, f (freq n*t)) = (∫ t in a..b, g (freq n*t)) + (b-a)*c := by
    filter_upwards [hpositive] with n hn
    have hint : IntervalIntegrable (fun t => g (freq n*t)) volume a b := by
      simpa [hn.ne', mul_div_cancel_left₀] using
        (hgi_all (freq n*a) (freq n*b)).comp_mul_left (c := freq n)
    have hfun : (fun t => f (freq n*t)) = (fun t => g (freq n*t)+c) := by
      funext t
      dsimp [g]
      ring
    rw [hfun, intervalIntegral.integral_add hint intervalIntegrable_const]
    simp only [intervalIntegral.integral_const, smul_eq_mul]
  have ht := hzero.add_const ((b-a)*c)
  simpa only [zero_add] using (tendsto_congr' heq).mpr ht

end Shortcut.W8EX.CoreJia.PeriodicAveraging

end
end
end

section
-- from `CoreJia.DominatedMeasureConvergence`
@[expose] public section


/-! A uniformly dominated sequence of finite measures converges on all
measurable sets once it converges on a generating pi-system and on univ.
This is used to pass interval phase averaging to arbitrary Borel fibres.
-/
noncomputable section
open Set MeasureTheory Filter Function
open scoped Topology
namespace Shortcut.W8EX.CoreJia.DominatedMeasureConvergence
open _root_.CoreJia

variable {A : Type*} [MeasurableSpace A]

theorem real_iUnion (μ : Measure A) [IsFiniteMeasure μ]
    (f : ℕ → Set A) (hf : ∀ i, MeasurableSet (f i))
    (hd : Pairwise (Disjoint on f)) :
    μ.real (⋃ i, f i) = ∑' i, μ.real (f i) := by
  simp only [measureReal_def, measure_iUnion hd hf]
  exact ENNReal.tsum_toReal_eq (fun i => measure_ne_top μ (f i))

/-- Domination supplies uniform tail control in the disjoint-union step;
no regularity or boundary-zero condition is imposed on the final set. -/
theorem tendsto_on_measurable (μ : Measure A) [IsFiniteMeasure μ]
    (ν : ℕ → Measure A) (hν : ∀ n, ν n ≤ μ) (c : ℝ)
    {C : Set (Set A)} (hgen : ‹MeasurableSpace A› = MeasurableSpace.generateFrom C)
    (hpi : IsPiSystem C)
    (htotal : Tendsto (fun n => (ν n).real univ) atTop (𝓝 (c * μ.real univ)))
    (hbase : ∀ s ∈ C, Tendsto (fun n => (ν n).real s) atTop (𝓝 (c * μ.real s)))
    (s : Set A) (hs : MeasurableSet s) :
    Tendsto (fun n => (ν n).real s) atTop (𝓝 (c * μ.real s)) := by
  let (n : ℕ) : IsFiniteMeasure (ν n) := isFiniteMeasure_of_le μ (hν n)
  induction s, hs using MeasurableSpace.induction_on_inter hgen hpi with
  | empty => simp
  | basic s hs => exact hbase s hs
  | compl s hs ih =>
      simpa only [measureReal_compl hs, mul_sub] using htotal.sub ih
  | iUnion f hdis hmeas ih =>
      have hsum : Summable (fun i => μ.real (f i)) := summable_measure_toReal hmeas hdis
      have hbound : ∀ᶠ n in atTop, ∀ i, ‖(ν n).real (f i)‖ ≤ μ.real (f i) := by
        exact Eventually.of_forall fun n i => by
          rw [Real.norm_eq_abs, abs_of_nonneg measureReal_nonneg]
          exact ENNReal.toReal_mono (measure_ne_top μ (f i)) (hν n (f i))
      have ht := tendsto_tsum_of_dominated_convergence hsum ih hbound
      simpa only [real_iUnion μ f hmeas hdis,
        real_iUnion (ν _) f hmeas hdis, tsum_mul_left] using ht

end Shortcut.W8EX.CoreJia.DominatedMeasureConvergence

end
end
end
