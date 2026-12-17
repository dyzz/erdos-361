module
public import Mathlib.Tactic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
public import Mathlib.MeasureTheory.Function.Floor
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.MeasureTheory.Measure.Real
public import Mathlib.MeasureTheory.PiSystem
public import Mathlib.Analysis.Normed.Group.Tannery

@[expose] public section


/-!
# Periodic averaging over measurable sets

`PhaseMeasure.tendsto_borel_closed_prefix`: at high frequency the phase window `(a,b)` occupies
the proportion `b - a` of every measurable subset of `[0,d]`.
-/

noncomputable section
open Set MeasureTheory Filter Function
open scoped Topology
namespace Erdos361.Paper

/-! ### PeriodicAveraging -/

namespace PeriodicAveraging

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

end PeriodicAveraging

/-! ### DominatedMeasureConvergence -/

namespace DominatedMeasureConvergence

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

end DominatedMeasureConvergence

/-! ### PhaseMeasure -/

namespace PhaseMeasure

def window (a b : ℝ) : Set ℝ := {t | Int.fract t ∈ Ioo a b}

def mask (a b : ℝ) : ℝ → ℝ := (window a b).indicator (fun _ => 1)

def scaledWindow (c a b : ℝ) : Set ℝ := {t | c*t ∈ window a b}

theorem window_measurable (a b : ℝ) : MeasurableSet (window a b) :=
  measurable_fract measurableSet_Ioo

theorem scaledWindow_measurable (c a b : ℝ) : MeasurableSet (scaledWindow c a b) :=
  (measurable_const.mul measurable_id) (window_measurable a b)

theorem mask_measurable (a b : ℝ) : Measurable (mask a b) :=
  measurable_const.indicator (window_measurable a b)

theorem mask_periodic (a b : ℝ) : Periodic (mask a b) 1 := by
  classical
  intro t
  simp only [mask, Set.indicator_apply, window, mem_ofPred_eq]
  simp only [Int.fract_add_one]

theorem mask_norm_le (a b t : ℝ) : ‖mask a b t‖ ≤ 1 := by
  by_cases ht : t ∈ window a b <;> simp [mask, ht]

theorem mask_intervalIntegrable (a b x y : ℝ) :
    IntervalIntegrable (mask a b) volume x y := by
  have hint (u v : ℝ) : IntegrableOn (mask a b) (Ioc u v) volume :=
    IntegrableOn.of_bound measure_Ioc_lt_top (mask_measurable a b).aestronglyMeasurable
      1 (Eventually.of_forall (mask_norm_le a b))
  exact ⟨hint x y, hint y x⟩

theorem mask_mean {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
    (∫ t in (0 : ℝ)..1, mask a b t) = b-a := by
  classical
  rw [intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
  have heq : ∀ t ∈ Ioc (0 : ℝ) 1,
      mask a b t = (Ioo a b).indicator (fun _ => (1 : ℝ)) t := by
    intro t ht
    rcases lt_or_eq_of_le ht.2 with ht1 | rfl
    · simp only [mask, Set.indicator_apply, window, mem_ofPred_eq]
      simp only [Int.fract_eq_self.mpr ⟨ht.1.le, ht1⟩]
    · simp [mask, window, not_lt_of_ge ha, not_lt_of_ge hb]
  rw [setIntegral_congr_fun measurableSet_Ioc heq, setIntegral_indicator measurableSet_Ioo]
  have hsub : Ioo a b ⊆ Ioc (0 : ℝ) 1 := by
    intro t ht
    exact ⟨ha.trans_lt ht.1, ht.2.le.trans hb⟩
  rw [inter_eq_right.mpr hsub, setIntegral_const]
  simp [measureReal_def, Real.volume_Ioo, ENNReal.toReal_ofReal (sub_nonneg.mpr hab)]

theorem interval_mask_eq_measure (c a b x y : ℝ) (hxy : x ≤ y) :
    (∫ t in x..y, mask a b (c*t)) =
      volume.real (Ioc x y ∩ scaledWindow c a b) := by
  rw [intervalIntegral.integral_of_le hxy]
  have hfun : (fun t => mask a b (c*t)) =
      (scaledWindow c a b).indicator (fun _ => (1 : ℝ)) := by
    funext t
    rfl
  rw [hfun, setIntegral_indicator (scaledWindow_measurable c a b), setIntegral_const]
  simp

theorem tendsto_interval_window {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1)
    (freq : ℕ → ℝ) (hfreq : Tendsto freq atTop atTop) (x y : ℝ) :
    Tendsto (fun n => volume.real (Ioc x y ∩ scaledWindow (freq n) a b)) atTop
      (𝓝 ((b-a) * volume.real (Ioc x y))) := by
  by_cases hxy : x ≤ y
  · have ht := PeriodicAveraging.tendsto_interval_average (mask a b)
      (mask_periodic a b) (mask_intervalIntegrable a b 0 1) freq hfreq x y
    simp_rw [interval_mask_eq_measure _ _ _ _ _ hxy] at ht
    simpa only [mask_mean ha hab hb,
      measureReal_def, Real.volume_Ioc, ENNReal.toReal_ofReal (sub_nonneg.mpr hxy),
      mul_comm] using ht
  · have hempty : Ioc x y = ∅ := Ioc_eq_empty (not_lt_of_ge (le_of_not_ge hxy))
    simp [hempty]

/-- A strict phase window occupies its exact length asymptotically in every
measurable real prefix, including arbitrary disconnected or fractal fibres. -/
theorem tendsto_borel_window {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1)
    (freq : ℕ → ℝ) (hfreq : Tendsto freq atTop atTop)
    (A : Set ℝ) (hA : MeasurableSet A) (d : ℝ) :
    Tendsto (fun n => volume.real ((A ∩ Ioc 0 d) ∩ scaledWindow (freq n) a b)) atTop
      (𝓝 ((b-a) * volume.real (A ∩ Ioc 0 d))) := by
  let μ : Measure ℝ := volume.restrict (Ioc 0 d)
  let ν : ℕ → Measure ℝ := fun n => μ.restrict (scaledWindow (freq n) a b)
  have hν (n : ℕ) : ν n ≤ μ := Measure.restrict_le_self
  have hνeq (n : ℕ) (s : Set ℝ) (hs : MeasurableSet s) :
      (ν n).real s = volume.real ((s ∩ Ioc 0 d) ∩ scaledWindow (freq n) a b) := by
    dsimp [ν, μ]
    rw [measureReal_restrict_apply hs,
      measureReal_restrict_apply (hs.inter (scaledWindow_measurable _ _ _))]
    congr 1
    ext t
    simp only [mem_inter_iff]
    tauto
  have htotal : Tendsto (fun n => (ν n).real univ) atTop (𝓝 ((b-a)*μ.real univ)) := by
    simpa only [hνeq _ _ MeasurableSet.univ, univ_inter,
      μ, measureReal_restrict_apply_univ] using
        tendsto_interval_window ha hab hb freq hfreq 0 d
  have hbase : ∀ s ∈ {S : Set ℝ | ∃ l u, l < u ∧ Ioc l u = S},
      Tendsto (fun n => (ν n).real s) atTop (𝓝 ((b-a)*μ.real s)) := by
    rintro s ⟨x,y,_,rfl⟩
    simpa only [hνeq _ _ measurableSet_Ioc, μ, measureReal_restrict_apply measurableSet_Ioc,
      Ioc_inter_Ioc] using
        tendsto_interval_window ha hab hb freq hfreq (max x 0) (min y d)
  have ht := DominatedMeasureConvergence.tendsto_on_measurable μ ν hν (b-a)
    (borel_eq_generateFrom_Ioc ℝ) (isPiSystem_Ioc id id) htotal hbase A hA
  simpa only [hνeq _ _ hA, μ, measureReal_restrict_apply hA] using ht

/-- The scoring interval remains the original closed [0,d]. Only the equality
of its Lebesgue mass with (0,d] is used; source endpoint membership is unchanged. -/
theorem tendsto_borel_closed_prefix {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1)
    (freq : ℕ → ℝ) (hfreq : Tendsto freq atTop atTop)
    (A : Set ℝ) (hA : MeasurableSet A) (d : ℝ) :
    Tendsto (fun n => volume.real ((A ∩ Icc 0 d) ∩ scaledWindow (freq n) a b)) atTop
      (𝓝 ((b-a) * volume.real (A ∩ Icc 0 d))) := by
  have hchange (B : Set ℝ) :
      volume.real ((A ∩ Ioc 0 d) ∩ B) = volume.real ((A ∩ Icc 0 d) ∩ B) := by
    apply measureReal_congr
    filter_upwards [Ioc_ae_eq_Icc (μ := volume) (a := (0 : ℝ)) (b := d)] with t ht
    simp only [mem_inter_iff]
    rw [ht]
  have hmass : volume.real (A ∩ Ioc 0 d) = volume.real (A ∩ Icc 0 d) := by
    simpa only [inter_univ] using hchange univ
  have ht := tendsto_borel_window ha hab hb freq hfreq A hA d
  simpa only [hchange, hmass] using ht

end PhaseMeasure

end Erdos361.Paper
end
