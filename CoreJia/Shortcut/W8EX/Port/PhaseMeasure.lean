module
-- W8EX port: verbatim copy of `CoreJia.PhaseMeasure` (port436), module/namespace renamed (tools/port.py).
public import Shortcut.W8EX.Port.PhaseMeasure_Mg0

@[expose] public section

namespace CoreJia
end CoreJia

@[expose] public section


/-! Exact high-frequency occupation of a strict fractional-phase window
inside an arbitrary Borel prefix. The source itself is never replaced by
an interval union and no exceptional actual point is inserted into a selector.
-/
noncomputable section
open Set MeasureTheory Filter Function
open scoped Topology
namespace Shortcut.W8EX.CoreJia.PhaseMeasure
open _root_.CoreJia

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

end Shortcut.W8EX.CoreJia.PhaseMeasure

