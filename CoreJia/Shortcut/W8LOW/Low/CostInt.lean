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
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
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

@[expose] public section


/-! # W8LOW: the integrated cost line used in lem:cj-prefix-rank

For costs `c : E → [0,1]` and `0 ≤ δ ≤ 1/2`, `λ ≥ 0`: if for all `s ∈ (0,1)`
`|E_{<s}| + |E_{<1-s}| ≤ |E| + λ·[δ < s < 1-δ]`, then `2 Σ_E (1 - c) ≤ |E| + λ(1 - 2δ)`
(integrate over `s ∈ (0,1)`). -/

set_option autoImplicit false

noncomputable section

open MeasureTheory Set
open scoped ENNReal

namespace Shortcut.W8LOW.Low

theorem lint_Ioi_restrict {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1) :
    (volume.restrict (Ioo (0 : ℝ) 1)) (Ioi c) = ENNReal.ofReal (1 - c) := by
  rw [Measure.restrict_apply measurableSet_Ioi]
  have : Ioi c ∩ Ioo (0 : ℝ) 1 = Ioo (max c 0) 1 := by
    ext x; simp only [mem_inter_iff, mem_Ioi, mem_Ioo, max_lt_iff]; tauto
  rw [this, Real.volume_Ioo, max_eq_left hc0]

theorem lint_Iio_restrict {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1) :
    (volume.restrict (Ioo (0 : ℝ) 1)) (Iio (1 - c)) = ENNReal.ofReal (1 - c) := by
  rw [Measure.restrict_apply measurableSet_Iio]
  have : Iio (1 - c) ∩ Ioo (0 : ℝ) 1 = Ioo 0 (min (1 - c) 1) := by
    ext x; simp only [mem_inter_iff, mem_Iio, mem_Ioo, lt_min_iff]; tauto
  rw [this, Real.volume_Ioo, min_eq_left (by linarith), sub_zero]

theorem cost_integral {α : Type*} (E : Finset α) (c : α → ℝ) (hc0 : ∀ y ∈ E, 0 ≤ c y) (hc1 : ∀ y ∈ E, c y ≤ 1)
    (δ lam : ℝ) (hδ : 0 ≤ δ) (hδ2 : δ ≤ 1 / 2) (hlam : 0 ≤ lam)
    (h : ∀ s : ℝ, 0 < s → s < 1 → ((E.filter fun y => c y < s).card : ℝ) + (E.filter fun y => c y < 1 - s).card ≤
      E.card + (if δ < s ∧ s < 1 - δ then lam else 0)) :
    2 * ∑ y ∈ E, (1 - c y) ≤ E.card + lam * (1 - 2 * δ) := by
  classical
  set μ := volume.restrict (Ioo (0 : ℝ) 1)
  -- the integrand as a sum of indicators
  let F : ℝ → ℝ≥0∞ := fun s => ∑ y ∈ E, ((Ioi (c y)).indicator 1 s + (Iio (1 - c y)).indicator 1 s)
  let G : ℝ → ℝ≥0∞ := fun s => (E.card : ℝ≥0∞) + (Ioo δ (1 - δ)).indicator (fun _ => ENNReal.ofReal lam) s
  have hF : ∫⁻ s, F s ∂μ = ∑ y ∈ E, (ENNReal.ofReal (1 - c y) + ENNReal.ofReal (1 - c y)) := by
    simp only [F]
    rw [lintegral_finsetSum]
    · apply Finset.sum_congr rfl
      intro y hy
      rw [lintegral_add_left ((measurable_one).indicator measurableSet_Ioi),
        lintegral_indicator_one measurableSet_Ioi, lintegral_indicator_one measurableSet_Iio,
        lint_Ioi_restrict (hc0 y hy) (hc1 y hy), lint_Iio_restrict (hc0 y hy) (hc1 y hy)]
    · intro y _
      exact ((measurable_one).indicator measurableSet_Ioi).add ((measurable_one).indicator measurableSet_Iio)
  have hG : ∫⁻ s, G s ∂μ = (E.card : ℝ≥0∞) + ENNReal.ofReal lam * ENNReal.ofReal (1 - 2 * δ) := by
    simp only [G]
    rw [lintegral_add_left measurable_const, lintegral_const, lintegral_indicator_const measurableSet_Ioo]
    have h1 : μ univ = 1 := by simp [μ, Real.volume_Ioo]
    have h2 : μ (Ioo δ (1 - δ)) = ENNReal.ofReal (1 - 2 * δ) := by
      simp only [μ]
      rw [Measure.restrict_apply measurableSet_Ioo]
      have : Ioo δ (1 - δ) ∩ Ioo (0 : ℝ) 1 = Ioo δ (1 - δ) := by
        ext x; simp only [mem_inter_iff, mem_Ioo]
        constructor
        · rintro ⟨h, _⟩; exact h
        · rintro ⟨h1, h2⟩; exact ⟨⟨h1, h2⟩, by linarith, by linarith⟩
      rw [this, Real.volume_Ioo]; ring_nf
    rw [h1, h2, mul_one]
  -- pointwise comparison on `(0,1)`
  have hle : ∫⁻ s, F s ∂μ ≤ ∫⁻ s, G s ∂μ := by
    apply setLIntegral_mono_ae' measurableSet_Ioo
    refine Filter.Eventually.of_forall fun s hs => ?_
    obtain ⟨hs0, hs1⟩ := hs
    have hcount : F s = (((E.filter fun y => c y < s).card + (E.filter fun y => c y < 1 - s).card : ℕ) :
        ℝ≥0∞) := by
      simp only [F, Finset.sum_add_distrib, Set.indicator_apply, mem_Ioi, mem_Iio, Pi.one_apply]
      rw [Finset.sum_boole, Finset.sum_boole]
      have e : (E.filter fun x => s < 1 - c x) = (E.filter fun y => c y < 1 - s) :=
        Finset.filter_congr fun y _ => ⟨fun h => by linarith, fun h => by linarith⟩
      rw [e]; push_cast; rfl
    rw [hcount]
    have hr := h s hs0 hs1
    have hGs : G s = ENNReal.ofReal ((E.card : ℝ) + (if δ < s ∧ s < 1 - δ then lam else 0)) := by
      simp only [G, Set.indicator_apply, mem_Ioo]
      split_ifs with hh
      · rw [ENNReal.ofReal_add (Nat.cast_nonneg _) hlam, ENNReal.ofReal_natCast]
      · rw [add_zero, add_zero, ENNReal.ofReal_natCast]
    rw [hGs, ← ENNReal.ofReal_natCast]
    apply ENNReal.ofReal_le_ofReal
    push_cast; exact hr
  rw [hF, hG] at hle
  -- back to reals
  have hfin : ∀ y ∈ E, ENNReal.ofReal (1 - c y) + ENNReal.ofReal (1 - c y) = ENNReal.ofReal (2 * (1 - c y)) := by
    intro y hy
    rw [← ENNReal.ofReal_add (by linarith [hc1 y hy]) (by linarith [hc1 y hy])]; ring_nf
  rw [Finset.sum_congr rfl hfin, ← ENNReal.ofReal_sum_of_nonneg (fun y hy => by linarith [hc1 y hy]),
    ← ENNReal.ofReal_mul hlam, ← ENNReal.ofReal_natCast,
    ← ENNReal.ofReal_add (Nat.cast_nonneg _) (mul_nonneg hlam (by linarith))] at hle
  have := (ENNReal.ofReal_le_ofReal_iff
    (add_nonneg (Nat.cast_nonneg _) (mul_nonneg hlam (by linarith)))).1 hle
  rw [Finset.mul_sum]; exact this

end Shortcut.W8LOW.Low

#print axioms Shortcut.W8LOW.Low.cost_integral
