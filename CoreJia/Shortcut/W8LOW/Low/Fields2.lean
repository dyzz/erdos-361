module
public import Shortcut.W8LOW.Low.Rank

@[expose] public section


/-! # W8LOW: the remaining elementary window fields at model level

* `field_capP_two`: `2t ≤ 1 + a` ⇒ `w(t) ≤ 1/2 = P_2` (no index hypothesis needed);
* `wq_mono`: `w` is nondecreasing (lem:cj-d23-classstrips (i));
* `wq_nonneg`, `F_nonneg`;
* `field_zero`: `v ≤ a` ⇒ `w(v) = 0` and `F(v) = 0` (nothing before the first clock). -/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

open MeasureTheory Set
open scoped Pointwise Classical

namespace Shortcut.W8LOW.Low

open Erdos361.Final Erdos361.W0Contract Shortcut.W8LOW.P8

variable {Q : Type*} [Fintype Q] [AddCommGroup Q] {Ω : Q → Set ℝ} {a : ℝ} {σ ν : Q}

/-- **(F1), `k = 2`** -/
theorem field_capP_two (hΩ : TargetAdmissible Ω ν) (ha : 0 < a) (hσ : a ∈ Ω σ) {μ : Q} (hμ : ν = μ + μ)
    {t : ℝ} (ht : 0 ≤ t) (h2t : 2 * t ≤ 1 + a) : wq Ω a t ≤ 1 / 2 := by
  by_contra hw
  push Not at hw
  obtain ⟨H, -, -, hwr, hr⟩ := window_Pj hΩ ha hσ hμ (j := 2) (by norm_num) ht (by exact_mod_cast h2t)
    (by norm_num; linarith)
  have hI : (0 : ℝ) < H.index := index_pos H
  have h2 : 2 * (cls Ω t H).card ≤ H.index := by
    split_ifs at hr <;> omega
  have : ((cls Ω t H).card : ℝ) / H.index ≤ 1 / 2 := by
    rw [div_le_div_iff₀ hI (by norm_num)]
    have : (2 * (cls Ω t H).card : ℝ) ≤ H.index := by exact_mod_cast h2
    linarith
  linarith

theorem wq_nonneg (ha : 0 ≤ a) (t : ℝ) : 0 ≤ wq Ω a t := by
  unfold wq
  exact div_nonneg (Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg) (by positivity)

/-- **monotone windows** -/
theorem wq_mono (hΩ : TargetAdmissible Ω ν) (ha : 0 < a) (hσ : a ∈ Ω σ) {s t : ℝ} (hst : s ≤ t) :
    wq Ω a s ≤ wq Ω a t := by
  rw [wq_eq ⊤ s, wq_eq ⊤ t]
  apply div_le_div_of_nonneg_right _ ha.le
  exact Finset.sum_le_sum fun y _ => classstrips_i hΩ ha.le hσ (H := ⊤) (AddSubgroup.mem_top σ) y hst

theorem F_nonneg (v : ℝ) : 0 ≤ prefixMass Ω v := by
  unfold prefixMass intervalMass
  exact div_nonneg (Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg) (Nat.cast_nonneg _)

/-- `a·w(v) ≤ F(v)` -/
theorem wq_le_F (hΩ : TargetAdmissible Ω ν) (ha : 0 < a) (v : ℝ) : a * wq Ω a v ≤ prefixMass Ω v := by
  unfold wq prefixMass intervalMass
  have hn : (0 : ℝ) < Fintype.card Q := card_pos'
  rw [mul_div_assoc', div_le_div_iff₀ (by positivity) hn]
  have : ∑ g, (volume (win Ω a v g)).toReal ≤ ∑ g, (volume (Ω g ∩ Icc 0 v)).toReal := by
    apply Finset.sum_le_sum
    intro g _
    apply ENNReal.toReal_mono (vol_Icc_ne_top _ _)
    apply measure_mono
    rintro x ⟨hx, hx1, hx2⟩
    exact ⟨hx, hΩ.nonnegative _ _ hx, hx2⟩
  have := mul_le_mul_of_nonneg_right this (mul_pos hn ha).le
  linarith

/-- **nothing before the first clock** -/
theorem field_zero (hΩ : TargetAdmissible Ω ν) (ha : 0 < a) (hleast : ∀ g x, x ∈ Ω g → 0 < x → a ≤ x)
    {v : ℝ} (hv : v ≤ a) : wq Ω a v = 0 ∧ prefixMass Ω v = 0 := by
  have hF : prefixMass Ω v = 0 := by
    have h := F_le_rank hleast hΩ (⊤ : AddSubgroup Q) v
    rw [max_eq_left (by linarith), mul_zero] at h
    have hI : (0 : ℝ) < (⊤ : AddSubgroup Q).index := index_pos _
    have := F_nonneg (Ω := Ω) v
    nlinarith
  refine ⟨le_antisymm ?_ (wq_nonneg ha.le v), hF⟩
  have := wq_le_F hΩ ha v
  rw [hF] at this
  nlinarith

end Shortcut.W8LOW.Low

#print axioms Shortcut.W8LOW.Low.field_capP_two
#print axioms Shortcut.W8LOW.Low.wq_mono
#print axioms Shortcut.W8LOW.Low.field_zero
