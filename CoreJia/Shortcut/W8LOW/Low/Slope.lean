module
public import Shortcut.W8LOW.Low.Period

@[expose] public section


/-! # W8LOW: the slope fields (capD, slope) of prop:cj-unirec at model level

The paper (08_layered.tex, `\emph{统一估计}`): "时间在该点以前的得分斜率至多为 `D_j`（`j≥3`）：这是将
引理 winquot (d)(e) 的两条窗口结论分别用于 `j` 与 `j-2` 个同一时刻所得".  Here the avoidance supplied by
winquot (e) / lem:cj-familyword for `k-2` copies of `t`,
`FamAvoid Ω σ ν (k-2) t : ν ∉ (k-2)·A(t) + ⟨σ⟩`, is a **hypothesis**; from it:
* `rep_av`: a stable quotient `J ∋ σ`, `ν ∉ J` with `(k-2) r + 2 + 2·1 ≤ I + (k-2)`;
* `rD_le`: `r_J(t)/I ≤ D_k` (`D_3 = 1`, `D_4 = 1/2`, `D_{j+2} ≥ f_j(I)` from `mkCoef_sound`);
* `score_slope`: `I (F(t) - F(s)) ≤ r_J(t) (t - s)` (classarea (ii));
* `field_capD`, `field_slope`: the fields (F1-D) and (F2) in clock units. -/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

open MeasureTheory Set
open scoped Pointwise Classical

namespace Shortcut.W8LOW.Low

open Erdos361.Final Erdos361.W0Contract Shortcut.W8LOW.P8

variable {Q : Type*} [Fintype Q] [AddCommGroup Q] {Ω : Q → Set ℝ} {a : ℝ} {σ ν : Q}
variable {M L h' : ℕ} {C : Coef}

/-- the avoidance of lem:cj-familyword / winquot (e): `ν ∉ j·A(t) + ⟨σ⟩` -/
def FamAvoid (Ω : Q → Set ℝ) (σ ν : Q) (j : ℕ) (t : ℝ) : Prop :=
  ν ∉ ((List.replicate j t).map (At Ω)).sum + cyc σ

/-- `D_3 = 1` -/
theorem mkCoef_d3 {M L h : ℕ} {C : Coef} (hC : mkCoef M L h = some C) : C.d 3 = 1 := by
  unfold mkCoef at hC
  cases hcs : (List.range' 2 59).mapM (coefK M L h) with
  | none => simp [hcs] at hC
  | some cs =>
  simp only [hcs, Option.some.injEq] at hC
  subst hC
  unfold Coef.d
  rw [List.getD_append _ _ _ _ (by simp)]
  rfl

/-- the quotient bound from the avoidance of `j` copies -/
theorem rep_av (hΩ : TargetAdmissible Ω ν) {μ : Q} (hμ : ν = μ + μ) {j : ℕ} (hj : 1 ≤ j) {t : ℝ}
    (ht : 0 ≤ t) (hfam : FamAvoid Ω σ ν j t) :
    ∃ H : AddSubgroup Q, σ ∈ H ∧ ν ∉ H ∧
      j * (cls Ω t H).card + 2 + (if 2 ∣ j ∧ 2 ∣ H.index then 2 else 0) ≤ H.index + j := by
  by_cases hev : 2 ∣ j
  · obtain ⟨m, rfl⟩ := hev
    have hm : List.replicate m t ++ List.replicate m t = List.replicate (2 * m) t := by
      rw [← List.replicate_add]; congr 1; ring
    obtain ⟨H, h1, h2, h3⟩ := window_even_av hΩ (σ := σ) (List.replicate m t)
      (fun s hs => (List.eq_of_mem_replicate hs) ▸ ht) (by simp; omega) (by rw [hm]; exact hfam)
    refine ⟨H, h1, h2, ?_⟩
    have h4 := le_trans (Nat.add_le_add_left (fix_card (H := H) hμ) _) h3
    simp only [List.map_replicate, List.sum_replicate, smul_eq_mul, List.length_replicate] at h4
    have e : 2 * m * (cls Ω t H).card = 2 * (m * (cls Ω t H).card) := by ring
    by_cases hI : 2 ∣ H.index
    · rw [if_pos hI] at h4; rw [if_pos ⟨dvd_mul_right 2 m, hI⟩]; omega
    · rw [if_neg hI] at h4; rw [if_neg (fun h => hI h.2)]; omega
  · obtain ⟨H, h1, h2, h3⟩ := window_list_av hΩ (List.replicate j t)
      (fun s hs => (List.eq_of_mem_replicate hs) ▸ ht) hfam
    refine ⟨H, h1, h2, ?_⟩
    simp only [List.map_replicate, List.sum_replicate, smul_eq_mul, List.length_replicate] at h3
    rw [if_neg (fun h => hev h.1)]
    omega

/-- `r_J(t)/I ≤ D_k` for the quotient of `k - 2` avoided copies -/
theorem rD_le (hΩ : TargetAdmissible Ω ν) {μ : Q} (hμ : ν = μ + μ) {d : ℝ}
    (hC : mkCoef M L h' = some C) (hX : IdxHyp Ω a d σ ν M L h') {k : ℕ} (hk3 : 3 ≤ k) (hk60 : k ≤ 60)
    {t : ℝ} (ht : 0 ≤ t) (hfam : FamAvoid Ω σ ν (k - 2) t) :
    ∃ H : AddSubgroup Q, σ ∈ H ∧ ν ∉ H ∧ ((cls Ω t H).card : ℝ) / H.index ≤ (C.d k : ℝ) := by
  obtain ⟨H, hσH, hνH, hr⟩ := rep_av hΩ hμ (by omega : 1 ≤ k - 2) ht hfam
  refine ⟨H, hσH, hνH, ?_⟩
  have hI : (0 : ℝ) < H.index := index_pos H
  rcases (show k = 3 ∨ k = 4 ∨ 5 ≤ k by omega) with rfl | rfl | hk5
  · rw [mkCoef_d3 hC]
    rw [div_le_iff₀ hI]; push_cast
    linarith [cls_card_le_index (Ω := Ω) H t]
  · rw [mkCoef_d4 hC]
    have h2 : 2 * (cls Ω t H).card ≤ H.index := by
      simp only [show (4 : ℕ) - 2 = 2 from rfl] at hr
      split_ifs at hr <;> omega
    rw [div_le_iff₀ hI]
    have : (2 * (cls Ω t H).card : ℝ) ≤ H.index := by exact_mod_cast h2
    push_cast; linarith
  · have hall := hX.idx H hσH hνH
    have h7 := allowed_ge7 hall
    have h1 := r_le_fk (by omega : 1 ≤ k - 2) (by omega : 2 ≤ H.index) hr
    have h2 := ((mkCoef_sound hC).1 (k - 2) (by omega) (by omega)).2.2.2.2 H.index hall
    rw [show k - 2 + 2 = k by omega] at h2
    have : ((cls Ω t H).card : ℚ) / H.index ≤ C.d k := h1.trans h2.2.1
    have h' := (Rat.cast_le (K := ℝ)).2 this
    rwa [Rat.cast_div, Rat.cast_natCast, Rat.cast_natCast] at h'

theorem F_mono {s t : ℝ} (hst : s ≤ t) : prefixMass Ω s ≤ prefixMass Ω t := by
  unfold prefixMass intervalMass
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  apply Finset.sum_le_sum
  intro g _
  exact ENNReal.toReal_mono (vol_Icc_ne_top _ _)
    (measure_mono (inter_subset_inter_right _ (Icc_subset_Icc le_rfl hst)))

/-- `a·w(t) = F(t) - F(t-a)` -/
theorem aw_eq (hΩ : TargetAdmissible Ω ν) (ha : 0 < a) (t : ℝ) :
    a * wq Ω a t = prefixMass Ω t - prefixMass Ω (t - a) := by
  rw [wq_eq (⊤ : AddSubgroup Q) t, mul_div_cancel₀ _ ha.ne', ← sum_sc_eq (⊤ : AddSubgroup Q) t,
    ← sum_sc_eq (⊤ : AddSubgroup Q) (t - a), ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun y _ => (sc_sub_sc hΩ ha.le _ y t).symm

/-- **score slope** (classarea (ii) over the active classes): `I(F(t) - F(s)) ≤ r_J(t)(t - s)` -/
theorem score_slope (hΩ : TargetAdmissible Ω ν) (H : AddSubgroup Q) {s t : ℝ} (hst : s ≤ t) :
    (H.index : ℝ) * (prefixMass Ω t - prefixMass Ω s) ≤ (cls Ω t H).card * (t - s) := by
  rw [← sum_sc_eq H t, ← sum_sc_eq H s, ← Finset.sum_sub_distrib, Finset.mul_sum,
    ← actSet_eq_cls hΩ, ← Finset.sum_filter_add_sum_filter_not Finset.univ (Active Ω t H)]
  have h1 : ∑ y ∈ Finset.univ.filter (fun y => ¬ Active Ω t H y),
      (H.index : ℝ) * (sc Ω H y t - sc Ω H y s) ≤ 0 := by
    apply Finset.sum_nonpos
    intro y hy
    rw [sc_inactive (Finset.mem_filter.1 hy).2]
    have := sc_nonneg (Ω := Ω) H y s
    have := index_pos H
    nlinarith
  have h2 : ∑ y ∈ Finset.univ.filter (Active Ω t H), (H.index : ℝ) * (sc Ω H y t - sc Ω H y s) ≤
      ∑ y ∈ Finset.univ.filter (Active Ω t H), (t - s) :=
    Finset.sum_le_sum fun y _ => classarea_ii hΩ H y hst
  rw [Finset.sum_const, nsmul_eq_mul] at h2
  have : (actSet Ω t H) = Finset.univ.filter (Active Ω t H) := rfl
  rw [this]
  linarith

/-- the window grows no faster than the score: `a(w(t) - w(s)) ≤ F(t) - F(s)` -/
theorem w_slope_le_F (hΩ : TargetAdmissible Ω ν) (ha : 0 < a) {s t : ℝ} (hst : s ≤ t) :
    a * (wq Ω a t - wq Ω a s) ≤ prefixMass Ω t - prefixMass Ω s := by
  have h1 := aw_eq hΩ ha t
  have h2 := aw_eq hΩ ha s
  have h3 := F_mono (Ω := Ω) (show s - a ≤ t - a by linarith)
  nlinarith

/-- **(F1-D)** in clock units: `w(t) ≤ F(t)/a ≤ D_k (t/a - 1)` for `t ≥ a`, under the familyword avoidance -/
theorem field_capD (hΩ : TargetAdmissible Ω ν) (ha : 0 < a) (hleast : ∀ g x, x ∈ Ω g → 0 < x → a ≤ x)
    {μ : Q} (hμ : ν = μ + μ) {d : ℝ}
    (hC : mkCoef M L h' = some C) (hX : IdxHyp Ω a d σ ν M L h') {k : ℕ} (hk3 : 3 ≤ k) (hk60 : k ≤ 60)
    {t : ℝ} (hat : a ≤ t) (hfam : FamAvoid Ω σ ν (k - 2) t) :
    wq Ω a t ≤ prefixMass Ω t / a ∧ prefixMass Ω t / a ≤ (C.d k : ℝ) * (t / a - 1) := by
  refine ⟨by rw [le_div_iff₀ ha, mul_comm]; exact wq_le_F hΩ ha t, ?_⟩
  obtain ⟨H, -, -, hD⟩ := rD_le hΩ hμ hC hX hk3 hk60 (ha.le.trans hat) hfam
  have hI : (0 : ℝ) < H.index := index_pos H
  have h1 := F_le_rank hleast hΩ H t
  rw [max_eq_right (by linarith)] at h1
  have e : t / a - 1 = (t - a) / a := by field_simp
  rw [e, div_le_iff₀ ha, mul_div_assoc', div_mul_cancel₀ _ ha.ne']
  have h2 : prefixMass Ω t ≤ ((cls Ω t H).card / H.index) * (t - a) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hI]; linarith
  exact h2.trans (mul_le_mul_of_nonneg_right hD (by linarith))

/-- **(F2) slope** in clock units: for `s ≤ t`,
`w(t) - w(s) ≤ D_k (t/a - s/a)` and `F(t)/a - F(s)/a ≤ D_k (t/a - s/a)`, under the familyword avoidance at `t` -/
theorem field_slope (hΩ : TargetAdmissible Ω ν) (ha : 0 < a) {μ : Q} (hμ : ν = μ + μ) {d : ℝ}
    (hC : mkCoef M L h' = some C) (hX : IdxHyp Ω a d σ ν M L h') {k : ℕ} (hk3 : 3 ≤ k) (hk60 : k ≤ 60)
    {s t : ℝ} (ht : 0 ≤ t) (hst : s ≤ t) (hfam : FamAvoid Ω σ ν (k - 2) t) :
    wq Ω a t - wq Ω a s ≤ (C.d k : ℝ) * (t / a - s / a) ∧
      prefixMass Ω t / a - prefixMass Ω s / a ≤ (C.d k : ℝ) * (t / a - s / a) := by
  obtain ⟨H, -, -, hD⟩ := rD_le hΩ hμ hC hX hk3 hk60 ht hfam
  have hI : (0 : ℝ) < H.index := index_pos H
  have h1 := score_slope hΩ H hst
  have hF : prefixMass Ω t - prefixMass Ω s ≤ (C.d k : ℝ) * (t - s) := by
    have : prefixMass Ω t - prefixMass Ω s ≤ ((cls Ω t H).card / H.index) * (t - s) := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hI]; linarith
    exact this.trans (mul_le_mul_of_nonneg_right hD (by linarith))
  have e : t / a - s / a = (t - s) / a := by ring
  have hF' : prefixMass Ω t / a - prefixMass Ω s / a ≤ (C.d k : ℝ) * (t / a - s / a) := by
    rw [e, ← sub_div, mul_div_assoc']
    exact div_le_div_of_nonneg_right hF ha.le
  refine ⟨?_, hF'⟩
  have hw := w_slope_le_F hΩ ha hst
  have : wq Ω a t - wq Ω a s ≤ (prefixMass Ω t - prefixMass Ω s) / a := by
    rw [le_div_iff₀ ha, mul_comm]; exact hw
  refine this.trans ?_
  rw [e, mul_div_assoc']
  exact div_le_div_of_nonneg_right hF ha.le

end Shortcut.W8LOW.Low

#print axioms Shortcut.W8LOW.Low.mkCoef_d3
#print axioms Shortcut.W8LOW.Low.rep_av
#print axioms Shortcut.W8LOW.Low.rD_le
#print axioms Shortcut.W8LOW.Low.F_mono
#print axioms Shortcut.W8LOW.Low.aw_eq
#print axioms Shortcut.W8LOW.Low.score_slope
#print axioms Shortcut.W8LOW.Low.w_slope_le_F
#print axioms Shortcut.W8LOW.Low.field_capD
#print axioms Shortcut.W8LOW.Low.field_slope
