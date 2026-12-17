module
public import Leanify.ScalarR4.Anchor23

@[expose] public section


/-!
# ScalarR4 · LargeMin: the large-minimum theorem at 23/60

`anchor_23_60/LARGE_MINIMUM_THEOREM.md`: `a ≥ 23/120 ⟹ F(d) + T(d) ≤ 1/6` (`d = 23/60`).
Ingredients: the unit-reflection receivers (R1), (R2) (`WCtx.refl_one`), the relative word
with three clocks `d` for the period `a`, and the actual-point split beyond `b = (1-τ)/2`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1000000
noncomputable section
open MeasureTheory Set

namespace Leanify.ScalarR4
open Erdos361.W0Contract

section
variable {M : Set ℝ} {τ a : ℝ} (W : WCtx M τ a)
include W

/-- **Unit-reflection receiver.** One of source/receiver is safe; the `ℓ`-fold source image,
translated by an actual point `σ`, and the reflected receiver are disjoint. -/
theorem WCtx.refl_one {qs qr : Bool} (hq : qs = true ∨ qr = true) {sl sr rl rr σ : ℝ}
    (hσ : σ ∈ M) (hrr : rl ≤ rr) {ℓ : ℕ} (hℓ : 1 ≤ ℓ) :
    ℓ * (volume ((if qs then Jset M else M) ∩ Icc sl sr)).toReal +
      (volume ((if qr then Jset M else M) ∩ Icc rl rr)).toReal ≤
      max (ℓ * sr + σ) (1 - rl) - min (ℓ * sl + σ) (1 - rr) := by
  have hXsm : MeasurableSet (if qs then Jset M else M) := by split_ifs; exacts [W.Jm, W.Mm]
  have hXrm : MeasurableSet (if qr then Jset M else M) := by split_ifs; exacts [W.Jm, W.Mm]
  have hXsadd : ∀ u ∈ (if qs then Jset M else M), ∀ v ∈ (if qs then Jset M else M),
      u + v ∈ (if qs then Jset M else M) := by
    split_ifs
    · exact fun u hu v hv => Jset_add W.C.toMon hu hv.1
    · exact fun u hu v hv => W.C.add u hu v hv
  refine receiver_bound (hXsm.inter measurableSet_Icc) (hXrm.inter measurableSet_Icc)
    inter_subset_right inter_subset_right hrr (σ := σ) (h := 1) hℓ ?_
  intro K hKc hKS hK0
  obtain ⟨n', rfl⟩ : ∃ n', ℓ = n' + 1 := ⟨ℓ - 1, by omega⟩
  have hit := iterSum_subset hXsadd hKS n'
  apply measure_mono_null _ measure_empty
  rintro x ⟨hx1, hx2, -⟩
  have hy := (hit hx1).1
  have hxe : x = (x - σ) + σ := by ring
  rcases hq with hqs | hqr
  · rw [ite_eq_left hqs] at hy
    have hxJ : x ∈ Jset M := by rw [hxe]; exact Jset_add W.C.toMon hy hσ
    have : 1 - x ∈ M := by
      split_ifs at hx2
      · exact hx2.1
      · exact hx2
    exact hxJ.2 this
  · rw [ite_eq_left hqr] at hx2
    have hxM : x ∈ M := by
      rw [hxe]
      refine W.C.add _ ?_ _ hσ
      split_ifs at hy
      · exact hy.1
      · exact hy
    exact hx2.2 (by rw [show 1 - (1 - x) = x by ring]; exact hxM)

/-- `F(s) = |M ∩ [a,s]|`. -/
theorem WCtx.F_eq {s : ℝ} (hs : a ≤ s) : intervalMass M s = (volume (M ∩ Icc a s)).toReal := by
  have := mass_diff W W.Mm W.apos.le hs
  rw [W.F_small le_rfl] at this; linarith

/-- `T(s) = |J ∩ [τ,s]|`. -/
theorem WCtx.T_eq {s : ℝ} (hs : τ ≤ s) :
    intervalMass (Jset M) s = (volume (Jset M ∩ Icc τ s)).toReal := by
  have := mass_diff W W.Jm W.C.τpos.le hs
  rw [W.T_small le_rfl] at this; linarith

theorem WCtx.T_le_F (s : ℝ) : intervalMass (Jset M) s ≤ intervalMass M s :=
  ENNReal.toReal_mono (vol_inter_Icc_ne_top _ _)
    (measure_mono (inter_subset_inter_left _ (Jset_subset W.C.toMon)))

/-- **Large minimum.** -/
theorem WCtx.large_min (haτ : a ≤ τ) (hτd : τ < 23 / 60) (ha : 23 / 120 ≤ a)
    (hT : 0 < Tset M (23 / 60)) :
    intervalMass M (23 / 60) + Tset M (23 / 60) ≤ 1 / 6 := by
  unfold Tset at hT ⊢
  generalize hd : (23 / 60 : ℝ) = d at hτd hT ⊢
  have htf := W.T_le_F d
  have hFd := W.F_eq (s := d) (by linarith)
  have hTd := W.T_eq (s := d) (by linarith)
  -- `a ≥ 3/10`: interval capacity
  rcases le_total (3 / 10) a with h30 | h30
  · have : (volume (M ∩ Icc a d)).toReal ≤ d - a := by
      have := ENNReal.toReal_mono (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top)
        (measure_mono (μ := volume) (inter_subset_right : M ∩ Icc a d ⊆ Icc a d))
      rwa [Real.volume_Icc, ENNReal.toReal_ofReal (by linarith)] at this
    linarith
  -- `a ≤ 1/4`: the relative word `Q(d) + P(d) + P(d) ≤ a`
  rcases le_total a (1 / 4) with h14 | h14
  · have hPd : strip M a d = intervalMass M d := by
      have := W.F_split d; rw [W.F_small (x := d - a) (by linarith), zero_add] at this; linarith
    have hQd : strip (Jset M) a d = intervalMass (Jset M) d := by
      have := W.T_split d; rw [W.T_small (x := d - a) (by linarith), zero_add] at this; linarith
    have hw := W.C.Q_word_budget W.amem W.apos (z := d) (by linarith) (by linarith) [d, d]
      (by intro s hs; simp at hs; rcases hs with rfl | rfl; rw [← hd] <;> norm_num)
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at hw
    rw [hPd, hQd, max_eq_left (by linarith)] at hw
    linarith
  -- receivers (R1), (R2)
  have hR1 := W.refl_one (qs := false) (qr := true) (Or.inr rfl) (sl := a) (sr := d) (rl := τ)
    (rr := d) (σ := 0) W.C.zero (by linarith) (ℓ := 2) (by norm_num)
  have hR2 := W.refl_one (qs := true) (qr := false) (Or.inl rfl) (sl := τ) (sr := d) (rl := a)
    (rr := d) (σ := 0) W.C.zero (by linarith) (ℓ := 2) (by norm_num)
  simp only [Bool.false_eq_true, ite_false, ite_true] at hR1 hR2
  rw [← hFd, ← hTd] at hR1 hR2
  push_cast at hR1 hR2
  rw [max_eq_left (by linarith), min_eq_left (by linarith)] at hR1
  rw [max_eq_left (by linarith)] at hR2
  rcases le_total (37 / 120) τ with h37 | h37
  · rw [min_eq_right (by linarith)] at hR2
    have : 0 ≤ intervalMass (Jset M) d := intervalMass_nonneg _ _
    linarith
  rw [min_eq_left (by linarith)] at hR2
  rcases le_total (31 / 60) (a + τ) with h31 | h31
  · linarith
  -- the corner: `b = (1-τ)/2`
  set b : ℝ := (1 - τ) / 2 with hb
  have hbd : b < d := by linarith
  have hab : a ≤ b := by linarith
  have hτb : τ ≤ b := by linarith
  have hFb := W.F_eq (s := b) hab
  have hTb := W.T_eq (s := b) hτb
  have htfb := W.T_le_F b
  by_cases hgap : intervalMass M b < intervalMass M d
  · obtain ⟨x, hxM, hxb, hxd⟩ := exists_mem_of_lt M hgap
    have hR := W.refl_one (qs := false) (qr := true) (Or.inr rfl) (sl := a) (sr := b) (rl := τ)
      (rr := b) (σ := x) hxM (by linarith) (ℓ := 1) le_rfl
    simp only [Bool.false_eq_true, ite_false, ite_true, Nat.cast_one, one_mul] at hR
    rw [← hFb, ← hTb] at hR
    rw [max_eq_left (by linarith)] at hR
    have h1 : intervalMass M d ≤ intervalMass M b + (d - b) := intervalMass_lip _ hbd.le
    have h2 : intervalMass (Jset M) d ≤ intervalMass (Jset M) b + (d - b) :=
      intervalMass_lip _ hbd.le
    rcases le_total (a + x) (1 - b) with hm | hm
    · rw [min_eq_left hm] at hR; linarith
    · rw [min_eq_right hm] at hR; linarith
  · push Not at hgap
    have hFeq : intervalMass M d = intervalMass M b :=
      le_antisymm hgap (intervalMass_mono _ hbd.le)
    have hTeq : intervalMass (Jset M) d = intervalMass (Jset M) b := by
      apply le_antisymm _ (intervalMass_mono _ hbd.le)
      -- no ordinary mass in `(b,d]`, hence no safe mass
      have hsplit := mass_diff W W.Mm (by linarith : (0:ℝ) ≤ b) hbd.le
      have hsplitJ := mass_diff W W.Jm (by linarith : (0:ℝ) ≤ b) hbd.le
      have : (volume (Jset M ∩ Icc b d)).toReal ≤ (volume (M ∩ Icc b d)).toReal :=
        ENNReal.toReal_mono (ne_top_of_le_ne_top (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top)
          (measure_mono inter_subset_right))
          (measure_mono (inter_subset_inter_left _ (Jset_subset W.C.toMon)))
      linarith
    have hR := W.refl_one (qs := false) (qr := true) (Or.inr rfl) (sl := a) (sr := b) (rl := τ)
      (rr := b) (σ := 0) W.C.zero (by linarith) (ℓ := 2) (by norm_num)
    simp only [Bool.false_eq_true, ite_false, ite_true] at hR
    rw [← hFb, ← hTb] at hR
    push_cast at hR
    rw [max_eq_left (by linarith), min_eq_left (by linarith)] at hR
    rw [hFeq, hTeq]
    linarith

end

theorem a23_large_min : A23LargeMin := by
  intro M τ a W haτ hτd ha hT
  exact W.large_min haτ hτd ha hT

end Leanify.ScalarR4
