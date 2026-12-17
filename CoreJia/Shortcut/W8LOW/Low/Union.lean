module
public import Shortcut.W8LOW.Low.Rows

@[expose] public section


/-! # W8LOW: sliding bound for a union of classes of a larger subgroup

Used in lem:cj-d23-indexrank (case `ν̄ ∉ P`) and lem:cj-prefix-rank: if `W ⊆ Q/H` is a union of `K`-classes
(`H ≤ K`) and no `K`-class is half-full, then `I·Σ_{y∈W} sc_H(y;d) ≤ |W|(d/2 - a/4)`. -/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

open MeasureTheory Set

namespace Shortcut.W8LOW.Low

open Erdos361.Final

variable {Q : Type*} [Fintype Q] [AddCommGroup Q]

open scoped Classical in
/-- class sums are label sums over the preimage -/
theorem sum_classes {H : AddSubgroup Q} (W : Finset (Q ⧸ H)) (f : Q → ℝ) :
    ∑ y ∈ W, ∑ g ∈ lab H y, f g = ∑ g ∈ Finset.univ.filter (fun g : Q => (g : Q ⧸ H) ∈ W), f g := by
  classical
  rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ.filter (fun g : Q => (g : Q ⧸ H) ∈ W)) (t := W)
    (g := fun g : Q => (g : Q ⧸ H)) (fun i hi => (Finset.mem_filter.1 hi).2) f]
  apply Finset.sum_congr rfl
  intro y hy
  apply Finset.sum_congr _ (fun _ _ => rfl)
  ext g
  simp only [mem_lab, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro rfl; exact ⟨hy, rfl⟩
  · rintro ⟨_, h⟩; exact h

variable {Ω : Q → Set ℝ} {ν σ : Q} {a d : ℝ}

/-- **union slide**: `W` a union of `K`-classes, `H ≤ K`, no `K`-class half-full ⇒
`I·Σ_{y∈W} sc_H(y;d) ≤ |W|(d/2 - a/4)`. -/
theorem union_slide (C : Clock Ω ν σ a d) {H K : AddSubgroup Q} (hHK : H ≤ K) (W : Finset (Q ⧸ H))
    (hW : W.Nonempty) (hper : ∀ g g' : Q, (g : Q ⧸ H) ∈ W → -g + g' ∈ K → (g' : Q ⧸ H) ∈ W)
    (hK : ∀ k : Q ⧸ K, ¬ HalfFull Ω a d K k) :
    (H.index : ℝ) * ∑ y ∈ W, sc Ω H y d ≤ W.card * (d / 2 - a / 4) := by
  classical
  have hd : 0 ≤ d := C.ha.le.trans C.had
  set LW := Finset.univ.filter (fun g : Q => (g : Q ⧸ H) ∈ W)
  set WK : Finset (Q ⧸ K) := LW.image (fun g : Q => (g : Q ⧸ K))
  have hLW : ∀ g : Q, g ∈ LW ↔ (g : Q ⧸ K) ∈ WK := by
    intro g
    constructor
    · intro hg; exact Finset.mem_image_of_mem _ hg
    · intro hg
      obtain ⟨g0, hg0, he⟩ := Finset.mem_image.1 hg
      have : -g0 + g ∈ K := QuotientAddGroup.eq.1 he
      exact Finset.mem_filter.2 ⟨Finset.mem_univ _, hper g0 g (Finset.mem_filter.1 hg0).2 this⟩
  have hLWK : LW = Finset.univ.filter (fun g : Q => (g : Q ⧸ K) ∈ WK) := by
    ext g; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact hLW g
  -- label counts
  have hcH : (LW.card : ℝ) = W.card * Nat.card H := by
    have := sum_classes W (fun _ => (1 : ℝ))
    simp only [Finset.sum_const, nsmul_eq_mul, mul_one, card_lab] at this
    rw [← this]
  have hcK : (LW.card : ℝ) = WK.card * Nat.card K := by
    have := sum_classes WK (fun _ => (1 : ℝ))
    simp only [Finset.sum_const, nsmul_eq_mul, mul_one, card_lab] at this
    rw [hLWK, ← this]
  have hIH : (H.index : ℝ) * Nat.card H = Fintype.card Q := by
    rw [← Nat.card_eq_fintype_card, ← H.index_mul_card]; push_cast; ring
  have hIK : (K.index : ℝ) * Nat.card K = Fintype.card Q := by
    rw [← Nat.card_eq_fintype_card, ← K.index_mul_card]; push_cast; ring
  have hn := card_pos' (Q := Q)
  have hIHpos := index_pos H
  have hIKpos := index_pos K
  have hWpos : (0 : ℝ) < W.card := by exact_mod_cast hW.card_pos
  -- the strip sum
  have hstr : ∀ v, 0 < v → v ≤ d → (H.index : ℝ) * ∑ y ∈ W, str Ω a H y v ≤ W.card * (a / 2) := by
    intro v h0 hvd
    have e1 : ∑ y ∈ W, str Ω a H y v = ∑ k ∈ WK, str Ω a K k v := by
      unfold str
      rw [← Finset.sum_div, ← Finset.sum_div, sum_classes, sum_classes, ← hLWK]
    have hk : ∀ k ∈ WK, str Ω a K k v ≤ a / (2 * K.index) := by
      intro k _
      by_contra hc; push Not at hc
      exact hK k ⟨v, h0, hvd, hc⟩
    have e2 : ∑ k ∈ WK, str Ω a K k v ≤ WK.card * (a / (2 * K.index)) := by
      have := Finset.sum_le_sum hk; simpa [mul_comm] using this
    rw [e1]
    -- `I_H · |WK| / (2 I_K) = |W| / 2`
    have key : (H.index : ℝ) * (WK.card * (a / (2 * K.index))) = W.card * (a / 2) := by
      have hNK : (0 : ℝ) < Nat.card K := by exact_mod_cast Nat.card_pos
      have hNH : (0 : ℝ) < Nat.card H := by exact_mod_cast Nat.card_pos
      have hm : (H.index : ℝ) * WK.card = W.card * K.index := by
        have : (H.index : ℝ) * WK.card * Nat.card K = W.card * K.index * Nat.card K := by
          calc (H.index : ℝ) * WK.card * Nat.card K = H.index * (WK.card * Nat.card K) := by ring
            _ = H.index * (W.card * Nat.card H) := by rw [← hcK, hcH]
            _ = W.card * (H.index * Nat.card H) := by ring
            _ = W.card * (K.index * Nat.card K) := by rw [hIH, hIK]
            _ = W.card * K.index * Nat.card K := by ring
        exact mul_right_cancel₀ hNK.ne' this
      calc (H.index : ℝ) * (WK.card * (a / (2 * K.index))) = (H.index * WK.card) * a / (2 * K.index) := by
            ring
        _ = W.card * K.index * a / (2 * K.index) := by rw [hm]
        _ = W.card * (a / 2) * ((K.index : ℝ) / K.index) := by ring
        _ = W.card * (a / 2) := by rw [div_self hIKpos.ne', mul_one]
    rw [← key]
    exact mul_le_mul_of_nonneg_left e2 hIHpos.le
  -- slide for the class average
  set F : ℝ → ℝ := fun v => (H.index : ℝ) * (∑ y ∈ W, sc Ω H y v) / W.card
  have hF := classarea_iii F C.ha C.had (fun v _ => ?_) (fun v hav hvd => ?_)
  · simp only [F] at hF
    rw [div_le_iff₀ hWpos] at hF
    linarith
  · -- area
    simp only [F]
    rw [div_le_iff₀ hWpos, Finset.mul_sum]
    have : ∀ y ∈ W, (H.index : ℝ) * sc Ω H y v ≤ max 0 (v - a) :=
      fun y _ => classarea_i_a C.least H y v
    have := Finset.sum_le_sum this
    simpa [mul_comm] using this
  · -- strip
    simp only [F]
    rw [← sub_div, div_le_iff₀ hWpos, ← mul_sub, ← Finset.sum_sub_distrib]
    have : ∀ y ∈ W, sc Ω H y v - sc Ω H y (v - a) = str Ω a H y v :=
      fun y _ => sc_sub_sc C.adm C.ha.le H y v
    rw [Finset.sum_congr rfl this]
    have := hstr v (by linarith [C.ha]) hvd
    linarith

end Shortcut.W8LOW.Low

#print axioms Shortcut.W8LOW.Low.union_slide
