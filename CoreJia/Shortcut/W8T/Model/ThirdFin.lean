module
public import Shortcut.W8T.Model.ThirdRight

@[expose] public section


/-! # No strip system exists (`prop:cj-third-large`, `ℓ > 7`): finite part `2 ≤ n ≤ 58` and tail `n ≥ 59` -/

set_option autoImplicit false

noncomputable section
open Finset

namespace Shortcut.W8T.Model
open Shortcut.W8T.R8All Shortcut.W8T.Q

theorem ev_goal (n : ℕ) (δ : ℝ) (w : ℕ → ℝ) :
    (goal n).ev (yv n δ w) = ∑ j ∈ range n, w j - 12 / 67 * δ := by
  unfold goal
  rw [Form.ev_append]
  have e1 : Form.ev ((List.range n).map fun i => (i, 1)) (yv n δ w) = ∑ j ∈ range n, w j := by
    rw [← Finset.sum_congr rfl (fun j hj => yv_lt (δ := δ) (w := w) (Finset.mem_range.1 hj))]
    unfold Form.ev
    rw [List.map_map]
    simp only [Function.comp_def, Rat.cast_one, one_mul]
    rfl
  rw [e1]
  simp only [Form.ev, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, yv_n, pp]
  push_cast; ring

theorem TS.false {n : ℕ} {δ : ℝ} {w : ℕ → ℝ} (T : TS n δ w) : False := by
  have h := third_large_finite T.n2 T.lt59 (yv n δ w) T.yv0 T.yv1 (fun a b ha hb d r => T.plain a b ha hb d r)
    (fun a b _ hb W hW => by
      rw [yv_n] at hb
      obtain ⟨h1, h2, h3, h4⟩ := legal_iff hW hb
      rcases T.word W h1 h2 h3 h4 with h | ⟨m, r, Q⟩
      · left
        unfold Ineq.Holds zRow
        simp only [ev_wordForm W h1]
        push_cast; exact h
      · exact Or.inr (Q.right T.d0 hb hW))
  rw [ev_goal] at h
  have := T.big
  unfold pp at h
  push_cast at h
  linarith

end Shortcut.W8T.Model

#print axioms Shortcut.W8T.Model.TS.false
