module
public import Erdos361.Paper.LargeMidSparseThree
public import Erdos361.Paper.LargeMidSparseFour
public import Erdos361.Paper.LargeMidSparseLate

@[expose] public section
set_option autoImplicit false
noncomputable section

namespace Erdos361.Paper
open Mid

/-- §11, sparse case: `3 < r ≤ 7`, `p ≥ 11`, `l 0 ≤ 1/2`. -/
theorem lowCount_mid_sparse : ∀ (p : ℕ) (r W : ℝ) (A : Prop) (l v β : ℕ → ℝ),
    LowRows p r W A l v β → 11 ≤ p → r ≤ 7 → l 0 ≤ 1 / 2 →
    ∑ i ∈ Finset.range p, (l i + v i) ≤ p * W := by
  intro p r W A l v β h hp hr7 hx
  obtain ⟨m, rfl⟩ : ∃ m, p = m + 1 := ⟨p - 1, by omega⟩
  have hr3 := h.lt_r
  have hr0 : 0 < r := by linarith
  have env := h.env
  have hl0 := h.l0
  have hW : 0 ≤ W := by
    have := Num.W_ge_band hr0 env 6 (by norm_num; exact hr7)
    exact le_trans (by positivity) this
  have hm : 10 ≤ m := by omega
  have hm0 : (m : ℝ) ≠ 0 := by exact_mod_cast (by omega : m ≠ 0)
  have hz : (1 / m : ℝ) * m = 1 := by field_simp
  have hh := h.toRows
  rcases le_total r 4 with h4 | h4
  · obtain ⟨a, b, c⟩ := Num.W_three hr3.le h4 env
    rcases le_total r (220 / 67) with g | g
    · exact sparse_3a ⟨hr3.le, g, by linarith⟩ hh hW hz hm hr3 (by linarith) hx
    · exact sparse_3b ⟨g, h4, by linarith⟩ hh hW hz hm hr3 (by linarith) hx
  rcases le_total r 5 with h5 | h5
  · have a := Num.W_ge_line hr0 env 4 (by norm_num) (by norm_num; exact h4) (by norm_num; exact h5)
    have b := Num.W_ge_band hr0 env 4 (by norm_num; exact h5)
    norm_num at a b
    rcases le_total r (30 / 7) with g | g
    · exact sparse_4a ⟨h4, g, by linarith⟩ hh hW hz hm hr3 (by linarith) hx
    · exact sparse_4b ⟨g, h5, by linarith⟩ hh hW hz hm hr3 (by linarith) hx
  rcases le_total r 6 with h6 | h6
  · have a := Num.W_ge_line hr0 env 5 (by norm_num) (by norm_num; exact h5) (by norm_num; exact h6)
    have b := Num.W_ge_band hr0 env 5 (by norm_num; exact h6)
    norm_num at a b
    exact sparse_5 ⟨h5, h6, by linarith⟩ hh hW hz hm hr3 (by linarith) hx
  · have a := Num.W_ge_line hr0 env 6 (by norm_num) (by norm_num; exact h6) (by norm_num; exact hr7)
    have b := Num.W_ge_band hr0 env 6 (by norm_num; exact hr7)
    norm_num at a b
    exact sparse_6 ⟨h6, hr7, by linarith⟩ hh hW hz hm hr3 (by linarith) hx

end Erdos361.Paper
end
