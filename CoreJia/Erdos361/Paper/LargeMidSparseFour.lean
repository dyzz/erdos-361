module
public import Erdos361.Paper.LargeMidSparseBase

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Erdos361.Paper.Mid
open Finset

set_option maxHeartbeats 2000000 in
/-- `n = 4`, left half. -/
theorem sparse_4a {r W : ℝ} (hb : Piece (4) (30 / 7) (2) (-2 / 5) r W) {m : ℕ} {z : ℝ} {Q : Prop}
    {l v β : ℕ → ℝ} (h : Rows (m + 1) r W Q l v β) (hW : 0 ≤ W) (hz : z * m = 1) (hm : 10 ≤ m)
    (hr : 3 < r) (hx₁ : 2/7 ≤ l 0) (hx₂ : l 0 ≤ 1 / 2) :
    ∑ i ∈ range (m + 1), (l i + v i) ≤ ((m + 1 : ℕ) : ℝ) * W := by
  obtain ⟨r1, r2, hw⟩ := id hb
  have hl0 := h.l0
  have cases : l 0 ≤ 1/3 ∨ (1/3 ≤ l 0 ∧ l 0 ≤ 3/7) ∨ 3/7 ≤ l 0 := by
    rcases le_total (l 0) (1/3) with g | g
    · exact .inl g
    · rcases le_total (l 0) (3/7) with g' | g'
      · exact .inr (.inl ⟨g, g'⟩)
      · exact .inr (.inr g')
  rcases cases with x2 | ⟨x1, x2⟩ | x1
  · have p1 := mul_nonneg (sub_nonneg.mpr r1) (sub_nonneg.mpr hx₁)
    have p2 := mul_nonneg (sub_nonneg.mpr r1) (sub_nonneg.mpr x2)
    have p3 := mul_nonneg (sub_nonneg.mpr r2) (sub_nonneg.mpr hx₁)
    have p4 := mul_nonneg (sub_nonneg.mpr r2) (sub_nonneg.mpr x2)
    refine sparse_rect hb (1/6) (4/3) (3/10) 3 (-6) 16 (-7 / 2) (-48) (21 / 2) (2/7) (1/3) h hW hz hm hr
      hx₁ x2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      ((phi_quarter (by linarith) (by linarith)).trans (by linarith))
      (by linarith) (by linarith) (by linarith) ?_
    sparse_vertices
  · refine sparse_rect hb (1/3) (3/5) (1/5) 2 (-3) 0 0 0 0 (1/3) (3/7) h hW hz hm hr
      x1 x2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      ((Num.phi_third (by linarith) (by linarith)).le.trans (by linarith))
      (by linarith) (by linarith) (by linarith) ?_
    sparse_vertices
  · refine sparse_rect hb (3/7) (1/2) (1/6) 2 (-3) 0 0 0 0 (3/7) (1/2) h hW hz hm hr
      x1 hx₂ (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      ((Num.phi_third (by linarith) (by linarith)).le.trans (by linarith))
      (by linarith) (by linarith) (by linarith) ?_
    sparse_vertices

set_option maxHeartbeats 2000000 in
/-- `n = 4`, right half. -/
theorem sparse_4b {r W : ℝ} (hb : Piece (30 / 7) (5) (0) (1 / 15) r W) {m : ℕ} {z : ℝ} {Q : Prop}
    {l v β : ℕ → ℝ} (h : Rows (m + 1) r W Q l v β) (hW : 0 ≤ W) (hz : z * m = 1) (hm : 10 ≤ m)
    (hr : 3 < r) (hx₁ : 2/7 ≤ l 0) (hx₂ : l 0 ≤ 1 / 2) :
    ∑ i ∈ range (m + 1), (l i + v i) ≤ ((m + 1 : ℕ) : ℝ) * W := by
  obtain ⟨r1, r2, hw⟩ := id hb
  have hl0 := h.l0
  have cases : l 0 ≤ 1/3 ∨ (1/3 ≤ l 0 ∧ l 0 ≤ 3/7) ∨ 3/7 ≤ l 0 := by
    rcases le_total (l 0) (1/3) with g | g
    · exact .inl g
    · rcases le_total (l 0) (3/7) with g' | g'
      · exact .inr (.inl ⟨g, g'⟩)
      · exact .inr (.inr g')
  rcases cases with x2 | ⟨x1, x2⟩ | x1
  · have p1 := mul_nonneg (sub_nonneg.mpr r1) (sub_nonneg.mpr hx₁)
    have p2 := mul_nonneg (sub_nonneg.mpr r1) (sub_nonneg.mpr x2)
    have p3 := mul_nonneg (sub_nonneg.mpr r2) (sub_nonneg.mpr hx₁)
    have p4 := mul_nonneg (sub_nonneg.mpr r2) (sub_nonneg.mpr x2)
    refine sparse_rect hb (1/6) (4/3) (3/10) 3 (-6) 7 (-7 / 5) (-21) (21 / 5) (2/7) (1/3) h hW hz hm hr
      hx₁ x2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      ((phi_quarter (by linarith) (by linarith)).trans (by linarith))
      (by linarith) (by linarith) (by linarith) ?_
    sparse_vertices
  · refine sparse_rect hb (1/3) (3/5) (1/5) 2 (-3) 0 0 0 0 (1/3) (3/7) h hW hz hm hr
      x1 x2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      ((Num.phi_third (by linarith) (by linarith)).le.trans (by linarith))
      (by linarith) (by linarith) (by linarith) ?_
    sparse_vertices
  · refine sparse_rect hb (3/7) (1/2) (1/6) 2 (-3) 0 0 0 0 (3/7) (1/2) h hW hz hm hr
      x1 hx₂ (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      ((Num.phi_third (by linarith) (by linarith)).le.trans (by linarith))
      (by linarith) (by linarith) (by linarith) ?_
    sparse_vertices

end Erdos361.Paper.Mid
end
