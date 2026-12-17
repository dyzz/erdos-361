module
public import Erdos361.Paper.LargeMidSparseBase

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Erdos361.Paper.Mid
open Finset

set_option maxHeartbeats 2000000 in
/-- `n = 3`, left half. -/
theorem sparse_3a {r W : ℝ} (hb : Piece (3) (220 / 67) (2) (-1 / 2) r W) {m : ℕ} {z : ℝ} {Q : Prop}
    {l v β : ℕ → ℝ} (h : Rows (m + 1) r W Q l v β) (hW : 0 ≤ W) (hz : z * m = 1) (hm : 10 ≤ m)
    (hr : 3 < r) (hx₁ : 8/23 ≤ l 0) (hx₂ : l 0 ≤ 1 / 2) :
    ∑ i ∈ range (m + 1), (l i + v i) ≤ ((m + 1 : ℕ) : ℝ) * W := by
  obtain ⟨r1, r2, hw⟩ := id hb
  have hl0 := h.l0
  have cases : l 0 ≤ 3/8 ∨ (3/8 ≤ l 0 ∧ l 0 ≤ 3/7) ∨ 3/7 ≤ l 0 := by
    rcases le_total (l 0) (3/8) with g | g
    · exact .inl g
    · rcases le_total (l 0) (3/7) with g' | g'
      · exact .inr (.inl ⟨g, g'⟩)
      · exact .inr (.inr g')
  rcases cases with x2 | ⟨x1, x2⟩ | x1
  · have p1 := mul_nonneg (sub_nonneg.mpr r1) (sub_nonneg.mpr hx₁)
    have p2 := mul_nonneg (sub_nonneg.mpr r1) (sub_nonneg.mpr x2)
    have p3 := mul_nonneg (sub_nonneg.mpr r2) (sub_nonneg.mpr hx₁)
    have p4 := mul_nonneg (sub_nonneg.mpr r2) (sub_nonneg.mpr x2)
    refine sparse_rect hb (1/8) (3/2) (3/7) 2 (-3) 3 (-1 / 2) (-3) 0 (8/23) (3/8) h hW hz hm hr
      hx₁ x2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      ((Num.phi_third (by linarith) (by linarith)).le.trans (by linarith))
      (by linarith) (by linarith) (by linarith) ?_
    sparse_vertices
  · have p1 := mul_nonneg (sub_nonneg.mpr r1) (sub_nonneg.mpr x1)
    have p2 := mul_nonneg (sub_nonneg.mpr r1) (sub_nonneg.mpr x2)
    have p3 := mul_nonneg (sub_nonneg.mpr r2) (sub_nonneg.mpr x1)
    have p4 := mul_nonneg (sub_nonneg.mpr r2) (sub_nonneg.mpr x2)
    refine sparse_rect hb (2/7) (6/5) (2/5) 2 (-3) 3 (-1 / 2) (-3) 0 (3/8) (3/7) h hW hz hm hr
      x1 x2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      ((Num.phi_third (by linarith) (by linarith)).le.trans (by linarith))
      (by linarith) (by linarith) (by linarith) ?_
    sparse_vertices
  · have p1 := mul_nonneg (sub_nonneg.mpr r1) (sub_nonneg.mpr x1)
    have p2 := mul_nonneg (sub_nonneg.mpr r1) (sub_nonneg.mpr hx₂)
    have p3 := mul_nonneg (sub_nonneg.mpr r2) (sub_nonneg.mpr x1)
    have p4 := mul_nonneg (sub_nonneg.mpr r2) (sub_nonneg.mpr hx₂)
    refine sparse_rect hb (3/7) (1/2) (1/6) 2 (-3) 12 (-7 / 2) (-24) 7 (3/7) (1/2) h hW hz hm hr
      x1 hx₂ (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      ((Num.phi_third (by linarith) (by linarith)).le.trans (by linarith))
      (by linarith) (by linarith) (by linarith) ?_
    sparse_vertices

set_option maxHeartbeats 2000000 in
/-- `n = 3`, right half. -/
theorem sparse_3b {r W : ℝ} (hb : Piece (220 / 67) (4) (28 / 69) (-1 / 69) r W) {m : ℕ} {z : ℝ} {Q : Prop}
    {l v β : ℕ → ℝ} (h : Rows (m + 1) r W Q l v β) (hW : 0 ≤ W) (hz : z * m = 1) (hm : 10 ≤ m)
    (hr : 3 < r) (hx₁ : 8/23 ≤ l 0) (hx₂ : l 0 ≤ 1 / 2) :
    ∑ i ∈ range (m + 1), (l i + v i) ≤ ((m + 1 : ℕ) : ℝ) * W := by
  obtain ⟨r1, r2, hw⟩ := id hb
  have hl0 := h.l0
  have cases : l 0 ≤ 3/8 ∨ (3/8 ≤ l 0 ∧ l 0 ≤ 3/7) ∨ 3/7 ≤ l 0 := by
    rcases le_total (l 0) (3/8) with g | g
    · exact .inl g
    · rcases le_total (l 0) (3/7) with g' | g'
      · exact .inr (.inl ⟨g, g'⟩)
      · exact .inr (.inr g')
  rcases cases with x2 | ⟨x1, x2⟩ | x1
  · have p1 := mul_nonneg (sub_nonneg.mpr r1) (sub_nonneg.mpr hx₁)
    have p2 := mul_nonneg (sub_nonneg.mpr r1) (sub_nonneg.mpr x2)
    have p3 := mul_nonneg (sub_nonneg.mpr r2) (sub_nonneg.mpr hx₁)
    have p4 := mul_nonneg (sub_nonneg.mpr r2) (sub_nonneg.mpr x2)
    refine sparse_rect hb (1/8) (3/2) (3/7) 2 (-3) (364 / 48) (-91 / 48) (-804 / 48) (201 / 48) (8/23) (3/8) h hW hz hm hr
      hx₁ x2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      ((Num.phi_third (by linarith) (by linarith)).le.trans (by linarith))
      (by linarith) (by linarith) (by linarith) ?_
    sparse_vertices
  · have p1 := mul_nonneg (sub_nonneg.mpr r1) (sub_nonneg.mpr x1)
    have p2 := mul_nonneg (sub_nonneg.mpr r1) (sub_nonneg.mpr x2)
    have p3 := mul_nonneg (sub_nonneg.mpr r2) (sub_nonneg.mpr x1)
    have p4 := mul_nonneg (sub_nonneg.mpr r2) (sub_nonneg.mpr x2)
    refine sparse_rect hb (2/7) (6/5) (2/5) 2 (-3) (364 / 48) (-91 / 48) (-804 / 48) (201 / 48) (3/8) (3/7) h hW hz hm hr
      x1 x2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      ((Num.phi_third (by linarith) (by linarith)).le.trans (by linarith))
      (by linarith) (by linarith) (by linarith) ?_
    sparse_vertices
  · have p1 := mul_nonneg (sub_nonneg.mpr r1) (sub_nonneg.mpr x1)
    have p2 := mul_nonneg (sub_nonneg.mpr r1) (sub_nonneg.mpr hx₂)
    have p3 := mul_nonneg (sub_nonneg.mpr r2) (sub_nonneg.mpr x1)
    have p4 := mul_nonneg (sub_nonneg.mpr r2) (sub_nonneg.mpr hx₂)
    refine sparse_rect hb (3/7) (1/2) (1/6) 2 (-3) (68 / 24) (-17 / 24) (-136 / 24) (34 / 24) (3/7) (1/2) h hW hz hm hr
      x1 hx₂ (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      ((Num.phi_third (by linarith) (by linarith)).le.trans (by linarith))
      (by linarith) (by linarith) (by linarith) ?_
    sparse_vertices

end Erdos361.Paper.Mid
end
