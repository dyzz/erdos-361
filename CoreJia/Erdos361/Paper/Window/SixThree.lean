module
public import Erdos361.Paper.Window.Rows

@[expose] public section


/-!
# §5, row 6 `(L,D,B) = (84,37,9)`, three windows

For each range of `a` the bound `G 37 ≤ 9` is a linear combination (found by linear programming) of
instances of the fields of `Win` at arguments affine in `a`; the instances are listed and `linarith`
finds the combination.  On `10 ≤ a ≤ 11` we split as the
paper does, according to whether `[14,16]` carries mass.
-/

set_option autoImplicit false
noncomputable section
namespace Erdos361.Paper.Window
variable {a : ℝ} {G : ℝ → ℝ} {T : Set ℝ}

/-- The range `37/4 ≤ a ≤ 10`. -/
private theorem six_three_a (h : Win 84 a G T) (he : G 36 ≤ 9) (h1 : 37 / 4 ≤ a) (h2 : a ≤ 10) :
    G 37 ≤ 9 := by
  by_contra hP
  have hlt : G 36 < G 37 := by linarith
  have f1 := h.mono (x := 37) (y := 4 * a) (by linarith)
  have f2 := h.win_a (x := 37 - 2 * a) (y := 47 - 3 * a) (by linarith) (by linarith) (by linarith)
  have f3 := h.win_a (x := 37 - 2 * a) (y := 47 - a) (by linarith) (by linarith) (by linarith)
  have f4 := h.win_a (x := 37 - 2 * a) (y := 47) (by linarith) (by linarith) (by linarith)
  have f5 := h.win_a (x := 2 * a) (y := 37 - a) (by linarith) (by linarith) (by linarith)
  have f6 := h.win_a (x := 2 * a) (y := 37) (by linarith) (by linarith) (by linarith)
  have f7 := h.win_a (x := 37 - a) (y := 47 - 3 * a) (by linarith) (by linarith) (by linarith)
  have f8 := h.win_a (x := 3 * a) (y := 47 - 2 * a) (by linarith) (by linarith) (by linarith)
  have f9 := h.win_a (x := 37) (y := 47 - 3 * a) (by linarith) (by linarith) (by linarith)
  have f10 := h.anchor 6 6 (u := 37 + 3 * a) (v := 37 + 3 * a) (by push_cast; linarith) (by push_cast; linarith)
  have f11 := h.dilate (x := 37 - 3 * a) (y := 47 - 4 * a) (by linarith) 2 7
  have f12 := h.refl (2 * a)
  have f13 := h.refl (3 * a)
  have f14 := h.refl (4 * a)
  have f15 := h.refl (10 - a)
  have f16 := h.refl (37 - a)
  have f17 := h.refl (37)
  have f18 := h.refl (47 - 3 * a)
  have f19 := h.refl (47 - 2 * a)
  have f20 := h.refl (47 - a)
  have f21 := h.refl (84 - 6 * a)
  have f22 := h.low (t := a) (by linarith)
  have f23 := h.low (t := 10 - a) (by linarith)
  have f24 := h.low (t := 37 - 3 * a) (by linarith)
  have f25 := h.high (t := 12 * a) (by linarith)
  have f26 := h.high (t := 74 + 6 * a) (by linarith)
  have f27 := h.high (t := 94 - a) (by linarith)
  ring_nf at *
  linarith

/-- The range `10 ≤ a ≤ 21/2`, no mass on `[14,16]`. -/
private theorem six_three_b_eq (h : Win 84 a G T) (he : G 36 ≤ 9) (h1 : 10 ≤ a) (h2 : a ≤ 21 / 2)
    (h14 : G 14 = G 16) :
    G 37 ≤ 9 := by
  by_contra hP
  have hlt : G 36 < G 37 := by linarith
  have f1 := h.mono (x := 37 - a) (y := 30) (by linarith)
  have f2 := h.lip (x := 32) (y := 54 - 2 * a) (by linarith)
  have f3 := h.lip (x := 74 - 4 * a) (y := 54 - 2 * a) (by linarith)
  have f4 := h.lip (x := 16 + 2 * a) (y := 37) (by linarith)
  have f5 := h.win_a (x := 14) (y := 16 + a) (by linarith) (by linarith) (by linarith)
  have f6 := h.win_a (x := 14) (y := 16 + 2 * a) (by linarith) (by linarith) (by linarith)
  have f7 := h.win_a (x := 37 - 2 * a) (y := 37 - a) (by linarith) (by linarith) (by linarith)
  have f8 := h.win_a (x := 37 - 2 * a) (y := 37) (by linarith) (by linarith) (by linarith)
  have f9 := h.win_a (x := 10 + a) (y := 37) (by linarith) (by linarith) (by linarith)
  have f10 := h.win_a (x := 37 - a) (y := 37 - a) (by linarith) (by linarith) (by linarith)
  have f11 := h.win_a (x := 37 - a) (y := 37) (by linarith) (by linarith) (by linarith)
  have f12 := h.dilate (x := 16) (y := 37 - 2 * a) (by linarith) 2 0
  have f13 := h.refl (10 + a)
  have f14 := h.refl (10 + 2 * a)
  have f15 := h.refl (10 + 3 * a)
  have f16 := h.refl (37 - a)
  have f17 := h.refl (37)
  have f18 := h.refl (54 - 2 * a)
  have f19 := h.low (t := 10) (by linarith)
  have f20 := h.low (t := 14 - a) (by linarith)
  have f21 := h.low (t := 37 - 3 * a) (by linarith)
  ring_nf at *
  linarith

/-- The range `10 ≤ a ≤ 21/2`, mass on `[14,16]`. -/
private theorem six_three_b_lt (h : Win 84 a G T) (he : G 36 ≤ 9) (h1 : 10 ≤ a) (h2 : a ≤ 21 / 2)
    (h14 : G 14 < G 16) :
    G 37 ≤ 9 := by
  by_contra hP
  have hlt : G 36 < G 37 := by linarith
  have f1 := h.mono (x := 10 + 2 * a) (y := 3 * a) (by linarith)
  have f2 := h.win_a (x := 14) (y := 60) (by linarith) (by linarith) (by linarith)
  have f3 := h.win_a (x := 16) (y := 36) (by linarith) (by linarith) (by linarith)
  have f4 := h.win_a (x := 37 - 2 * a) (y := 37 - 2 * a) (by linarith) (by linarith) (by linarith)
  have f5 := h.win_a (x := 37 - 2 * a) (y := 37 - a) (by linarith) (by linarith) (by linarith)
  have f6 := h.win_a (x := 37 - 2 * a) (y := 37) (by linarith) (by linarith) (by linarith)
  have f7 := h.win_a (x := 10 + a) (y := 37) (by linarith) (by linarith) (by linarith)
  have f8 := h.win_a (x := 37 - a) (y := 37 - a) (by linarith) (by linarith) (by linarith)
  have f9 := h.win_a (x := 37 - a) (y := 37) (by linarith) (by linarith) (by linarith)
  have f10 := h.win_k (k := 2) (by norm_num) (by push_cast; linarith) (x := 10 + 2 * a) (y := 74 - 3 * a) (by linarith) (by linarith) (by push_cast; linarith)
  have f11 := h.dilate (x := 12) (y := 37 - 2 * a) (by linarith) 2 0
  have f12 := h.dilate (x := 16) (y := 37 - 2 * a) (by linarith) 2 0
  have f13 := h.dilate (x := 24) (y := 37 - a) (by linarith) 2 0
  have f14 := h.dilate (x := 36) (y := 37) (by linarith) 2 0
  have f15 := h.slice (u := 10 + a) (v := 36 - a) (h.time_ex (by norm_num) h14) ⟨_, h.time_mul 2, (by push_cast; linarith), (by push_cast; linarith)⟩
  have f16 := h.refl (a)
  have f17 := h.refl (3 * a)
  have f18 := h.refl (10)
  have f19 := h.refl (10 + a)
  have f20 := h.refl (10 + 2 * a)
  have f21 := h.refl (10 + 3 * a)
  have f22 := h.refl (12)
  have f23 := h.refl (24)
  have f24 := h.refl (24 + a)
  have f25 := h.refl (32)
  have f26 := h.refl (36)
  have f27 := h.refl (37 - a)
  have f28 := h.refl (37)
  have f29 := h.low (t := a) (by linarith)
  have f30 := h.low (t := 10) (by linarith)
  have f31 := h.low (t := 14 - a) (by linarith)
  have f32 := h.low (t := 16 - a) (by linarith)
  have f33 := h.low (t := 37 - 3 * a) (by linarith)
  ring_nf at *
  linarith

/-- The range `21/2 ≤ a ≤ 11`, no mass on `[14,16]`. -/
private theorem six_three_c_eq (h : Win 84 a G T) (he : G 36 ≤ 9) (h1 : 21 / 2 ≤ a) (h2 : a ≤ 11)
    (h14 : G 14 = G 16) :
    G 37 ≤ 9 := by
  by_contra hP
  have hlt : G 36 < G 37 := by linarith
  have f1 := h.mono (x := 14) (y := 47 - 3 * a) (by linarith)
  have f2 := h.mono (x := 37) (y := 48 - a) (by linarith)
  have f3 := h.mono (x := 37) (y := 16 + 2 * a) (by linarith)
  have f4 := h.mono (x := 28 + a) (y := 52 - a) (by linarith)
  have f5 := h.win_a (x := 28 - a) (y := 28 + a) (by linarith) (by linarith) (by linarith)
  have f6 := h.win_a (x := 16 + a) (y := 16 + a) (by linarith) (by linarith) (by linarith)
  have f7 := h.win_a (x := 16 + a) (y := 52 - 2 * a) (by linarith) (by linarith) (by linarith)
  have f8 := h.win_a (x := 28) (y := 28) (by linarith) (by linarith) (by linarith)
  have f9 := h.win_a (x := 16 + 2 * a) (y := 52 - 3 * a) (by linarith) (by linarith) (by linarith)
  have f10 := h.anchor 1 2 (u := 24 - a) (v := 28) (by push_cast; linarith) (by push_cast; linarith)
  have f11 := h.anchor 1 1 (u := 14) (v := 14) (by push_cast; linarith) (by push_cast; linarith)
  have f12 := h.dilate (x := 24 - a) (y := 14) (by linarith) 2 1
  have f13 := h.dilate (x := 16) (y := 28 - a) (by linarith) 3 0
  have f14 := h.slice (u := a) (v := 47 - 3 * a) (h.time_ex (by norm_num) hlt) ⟨_, h.time_mul 1, (by push_cast; linarith), (by push_cast; linarith)⟩
  have f15 := h.refl (3 * a)
  have f16 := h.refl (16 + a)
  have f17 := h.refl (16 + 2 * a)
  have f18 := h.refl (28)
  have f19 := h.refl (28 + a)
  have f20 := h.refl (36)
  have f21 := h.refl (48 - a)
  have f22 := h.refl (52 - 2 * a)
  have f23 := h.refl (52 - a)
  have f24 := h.low (t := a) (by linarith)
  have f25 := h.low (t := 28 - 2 * a) (by linarith)
  have f26 := h.low (t := 52 - 4 * a) (by linarith)
  ring_nf at *
  linarith

/-- The range `21/2 ≤ a ≤ 11`, mass on `[14,16]`. -/
private theorem six_three_c_lt (h : Win 84 a G T) (he : G 36 ≤ 9) (h1 : 21 / 2 ≤ a) (h2 : a ≤ 11)
    (h14 : G 14 < G 16) :
    G 37 ≤ 9 := by
  by_contra hP
  have hlt : G 36 < G 37 := by linarith
  have f1 := h.mono (x := 14) (y := 16) (by linarith)
  have f2 := h.mono (x := 10 + a) (y := 2 * a) (by linarith)
  have f3 := h.mono (x := 37 - a) (y := 48 - 2 * a) (by linarith)
  have f4 := h.lip (x := 74 - 4 * a) (y := 32) (by linarith)
  have f5 := h.mono (x := 37) (y := 70 - 3 * a) (by linarith)
  have f6 := h.win_a (x := 37 - 2 * a) (y := 37 - a) (by linarith) (by linarith) (by linarith)
  have f7 := h.win_a (x := 37 - 2 * a) (y := 37) (by linarith) (by linarith) (by linarith)
  have f8 := h.win_a (x := 10 + a) (y := 37) (by linarith) (by linarith) (by linarith)
  have f9 := h.win_a (x := 37 - a) (y := 37 - a) (by linarith) (by linarith) (by linarith)
  have f10 := h.win_a (x := 37 - a) (y := 47 - a) (by linarith) (by linarith) (by linarith)
  have f11 := h.win_a (x := 37 - a) (y := 37) (by linarith) (by linarith) (by linarith)
  have f12 := h.wmono_a (x := 47) (y := 37 + a) (by linarith)
  have f13 := h.anchor 1 1 (u := 37 - 2 * a) (v := 37 - 2 * a) (by push_cast; linarith) (by push_cast; linarith)
  have f14 := h.slice (u := 3 * a) (v := 36) (h.time_ex (by norm_num) h14) ⟨_, h.time_mul 3, (by push_cast; linarith), (by push_cast; linarith)⟩
  have f15 := h.slice (u := 2 * a) (v := 47 - 2 * a) (h.time_ex (by norm_num) hlt) ⟨_, h.time_mul 2, (by push_cast; linarith), (by push_cast; linarith)⟩
  have f16 := h.refl (2 * a)
  have f17 := h.refl (3 * a)
  have f18 := h.refl (10 + a)
  have f19 := h.refl (10 + 2 * a)
  have f20 := h.refl (32)
  have f21 := h.refl (37 - a)
  have f22 := h.refl (37)
  have f23 := h.refl (47 - a)
  have f24 := h.refl (48 - 2 * a)
  have f25 := h.refl (70 - 3 * a)
  have f26 := h.low (t := a) (by linarith)
  have f27 := h.low (t := 10) (by linarith)
  have f28 := h.low (t := 37 - 3 * a) (by linarith)
  ring_nf at *
  linarith

/-- The range `11 ≤ a ≤ 37/3`. -/
private theorem six_three_d (h : Win 84 a G T) (he : G 36 ≤ 9) (h1 : 11 ≤ a) (h2 : a ≤ 37 / 3) :
    G 37 ≤ 9 := by
  by_contra hP
  have hlt : G 36 < G 37 := by linarith
  have f1 := h.lip (x := 48 - 2 * a) (y := 37 - a) (by linarith)
  have f2 := h.win_a (x := 37 - 2 * a) (y := 37 - a) (by linarith) (by linarith) (by linarith)
  have f3 := h.win_a (x := 37 - 2 * a) (y := 37) (by linarith) (by linarith) (by linarith)
  have f4 := h.win_a (x := 10 + a) (y := 37) (by linarith) (by linarith) (by linarith)
  have f5 := h.win_a (x := 37 - a) (y := 37 - a) (by linarith) (by linarith) (by linarith)
  have f6 := h.win_a (x := 37 - a) (y := 37) (by linarith) (by linarith) (by linarith)
  have f7 := h.anchor 1 1 (u := 37 - 2 * a) (v := 37 - 2 * a) (by push_cast; linarith) (by push_cast; linarith)
  have f8 := h.slice (u := 2 * a) (v := 37 - a) (h.time_ex (by norm_num) hlt) ⟨_, h.time_mul 2, (by push_cast; linarith), (by push_cast; linarith)⟩
  have f9 := h.refl (10 + a)
  have f10 := h.refl (10 + 2 * a)
  have f11 := h.refl (37 - a)
  have f12 := h.refl (37)
  have f13 := h.refl (48 - 2 * a)
  have f14 := h.low (t := a) (by linarith)
  have f15 := h.low (t := 10) (by linarith)
  have f16 := h.low (t := 37 - 3 * a) (by linarith)
  ring_nf at *
  linarith

/-- Row 6 with three windows. -/
theorem six_three : Row 84 37 36 9 3 := by
  intro a G T h _ he h1 h2
  push_cast at h1 h2
  have h14 := (h.mono (by norm_num : (14 : ℝ) ≤ 16)).eq_or_lt
  rcases le_total a 10 with c | c
  · exact six_three_a h he (by linarith) c
  rcases le_total a (21 / 2) with c' | c'
  · exact h14.elim (six_three_b_eq h he c c') (six_three_b_lt h he c c')
  rcases le_total a 11 with c | c
  · exact h14.elim (six_three_c_eq h he c' c) (six_three_c_lt h he c' c)
  · exact six_three_d h he c (by linarith)

end Erdos361.Paper.Window
end
