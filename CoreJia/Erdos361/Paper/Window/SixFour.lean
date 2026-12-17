module
public import Erdos361.Paper.Window.Rows

@[expose] public section


/-!
# §5, row 6 `(L,D,B) = (84,37,9)`, four windows

For each range of `a` the bound `G 37 ≤ 9` is a linear combination (found by linear programming) of
instances of the fields of `Win` at arguments affine in `a`; the instances are listed and `linarith`
finds the combination.
-/

set_option autoImplicit false
noncomputable section
namespace Erdos361.Paper.Window
variable {a : ℝ} {G : ℝ → ℝ} {T : Set ℝ}

/-- The range `37/5 ≤ a ≤ 41/5`. -/
private theorem six_four_a (h : Win 84 a G T) (he : G 36 ≤ 9) (h1 : 37 / 5 ≤ a) (h2 : a ≤ 41 / 5) :
    G 37 ≤ 9 := by
  by_contra hP
  have hlt : G 36 < G 37 := by linarith
  have f1 := h.mono (x := 47 - 4 * a) (y := 74 - 7 * a) (by linarith)
  have f2 := h.lip (x := 20 + 2 * a) (y := 37) (by linarith)
  have f3 := h.mono (x := 37) (y := 5 * a) (by linarith)
  have f4 := h.win_a (x := 37 - 3 * a) (y := 37 - 3 * a) (by linarith) (by linarith) (by linarith)
  have f5 := h.win_a (x := 37 - 3 * a) (y := 37 - 2 * a) (by linarith) (by linarith) (by linarith)
  have f6 := h.win_a (x := 37 - 3 * a) (y := 47 - 3 * a) (by linarith) (by linarith) (by linarith)
  have f7 := h.win_a (x := 37 - 3 * a) (y := 37 - a) (by linarith) (by linarith) (by linarith)
  have f8 := h.win_a (x := 37 - 3 * a) (y := 47 - a) (by linarith) (by linarith) (by linarith)
  have f9 := h.win_a (x := 2 * a) (y := 37 - a) (by linarith) (by linarith) (by linarith)
  have f10 := h.win_a (x := 2 * a) (y := 37) (by linarith) (by linarith) (by linarith)
  have f11 := h.win_a (x := 10 + a) (y := 37) (by linarith) (by linarith) (by linarith)
  have f12 := h.win_a (x := 37 - 2 * a) (y := 47 - 3 * a) (by linarith) (by linarith) (by linarith)
  have f13 := h.win_a (x := 37 - 2 * a) (y := 37 - a) (by linarith) (by linarith) (by linarith)
  have f14 := h.win_a (x := 37 - 2 * a) (y := 47 - 2 * a) (by linarith) (by linarith) (by linarith)
  have f15 := h.win_a (x := 37 - 2 * a) (y := 37) (by linarith) (by linarith) (by linarith)
  have f16 := h.win_a (x := 37 - 2 * a) (y := 47) (by linarith) (by linarith) (by linarith)
  have f17 := h.win_a (x := 10 + 2 * a) (y := 37 - a) (by linarith) (by linarith) (by linarith)
  have f18 := h.win_a (x := 37 - a) (y := 47 - 3 * a) (by linarith) (by linarith) (by linarith)
  have f19 := h.win_a (x := 37 - a) (y := 47 - 2 * a) (by linarith) (by linarith) (by linarith)
  have f20 := h.anchor 1 2 (u := 10) (v := 74 - 7 * a) (by push_cast; linarith) (by push_cast; linarith)
  have f21 := h.anchor 1 4 (u := 10) (v := 74 - 5 * a) (by push_cast; linarith) (by push_cast; linarith)
  have f22 := h.anchor 1 6 (u := 10) (v := 74 - 3 * a) (by push_cast; linarith) (by push_cast; linarith)
  have f23 := h.dilate (x := 10 + a) (y := 37 - 2 * a) (by linarith) 2 0
  have f24 := h.refl (2 * a)
  have f25 := h.refl (3 * a)
  have f26 := h.refl (4 * a)
  have f27 := h.refl (5 * a)
  have f28 := h.refl (10 + 2 * a)
  have f29 := h.refl (10 + 3 * a)
  have f30 := h.refl (10 + 4 * a)
  have f31 := h.refl (37 - a)
  have f32 := h.refl (37)
  have f33 := h.refl (47 - 2 * a)
  have f34 := h.refl (47 - a)
  have f35 := h.refl (84 - 7 * a)
  have f36 := h.refl (84 - 6 * a)
  have f37 := h.low (t := a) (by linarith)
  have f38 := h.low (t := 37 - 4 * a) (by linarith)
  ring_nf at *
  linarith

/-- The range `41/5 ≤ a ≤ 42/5`. -/
private theorem six_four_b (h : Win 84 a G T) (he : G 36 ≤ 9) (h1 : 41 / 5 ≤ a) (h2 : a ≤ 42 / 5) :
    G 37 ≤ 9 := by
  by_contra hP
  have hlt : G 36 < G 37 := by linarith
  have f1 := h.mono (x := 20) (y := 12 + a) (by linarith)
  have f2 := h.lip (x := 84 - 6 * a) (y := 37) (by linarith)
  have f3 := h.lip (x := 20 + 2 * a) (y := 37) (by linarith)
  have f4 := h.mono (x := 24 + 2 * a) (y := 5 * a) (by linarith)
  have f5 := h.win_a (x := 37 - 3 * a) (y := 47 - 3 * a) (by linarith) (by linarith) (by linarith)
  have f6 := h.win_a (x := 37 - 3 * a) (y := 47 - a) (by linarith) (by linarith) (by linarith)
  have f7 := h.win_a (x := 2 * a) (y := 37 - a) (by linarith) (by linarith) (by linarith)
  have f8 := h.win_a (x := 10 + a) (y := 37) (by linarith) (by linarith) (by linarith)
  have f9 := h.win_a (x := 37 - 2 * a) (y := 47 - 4 * a) (by linarith) (by linarith) (by linarith)
  have f10 := h.win_a (x := 37 - 2 * a) (y := 47 - 3 * a) (by linarith) (by linarith) (by linarith)
  have f11 := h.win_a (x := 37 - 2 * a) (y := 37 - a) (by linarith) (by linarith) (by linarith)
  have f12 := h.win_a (x := 37 - 2 * a) (y := 47 - a) (by linarith) (by linarith) (by linarith)
  have f13 := h.win_a (x := 37 - 2 * a) (y := 47) (by linarith) (by linarith) (by linarith)
  have f14 := h.win_a (x := 3 * a) (y := 37 - a) (by linarith) (by linarith) (by linarith)
  have f15 := h.win_a (x := 37 - a) (y := 47 - 4 * a) (by linarith) (by linarith) (by linarith)
  have f16 := h.win_a (x := 37 - a) (y := 47 - 3 * a) (by linarith) (by linarith) (by linarith)
  have f17 := h.win_a (x := 37 - a) (y := 37 - a) (by linarith) (by linarith) (by linarith)
  have f18 := h.win_a (x := 37 - a) (y := 47 - 2 * a) (by linarith) (by linarith) (by linarith)
  have f19 := h.wmono (h.time_mul 4) (x := 74 - 2 * a) (y := 10 + 6 * a) (by linarith)
  have f20 := h.anchor 1 1 (u := 10) (v := 10) (by push_cast; linarith) (by push_cast; linarith)
  have f21 := h.anchor 1 1 (u := 37 - 3 * a) (v := 47 - 4 * a) (by push_cast; linarith) (by push_cast; linarith)
  have f22 := h.anchor 5 7 (u := 10 + 4 * a) (v := 10 + 6 * a) (by push_cast; linarith) (by push_cast; linarith)
  have f23 := h.dilate (x := 10 + a) (y := 12 + a) (by linarith) 2 0
  have f24 := h.dilate (x := 10 + a) (y := 37 - 2 * a) (by linarith) 2 0
  have f25 := (h.center (c := 28) (b := 84 - 7 * a) (d := 37 - a) (h.time_mul 0) (n := 3) (by norm_num) (by push_cast; ring) (by linarith)).trans
    (max_le le_rfl (by linarith))
  have f26 := h.refl (2 * a)
  have f27 := h.refl (3 * a)
  have f28 := h.refl (4 * a)
  have f29 := h.refl (5 * a)
  have f30 := h.refl (10 + 2 * a)
  have f31 := h.refl (10 + 3 * a)
  have f32 := h.refl (37 - a)
  have f33 := h.refl (37)
  have f34 := h.refl (47 - 2 * a)
  have f35 := h.refl (47 - a)
  have f36 := h.refl (74 - 6 * a)
  have f37 := h.refl (74 - 4 * a)
  have f38 := h.refl (84 - 7 * a)
  have f39 := h.low (t := a) (by linarith)
  have f40 := h.low (t := 37 - 4 * a) (by linarith)
  have f41 := h.low (t := 47 - 5 * a) (by linarith)
  have f42 := h.high (t := 12 * a) (by linarith)
  have f43 := h.high (t := 20 + 10 * a) (by linarith)
  ring_nf at *
  linarith

/-- The range `42/5 ≤ a ≤ 17/2`. -/
private theorem six_four_c (h : Win 84 a G T) (he : G 36 ≤ 9) (h1 : 42 / 5 ≤ a) (h2 : a ≤ 17 / 2) :
    G 37 ≤ 9 := by
  by_contra hP
  have hlt : G 36 < G 37 := by linarith
  have f1 := h.mono (x := 20) (y := 37 - 2 * a) (by linarith)
  have f2 := h.mono (x := 30) (y := 47 - 2 * a) (by linarith)
  have f3 := h.lip (x := 20 + 2 * a) (y := 37) (by linarith)
  have f4 := h.win_a (x := 10) (y := 37 - a) (by linarith) (by linarith) (by linarith)
  have f5 := h.win_a (x := 37 - 3 * a) (y := 47 - 3 * a) (by linarith) (by linarith) (by linarith)
  have f6 := h.win_a (x := 37 - 3 * a) (y := 47) (by linarith) (by linarith) (by linarith)
  have f7 := h.win_a (x := 2 * a) (y := 37 - a) (by linarith) (by linarith) (by linarith)
  have f8 := h.win_a (x := 10 + a) (y := 37) (by linarith) (by linarith) (by linarith)
  have f9 := h.win_a (x := 37 - 2 * a) (y := 47 - 4 * a) (by linarith) (by linarith) (by linarith)
  have f10 := h.win_a (x := 37 - 2 * a) (y := 47 - 3 * a) (by linarith) (by linarith) (by linarith)
  have f11 := h.win_a (x := 37 - 2 * a) (y := 47) (by linarith) (by linarith) (by linarith)
  have f12 := h.win_a (x := 3 * a) (y := 37 - a) (by linarith) (by linarith) (by linarith)
  have f13 := h.win_a (x := 37 - a) (y := 47 - 4 * a) (by linarith) (by linarith) (by linarith)
  have f14 := h.win_a (x := 37 - a) (y := 47 - 3 * a) (by linarith) (by linarith) (by linarith)
  have f15 := h.win_a (x := 37 - a) (y := 47 - 2 * a) (by linarith) (by linarith) (by linarith)
  have f16 := h.anchor 1 1 (u := 10) (v := 10) (by push_cast; linarith) (by push_cast; linarith)
  have f17 := h.anchor 1 4 (u := 10) (v := 74 - 4 * a) (by push_cast; linarith) (by push_cast; linarith)
  have f18 := h.anchor 1 1 (u := 37 - 3 * a) (v := 47 - 4 * a) (by push_cast; linarith) (by push_cast; linarith)
  have f19 := h.dilate (x := a) (y := 10) (by linarith) 3 0
  have f20 := h.dilate (x := 10 + a) (y := 37 - 2 * a) (by linarith) 2 0
  have f21 := h.refl (2 * a)
  have f22 := h.refl (3 * a)
  have f23 := h.refl (4 * a)
  have f24 := h.refl (37 - a)
  have f25 := h.refl (37)
  have f26 := h.refl (47 - 2 * a)
  have f27 := h.refl (47 - a)
  have f28 := h.refl (84 - 5 * a)
  have f29 := h.low (t := a) (by linarith)
  have f30 := h.low (t := 10 - a) (by linarith)
  have f31 := h.low (t := 37 - 4 * a) (by linarith)
  have f32 := h.low (t := 47 - 5 * a) (by linarith)
  ring_nf at *
  linarith

/-- The range `17/2 ≤ a ≤ 37/4`. -/
private theorem six_four_d (h : Win 84 a G T) (he : G 36 ≤ 9) (h1 : 17 / 2 ≤ a) (h2 : a ≤ 37 / 4) :
    G 37 ≤ 9 := by
  by_contra hP
  have hlt : G 36 < G 37 := by linarith
  have f1 := h.mono (x := 37 - 2 * a) (y := 12 + a) (by linarith)
  have f2 := h.mono (x := 20) (y := 12 + a) (by linarith)
  have f3 := h.mono (x := 37) (y := 20 + 2 * a) (by linarith)
  have f4 := h.lip (x := 84 - 5 * a) (y := 16 + 3 * a) (by linarith)
  have f5 := h.lip (x := 68 - 3 * a) (y := 60 - 2 * a) (by linarith)
  have f6 := h.win_a (x := 37 - 3 * a) (y := 47 - 3 * a) (by linarith) (by linarith) (by linarith)
  have f7 := h.win_a (x := 37 - 3 * a) (y := 47) (by linarith) (by linarith) (by linarith)
  have f8 := h.win_a (x := 2 * a) (y := 37 - a) (by linarith) (by linarith) (by linarith)
  have f9 := h.win_a (x := 2 * a) (y := 37) (by linarith) (by linarith) (by linarith)
  have f10 := h.win_a (x := 10 + a) (y := 37) (by linarith) (by linarith) (by linarith)
  have f11 := h.win_a (x := 37 - 2 * a) (y := 47 - 4 * a) (by linarith) (by linarith) (by linarith)
  have f12 := h.win_a (x := 37 - 2 * a) (y := 47 - 2 * a) (by linarith) (by linarith) (by linarith)
  have f13 := h.win_a (x := 37 - 2 * a) (y := 47) (by linarith) (by linarith) (by linarith)
  have f14 := h.win_a (x := 3 * a) (y := 37 - a) (by linarith) (by linarith) (by linarith)
  have f15 := h.win_a (x := 3 * a) (y := 47 - 2 * a) (by linarith) (by linarith) (by linarith)
  have f16 := h.win_a (x := 4 * a) (y := 47 - 3 * a) (by linarith) (by linarith) (by linarith)
  have f17 := h.anchor 1 1 (u := 10) (v := 10) (by push_cast; linarith) (by push_cast; linarith)
  have f18 := h.anchor 1 1 (u := 37 - 3 * a) (v := 47 - 4 * a) (by push_cast; linarith) (by push_cast; linarith)
  have f19 := h.anchor 1 3 (u := 37 - 3 * a) (v := 47 - 2 * a) (by push_cast; linarith) (by push_cast; linarith)
  have f20 := h.anchor 1 4 (u := 37 - 3 * a) (v := 47 - a) (by push_cast; linarith) (by push_cast; linarith)
  have f21 := h.anchor 1 5 (u := 37 - 3 * a) (v := 47) (by push_cast; linarith) (by push_cast; linarith)
  have f22 := h.dilate (x := 10 + a) (y := 12 + a) (by linarith) 2 0
  have f23 := h.refl (2 * a)
  have f24 := h.refl (3 * a)
  have f25 := h.refl (4 * a)
  have f26 := h.refl (24 + 2 * a)
  have f27 := h.refl (37 - a)
  have f28 := h.refl (37)
  have f29 := h.refl (47 - 2 * a)
  have f30 := h.refl (47 - a)
  have f31 := h.refl (68 - 3 * a)
  have f32 := h.refl (84 - 6 * a)
  have f33 := h.refl (84 - 5 * a)
  have f34 := h.low (t := a) (by linarith)
  have f35 := h.low (t := 37 - 4 * a) (by linarith)
  have f36 := h.low (t := 47 - 5 * a) (by linarith)
  ring_nf at *
  linarith

/-- Row 6 with four windows. -/
theorem six_four : Row 84 37 36 9 4 := by
  intro a G T h _ he h1 h2
  push_cast at h1 h2
  rcases le_total a (41 / 5) with c | c
  · exact six_four_a h he (by linarith) c
  rcases le_total a (42 / 5) with c' | c'
  · exact six_four_b h he c c'
  rcases le_total a (17 / 2) with c | c
  · exact six_four_c h he c' c
  · exact six_four_d h he c (by linarith)

end Erdos361.Paper.Window
end
