module
public import Erdos361.Paper.Window.Rows

@[expose] public section


/-!
# §5: the last three rows, two windows

Notation in the comments: `Y = D - a`, `s = L - 2D`, `x = W(D)`, `y = G(Y) = W(Y)`, `P = x + y`.
No use of (Z2) or of the low corners.
-/

set_option autoImplicit false
noncomputable section
namespace Erdos361.Paper.Window

variable {L a : ℝ} {G : ℝ → ℝ} {T : Set ℝ}

/-- (Z1) for three windows of a clock `s`, below the threshold. -/
private theorem three_s (h : Win L a G T) {s : ℝ} (hs : s ∈ T) (h0 : 0 < s) (h2 : s ≤ L / 2)
    {u v w : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (hw : 0 ≤ w) (hsum : u + v + w ≤ L + s) :
    (G u - G (u - s)) + (G v - G (v - s)) + (G w - G (w - s)) ≤ s := by
  have := h.Z1s hs h0 h2 [u, v, w] (by simp [hu, hv, hw])
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at this
  rw [max_eq_left (by linarith)] at this
  linarith

private theorem three (h : Win L a G T) {u v w : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (hw : 0 ≤ w)
    (hsum : u + v + w ≤ L + a) :
    (G u - G (u - a)) + (G v - G (v - a)) + (G w - G (w - a)) ≤ a :=
  three_s h h.time_a h.a_pos h.a_half hu hv hw hsum

private theorem four (h : Win L a G T) {u v w z : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (hw : 0 ≤ w)
    (hz : 0 ≤ z) (hsum : u + v + w + z ≤ L + a) :
    (G u - G (u - a)) + (G v - G (v - a)) + (G w - G (w - a)) + (G z - G (z - a)) ≤ a := by
  have := h.Z1 [u, v, w, z] (by simp [hu, hv, hw, hz])
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at this
  rw [max_eq_left (by linarith)] at this
  linarith

/-- (Z4) with `(k, j) = (2, 0)`. -/
private theorem four_two_zero (h : Win L a G T) {D e : ℝ} (he : e ≤ D) (hlt : G e < G D)
    (haD : a ≤ D) (hk : 2 * a ≤ L - D) :
    2 * G D + (G D - G (D - a)) ≤ D - a + max 0 (3 * a - (L - D)) + max 0 (L - D - e - a) := by
  have := h.Z4 he hlt haD 0 1 (by push_cast; linarith)
  norm_num at this
  linarith

/-- Fourth row, two windows. -/
theorem back_two_4 : Row 60 23 20 5 2 := by
  intro a G T h _ he h1 h2
  push_cast at h1 h2
  by_contra hP
  rw [not_le] at hP
  have ha := h.a_pos
  have hlt : G 20 < G 23 := by linarith
  have y0 : G (23 - a - a) = 0 := h.low (by linarith)
  have a0 : G a = 0 := h.low le_rfl
  have h21 := three h (u := 23) (v := 23) (w := 23 - a) (by norm_num) (by norm_num)
    (by linarith) (by linarith)
  rcases le_total a 8 with c1 | c1
  · have := four h (u := 23 - a) (v := 23 - a) (w := 23 - a) (z := 23 - a) (by linarith)
      (by linarith) (by linarith) (by linarith) (by linarith)
    linarith
  rcases le_total a (25 / 3) with c2 | c2
  · have := four h (u := 23) (v := 23 - a) (w := 23 - a) (z := 23 - a) (by linarith)
      (by linarith) (by linarith) (by linarith) (by linarith)
    linarith
  rcases le_total a (75 / 8) with c3 | c3
  · have z := h.Z4 (by norm_num) hlt (by linarith) 1 1 (by push_cast; linarith)
    norm_num at z
    rcases max_cases 0 (4 * a - 37) with ⟨m, _⟩ | ⟨m, _⟩ <;>
      rcases max_cases 0 (17 - 2 * a) with ⟨m', _⟩ | ⟨m', _⟩ <;> rw [m, m'] at z <;> linarith
  -- `a ≥ 75/8`
  have h30 := three h (u := 23) (v := 23) (w := 23) (by norm_num) (by norm_num) (by norm_num)
    (by linarith)
  have hy : 5 - a / 3 < G (23 - a) := by linarith
  have l1 := h.lip (by linarith : a ≤ 23 - a)
  have ha' : a < 54 / 5 := by linarith
  -- no time in `[12, 15]`
  have e1 : G 15 ≤ G 12 := by
    by_contra hc
    obtain ⟨t, ht, t1, t2⟩ := h.time_ex (by norm_num) (not_le.mp hc)
    have w := three_s h ht (by linarith) (by linarith) (u := 23) (v := 23) (w := 23)
      (by norm_num) (by norm_num) (by norm_num) (by linarith)
    have hb : a ≤ 23 - t := by
      by_contra hb
      rw [h.low (not_le.mp hb).le] at w
      linarith
    have l2 := h.lip hb
    have c := h.center (c := 10) (n := 6) h.time_zero (by norm_num) (by norm_num) hb
    rcases max_cases (10 - a) (23 - t - 10) with ⟨m, _⟩ | ⟨m, _⟩ <;> rw [m] at c <;> linarith
  have e2 := h.center (c := 10) (n := 6) h.time_zero (by norm_num) (by norm_num)
    (by linarith : a ≤ 12)
  rw [max_eq_right (by linarith)] at e2
  have y1 := h.mono (by linarith : 23 - a ≤ 15)
  -- no time in `[15, 17]`
  have e3 : G 17 ≤ G 15 := by
    by_contra hc
    obtain ⟨t, ht, t1, t2⟩ := h.time_ex (by norm_num) (not_le.mp hc)
    have c := h.center (c := (60 - t) / 4) (n := 4) ht (by norm_num) (by push_cast; ring)
      (by linarith : a ≤ 12)
    rcases max_cases ((60 - t) / 4 - a) (12 - (60 - t) / 4) with ⟨m, _⟩ | ⟨m, _⟩ <;>
      rw [m] at c <;> linarith
  have e4 := h.center (c := 20) (n := 3) h.time_zero (by norm_num) (by norm_num)
    (by norm_num : (17 : ℝ) ≤ 23)
  norm_num at e4
  linarith

/-- Fifth row, two windows. -/
theorem back_two_5 : Row 140 59 56 14 2 := by
  intro a G T h _ he h1 h2
  push_cast at h1 h2
  by_contra hP
  rw [not_le] at hP
  have ha := h.a_pos
  have hlt : G 56 < G 59 := by linarith
  have y0 : G (59 - a - a) = 0 := h.low (by linarith)
  have a0 : G a = 0 := h.low le_rfl
  have z := four_two_zero h (by norm_num) hlt (by linarith) (by linarith)
  rcases le_total 27 a with c1 | c1
  · rw [max_eq_right (by linarith), max_eq_left (by linarith)] at z
    linarith [h.lip (by linarith : a ≤ 59 - a)]
  rw [max_eq_left (by linarith)] at z
  have h04 := four h (u := 59 - a) (v := 59 - a) (w := 59 - a) (z := 59 - a) (by linarith)
    (by linarith) (by linarith) (by linarith) (by linarith)
  rcases le_total 24 a with c2 | c2
  · rcases max_cases 0 (140 - 59 - 56 - a) with ⟨m, _⟩ | ⟨m, _⟩ <;> rw [m] at z <;> linarith
  rw [max_eq_right (by linarith)] at z
  have h21 := three h (u := 59) (v := 59) (w := 59 - a) (by norm_num) (by norm_num)
    (by linarith) (by linarith)
  -- `X = 22 + a`
  have hX := three h (u := 59) (v := 59 - a) (w := 22 + a + a) (by norm_num) (by linarith)
    (by linarith) (by linarith)
  rw [add_sub_cancel_right] at hX
  have r := h.refl (22 + a + a)
  rw [show 140 - (22 + a + a) = 2 * (59 - a) by ring] at r
  rcases le_total a 22 with c3 | c3
  · have d := h.dilate (by linarith : a ≤ 59 - a) 2 0
    norm_num at d
    linarith [h.lip (by linarith : 2 * a ≤ 22 + a)]
  -- `22 ≤ a ≤ 24`, `c = (81 + a)/3`
  have hc := four h (u := 59) (v := (81 + a) / 3) (w := (81 + a) / 3) (z := (81 + a) / 3)
    (by norm_num) (by linarith) (by linarith) (by linarith) (by linarith)
  rw [h.low (by linarith : (81 + a) / 3 - a ≤ a)] at hc
  rcases le_or_gt (G (59 - a)) (G ((81 + a) / 3)) with c4 | c4
  · linarith
  have hcY : (81 + a) / 3 ≤ 59 - a := by
    by_contra hh
    exact absurd (h.mono (not_le.mp hh).le) (not_le.mpr c4)
  have z3 := h.Z3 hcY c4 (by linarith : a ≤ 59 - a)
  rw [← two_mul] at z3
  have l := h.lip (by linarith : (81 + a) / 3 + a ≤ 59)
  have hX2 := three h (u := 59) (v := 59) (w := 22 + a) (by norm_num) (by norm_num)
    (by linarith) (by linarith)
  rw [add_sub_cancel_right, h.low (by linarith : (22 : ℝ) ≤ a)] at hX2
  linarith

/-- Sixth row, two windows. -/
theorem back_two_6 : Row 84 37 36 9 2 := by
  intro a G T h _ he h1 h2
  push_cast at h1 h2
  by_contra hP
  rw [not_le] at hP
  have ha := h.a_pos
  have hlt : G 36 < G 37 := by linarith
  have y0 : G (37 - a - a) = 0 := h.low (by linarith)
  have a0 : G a = 0 := h.low le_rfl
  rcases le_total (27 / 2) a with c1 | c1
  · have z := four_two_zero h (by norm_num) hlt (by linarith) (by linarith)
    rw [max_eq_left (by linarith : 84 - 37 - 36 - a ≤ 0)] at z
    rcases le_total 47 (3 * a) with c2 | c2
    · rw [max_eq_right (by linarith)] at z
      linarith [h.lip (by linarith : a ≤ 37 - a)]
    · rw [max_eq_left (by linarith)] at z
      have := four h (u := 37 - a) (v := 37 - a) (w := 37 - a) (z := 37 - a) (by linarith)
        (by linarith) (by linarith) (by linarith) (by linarith)
      linarith
  -- `X = 10 + a`
  have h03 := three h (u := 37 - a) (v := 37 - a) (w := 37 - a) (by linarith) (by linarith)
    (by linarith) (by linarith)
  have hX := three h (u := 37) (v := 37 - a) (w := 10 + a + a) (by norm_num) (by linarith)
    (by linarith) (by linarith)
  rw [add_sub_cancel_right] at hX
  have hX2 := three h (u := 37) (v := 37) (w := 10 + a) (by norm_num) (by norm_num)
    (by linarith) (by linarith)
  rw [add_sub_cancel_right, h.low (by linarith : (10 : ℝ) ≤ a)] at hX2
  have r := h.refl (10 + a + a)
  rw [show 84 - (10 + a + a) = 2 * (37 - a) by ring] at r
  have r2 := h.refl (2 * (10 + a))
  have m := h.mono (by linarith : 37 ≤ 84 - 2 * (10 + a))
  have d := h.dilate (by linarith : 10 + a ≤ 37 - a) 2 0
  simp only [Nat.cast_ofNat, Nat.cast_zero, zero_mul, add_zero] at d
  linarith

end Erdos361.Paper.Window
end
