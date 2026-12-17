module
public import Erdos361.Paper.Window.Rows

@[expose] public section


/-!
# §5, "the first three rows": three and four windows

`front_three_2`: the corner `921/3080`, three windows; `front_three_3`, `front_four_3`: the corner
`67/220`, three and four windows.  `(Z2)` is a hypothesis.
-/

set_option autoImplicit false
noncomputable section
namespace Erdos361.Paper.Window

section Tools
variable {L a : ℝ} {G : ℝ → ℝ} {T : Set ℝ}

/-- reflection, for two times with sum `L` -/
private theorem rf (h : Win L a G T) (t s : ℝ) (e : t + s = L := by ring) :
    G t - G s = t - L / 2 := by
  have := h.refl s
  rw [show L - s = t by linarith] at this
  linarith

/-- superadditivity of the window of `a`, with prescribed forms of the arguments -/
private theorem wn (h : Win L a G T) (x x' y y' s s' : ℝ) (e1 : x' = x - a := by ring)
    (e2 : y' = y - a := by ring) (e3 : s = x + y := by ring) (e4 : s' = x + y - a := by ring)
    (hx : 0 ≤ x := by linarith) (hy : 0 ≤ y := by linarith) (hs : x + y ≤ L + a := by linarith) :
    (G x - G x') + (G y - G y') ≤ G s - G s' := by
  subst e1 e2 e3 e4; exact h.win_a hx hy hs

/-- (Z1) for three windows with multiplicities -/
private theorem z1 (h : Win L a G T) (n m k : ℕ) (x x' y y' z z' : ℝ) (R : ℝ)
    (e1 : x' = x - a := by ring) (e2 : y' = y - a := by ring) (e3 : z' = z - a := by ring)
    (hx : 0 ≤ x := by linarith) (hy : 0 ≤ y := by linarith) (hz : 0 ≤ z := by linarith)
    (ha : a ≤ R := by linarith)
    (hR : n * x + m * y + k * z - L ≤ R := by push_cast; linarith) :
    n * (G x - G x') + m * (G y - G y') + k * (G z - G z') ≤ R := by
  subst e1 e2 e3
  have := h.Z1 (List.replicate n x ++ List.replicate m y ++ List.replicate k z) (by
    intro t ht
    simp only [List.mem_append, List.mem_replicate] at ht
    rcases ht with (⟨-, rfl⟩ | ⟨-, rfl⟩) | ⟨-, rfl⟩ <;> assumption)
  simp only [List.map_append, List.map_replicate, List.sum_append, List.sum_replicate,
    nsmul_eq_mul] at this
  exact this.trans (max_le ha hR)

/-- `n`-fold dilation, with prescribed forms of the arguments -/
private theorem dl (h : Win L a G T) (n : ℕ) (x y x' y' : ℝ)
    (e1 : x' = n * x := by push_cast; ring) (e2 : y' = n * y := by push_cast; ring)
    (hxy : x ≤ y := by linarith) : n * (G y - G x) ≤ G y' - G x' := by
  have := h.dilate hxy n 0
  simp only [Nat.cast_zero, zero_mul, add_zero] at this
  subst e1 e2; exact this

end Tools

/-- row 2, three windows, the main range -/
private theorem main_2 {a : ℝ} {G : ℝ → ℝ} {T : Set ℝ} (h : Win 3080 a G T)
    (hl : LowCorners 3080 G) (h1 : 275 ≤ a) (h2 : a ≤ 285) : G 921 ≤ 165 := by
  have g1 : G a = 0 := h.low le_rfl
  have g0 : G (921 - 3 * a) = 0 := h.low (by linarith)
  have hc := dl h 2 a 307 (2 * a) 614
  have H7 := rf h (921 + 7 * a) (2159 - 7 * a)
  rw [h.low (by linarith : 2159 - 7 * a ≤ a)] at H7
  -- (Z7)
  have z7 := dl h 3 307 (921 - 2 * a) 921 (2763 - 6 * a)
  have z7a := h.mono (by linarith : 2763 - 6 * a ≤ 3080 - 7 * a)
  have z7b := rf h (3080 - 7 * a) (7 * a)
  push_cast at hc z7
  rcases lt_or_ge (G 336) (G 510) with hlt | hge
  · have i1 := h.Z3 (z := 307) (by norm_num : (336 : ℝ) ≤ 510) hlt (by linarith)
    rw [show (510 : ℝ) + 307 = 817 by norm_num] at i1
    have i2 := h.mono (by linarith : 817 ≤ 3 * a)
    have i3 := h.mono (by linarith : 611 ≤ 336 + a)
    have i4 := h.lip (by norm_num : (611 : ℝ) ≤ 614)
    have e11 := wn h (921 - a) (921 - 2 * a) (2 * a) a (921 + a) 921
    have e12 := wn h (921 - 2 * a) (921 - 3 * a) (3 * a) (2 * a) (921 + a) 921
    have e20 := wn h 921 (921 - a) (2 * a) a (921 + 2 * a) (921 + a)
    have e21 := wn h (921 - a) (921 - 2 * a) (3 * a) (2 * a) (921 + 2 * a) (921 + a)
    have e3 := wn h 921 (921 - a) (3 * a) (2 * a) (921 + 3 * a) (921 + 2 * a)
    have e4 := wn h 921 (921 - a) (4 * a) (3 * a) (921 + 4 * a) (921 + 3 * a)
    have e5 := wn h 921 (921 - a) (5 * a) (4 * a) (921 + 5 * a) (921 + 4 * a)
    have e6 := wn h 921 (921 - a) (6 * a) (5 * a) (921 + 6 * a) (921 + 5 * a)
    have e7 := wn h 921 (921 - a) (7 * a) (6 * a) (921 + 7 * a) (921 + 6 * a)
    have c := z1 h 0 4 2 921 (921 - a) (921 - a) (921 - 2 * a) (921 - 2 * a) (921 - 3 * a) a
    push_cast at c
    linarith
  · -- `z = G 336 = G 510 ≤ 28`
    have l1 := hl 12 (by norm_num)
    norm_num at l1
    have f1 := h.mono (by linarith : 336 ≤ 921 - 2 * a)
    have f2 := h.mono (by linarith : 921 - 2 * a ≤ 510)
    have f3 := h.mono (by norm_num : (336 : ℝ) ≤ 340)
    have f4 := h.mono (by linarith : 336 ≤ 2 * a)
    have c := z1 h 3 1 0 921 (921 - a) 614 (614 - a) 0 (0 - a) 297
    have c1 := h.mono (by linarith : 614 - a ≤ 510)
    push_cast at c
    -- the last two windows of `4 (921 - a)`
    have d1 := wn h (921 - a) (921 - 2 * a) (921 - a) (921 - 2 * a) (1842 - 2 * a) (1842 - 3 * a)
    have d2 := wn h (921 - a) (921 - 2 * a) (921 - 2 * a) (921 - 3 * a)
      (1842 - 3 * a) (1842 - 4 * a)
    have d3 := wn h (1842 - 2 * a) (1842 - 3 * a) (1842 - 2 * a) (1842 - 3 * a)
      (3684 - 4 * a) (3684 - 5 * a)
    have d4 := wn h (1842 - 2 * a) (1842 - 3 * a) (1842 - 3 * a) (1842 - 4 * a)
      (3684 - 5 * a) (3684 - 6 * a)
    have d5 := rf h (3684 - 4 * a) (4 * a - 604)
    have d6 := rf h (3684 - 6 * a) (6 * a - 604)
    have d7 := h.mono (by linarith : 4 * a - 604 ≤ 2 * a)
    have d8 := h.mono (by linarith : 1020 ≤ 6 * a - 604)
    have d9 := dl h 3 307 340 921 1020
    push_cast at d9
    have k1 : 7 * (G (921 - a) - G (921 - 2 * a)) + G (921 - 2 * a) ≤
        2 * a + G (2 * a) - G 921 - 3 * (G (921 - 2 * a) - G 307) := by linarith
    -- columns
    have e12 := wn h (921 - 2 * a) (921 - 3 * a) (3 * a) (2 * a) (921 + a) 921
    have e22 := wn h (921 - 2 * a) (921 - 3 * a) (4 * a) (3 * a) (921 + 2 * a) (921 + a)
    have e32 := wn h (921 - 2 * a) (921 - 3 * a) (5 * a) (4 * a) (921 + 3 * a) (921 + 2 * a)
    have e42 := wn h (921 - 2 * a) (921 - 3 * a) (6 * a) (5 * a) (921 + 4 * a) (921 + 3 * a)
    have e41 := wn h (921 - a) (921 - 2 * a) (5 * a) (4 * a) (921 + 4 * a) (921 + 3 * a)
    have e51 := wn h (921 - a) (921 - 2 * a) (6 * a) (5 * a) (921 + 5 * a) (921 + 4 * a)
    have e61 := wn h (921 - a) (921 - 2 * a) (7 * a) (6 * a) (921 + 6 * a) (921 + 5 * a)
    have p1 := h.lip (by linarith : 5 * a ≤ 921 + 2 * a)
    have p2 := rf h (921 + 2 * a) (2159 - 2 * a)
    have p3 := h.mono (by linarith : 2159 - 2 * a ≤ 6 * a)
    have p4 := rf h (921 + 6 * a) (2159 - 6 * a)
    have p5 := h.mono (by linarith : 2159 - 6 * a ≤ 510)
    have q1 : 2 * G 921 + 3 * (G (921 - a) - G (921 - 2 * a)) + 5 * G (921 - 2 * a) - 2 * G (2 * a)
        ≤ G (921 + 2 * a) - G (5 * a) + G (921 + 6 * a) - G (7 * a) := by linarith
    have q2 : 3 * G 921 + 5 * (G (921 - a) - G (921 - 2 * a)) + 9 * G (921 - 2 * a) - 3 * G (2 * a)
        ≤ G (921 + 2 * a) - G (6 * a) + 2 * (G (921 + 6 * a) - G (7 * a)) := by linarith
    have q3 : G (921 + 6 * a) - G (7 * a) ≤
        921 - a - G 921 - 2 * G (921 - 2 * a) + 3 * G 307 := by linarith
    linarith

/-- The corner `921/3080`, three windows. -/
theorem front_three_2
    (hZ : ∀ (L a : ℝ) (G : ℝ → ℝ) (T : Set ℝ), Win L a G T → Z2 L a G) :
    Row 3080 921 880 165 3 := by
  intro a G T h hl _ h1 h2
  push_cast at h1 h2
  have g0 : G (921 - 3 * a) = 0 := h.low (by linarith)
  rcases le_total a 275 with k3 | k3
  · rcases le_total a 264 with k2 | k2
    · have c1 := z1 h 2 2 0 921 (921 - a) (921 - a) (921 - 2 * a) 0 (0 - a) a
      push_cast at c1
      rcases le_total a (770 / 3) with k1 | k1
      · have c2 := z1 h 7 0 0 (921 - 2 * a) (921 - 3 * a) 0 (0 - a) 0 (0 - a) a
        push_cast at c2
        linarith
      · have c2 := z1 h 8 0 0 (921 - 2 * a) (921 - 3 * a) 0 (0 - a) 0 (0 - a) a
        push_cast at c2
        linarith
    · have c1 := z1 h 2 1 2 921 (921 - a) (921 - a) (921 - 2 * a) (921 - 2 * a) (921 - 3 * a) a
      have c2 := z1 h 5 0 0 (921 - a) (921 - 2 * a) 0 (0 - a) 0 (0 - a) a
      push_cast at c1 c2
      linarith
  rcases le_total a 285 with k4 | k4
  · exact main_2 h hl k3 k4
  · have i1 := hZ _ _ _ _ h 3 3 921 a (by norm_num) (by norm_num) (by push_cast; linarith)
      (by push_cast; linarith) (by norm_num) le_rfl (by push_cast; linarith)
    rw [h.low le_rfl] at i1
    norm_num at i1
    have i2 := rf h 2763 317 (by norm_num)
    have i3 := h.lip h1
    have i4 := z1 h 10 0 0 317 (317 - a) 0 (0 - a) 0 (0 - a) a
    rw [h.low (by linarith : 317 - a ≤ a)] at i4
    push_cast at i4
    linarith

/-- The corner `67/220`, three windows. -/
theorem front_three_3
    (hZ : ∀ (L a : ℝ) (G : ℝ → ℝ) (T : Set ℝ), Win L a G T → Z2 L a G) :
    Row 220 67 66 12 3 := by
  intro a G T h _ he h1 h2
  push_cast at h1 h2
  have g1 : G a = 0 := h.low le_rfl
  have g0 : G (67 - 3 * a) = 0 := h.low (by linarith)
  have c0 := z1 h 2 2 0 67 (67 - a) (67 - a) (67 - 2 * a) 0 (0 - a) a
  push_cast at c0
  rcases le_total a 20 with k3 | k3
  · rcases le_total a (96 / 5) with k2 | k2
    · rcases le_total a (56 / 3) with k1 | k1
      · have c2 := z1 h 7 0 0 (67 - 2 * a) (67 - 3 * a) 0 (0 - a) 0 (0 - a) a
        push_cast at c2
        linarith
      · have c2 := z1 h 8 0 0 (67 - 2 * a) (67 - 3 * a) 0 (0 - a) 0 (0 - a) a
        push_cast at c2
        linarith
    · have c1 := z1 h 2 1 2 67 (67 - a) (67 - a) (67 - 2 * a) (67 - 2 * a) (67 - 3 * a) a
      have c2 := z1 h 5 0 0 (67 - a) (67 - 2 * a) 0 (0 - a) 0 (0 - a) a
      push_cast at c1 c2
      linarith
  rcases le_total a (62 / 3) with k4 | k4
  · by_contra! hP
    have s1 := h.slice (x := 66) (y := 67) (u := 3 * a) (v := 66)
      (h.time_ex (by norm_num) (by linarith)) ⟨3 * a, by simpa using h.time_mul 3, le_rfl,
        by linarith⟩
    rw [show (67 : ℝ) + 66 = 133 by norm_num] at s1
    have s2 := rf h 133 87 (by norm_num)
    have s3 := h.mono (by linarith : 87 ≤ 67 + a)
    have s4 := rf h (66 + 3 * a) (154 - 3 * a)
    have s5 := h.lip (by linarith : 154 - 3 * a ≤ 134 - 2 * a)
    have e2 := wn h (67 - a) (67 - 2 * a) (3 * a) (2 * a) (67 + 2 * a) (67 + a)
    have e3 := wn h 67 (67 - a) (3 * a) (2 * a) (67 + 3 * a) (67 + 2 * a)
    have e4 := wn h 67 (67 - a) (4 * a) (3 * a) (67 + 4 * a) (67 + 3 * a)
    have e5 := wn h 67 (67 - a) (5 * a) (4 * a) (67 + 5 * a) (67 + 4 * a)
    have e6 := wn h 67 (67 - a) (6 * a) (5 * a) (67 + 6 * a) (67 + 5 * a)
    have e7 := wn h 67 (67 - a) (7 * a) (6 * a) (67 + 7 * a) (67 + 6 * a)
    have r1 := rf h (67 + 7 * a) (153 - 7 * a)
    rw [h.low (by linarith : 153 - 7 * a ≤ a)] at r1
    have r2 := rf h (7 * a) (220 - 7 * a)
    have r3 := h.mono (by linarith : 134 - 3 * a ≤ 220 - 7 * a)
    have p1 := dl h 2 a (67 - 2 * a) (2 * a) (134 - 4 * a)
    push_cast at p1
    have p2 := wn h (67 - a) (67 - 2 * a) (67 - 2 * a) (67 - 3 * a) (134 - 3 * a) (134 - 4 * a)
    have p3 := wn h (67 - a) (67 - 2 * a) (67 - a) (67 - 2 * a) (134 - 2 * a) (134 - 3 * a)
    linarith
  · have i1 := hZ _ _ _ _ h 3 3 67 a (by norm_num) (by norm_num) (by push_cast; linarith)
      (by push_cast; linarith) (by norm_num) le_rfl (by push_cast; linarith)
    rw [h.low le_rfl] at i1
    norm_num at i1
    have i2 := rf h 201 19 (by norm_num)
    have i3 := h.lip (by linarith : 3 * a ≤ 67)
    rw [h.low (by linarith : 19 ≤ a)] at i2
    linarith

/-- The corner `67/220`, four windows. -/
theorem front_four_3
    (hZ : ∀ (L a : ℝ) (G : ℝ → ℝ) (T : Set ℝ), Win L a G T → Z2 L a G) :
    Row 220 67 66 12 4 := by
  intro a G T h _ _ h1 h2
  push_cast at h1 h2
  have g0 : G (67 - 4 * a) = 0 := h.low (by linarith)
  have c1 := z1 h 3 0 0 67 (67 - a) 0 (0 - a) 0 (0 - a) a
  have c2 := z1 h 4 0 0 (67 - a) (67 - 2 * a) 0 (0 - a) 0 (0 - a) a
  push_cast at c1 c2
  have m1 := h.wmono_a (by linarith [h.a_pos] : 67 - 3 * a ≤ 67 - 2 * a)
  have m2 := h.wmono_a (by linarith : 67 - 2 * a ≤ 3 * a)
  rw [show 67 - 3 * a - a = 67 - 4 * a by ring, show 67 - 2 * a - a = 67 - 3 * a by ring] at m1
  rw [show 3 * a - a = 2 * a by ring, show 67 - 2 * a - a = 67 - 3 * a by ring] at m2
  have i1 := hZ _ _ _ _ h 4 3 67 a (by norm_num) (by norm_num) (by push_cast; linarith)
    (by push_cast; linarith) (by norm_num) le_rfl (by push_cast; linarith)
  rw [h.low le_rfl] at i1
  norm_num at i1
  have i2 := rf h 201 19 (by norm_num)
  have i3 := h.mono (by linarith : 19 ≤ 2 * a)
  linarith

end Erdos361.Paper.Window
end
