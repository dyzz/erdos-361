module
public import Erdos361.Paper.Window.Rows

@[expose] public section


/-!
# §5, back rows, three windows: the rows `(60, 23, 5)` and `(140, 59, 14)`

Each range of `a` is one lemma: instances of the window inequality, anchored slices and dilations
from `Window/Basic.lean` at affine arguments of `a`, reflected, and added up by `linarith`.
The second row is proved in the unit `1/420`, where it reads `(420, 177, 42)`.
Neither the bound at the left end `e` nor the low corners are needed.
-/

set_option autoImplicit false
noncomputable section
namespace Erdos361.Paper.Window
variable {L a : ℝ} {G : ℝ → ℝ} {T : Set ℝ}

/-! ## Facts at prescribed arguments -/

private theorem bt_win (w : Win L a G T) (k : ℕ) (c : ℝ) (hc : (k : ℝ) = c) (h0 : 0 < c)
    (h2 : c * a ≤ L / 2) {x y z x' y' z' : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : z ≤ L + c * a)
    (ez : z = x + y) (e1 : x' = x - c * a) (e2 : y' = y - c * a) (e3 : z' = z - c * a) :
    G x - G x' + (G y - G y') ≤ G z - G z' := by
  subst hc e1 e2 e3 ez
  exact w.win_k (by exact_mod_cast h0) h2 hx hy hz

private theorem bt_wmono (w : Win L a G T) (k : ℕ) (c : ℝ) (hc : (k : ℝ) = c)
    {x y x' y' : ℝ} (hx : x ≤ y) (e1 : x' = x - c * a) (e2 : y' = y - c * a) :
    G x - G x' ≤ G y - G y' := by
  subst hc e1 e2
  exact w.wmono (w.time_mul k) hx

private theorem bt_anchor (w : Win L a G T) (r s : ℕ) (c d : ℝ) (hc : (r : ℝ) = c)
    (hd : (s : ℝ) = d) {u v z p q t : ℝ} (hu : p ≤ u) (hv : q ≤ v) (ez : z = u + v)
    (ep : p = c * a) (eq : q = d * a) (et : t = (c + d) * a) :
    G u + G v ≤ G z - G t + G p + G q := by
  subst hc hd ez ep eq et
  have := w.anchor r s hu hv
  rwa [Nat.cast_add] at this

private theorem bt_dil (w : Win L a G T) (n k : ℕ) (c d : ℝ) (hc : (n : ℝ) = c)
    (hd : (k : ℝ) = d) {x y x' y' : ℝ} (hx : x ≤ y) (e1 : x' = c * x + d * a)
    (e2 : y' = c * y + d * a) : c * (G y - G x) ≤ G y' - G x' := by
  subst hc hd e1 e2
  exact w.dilate hx n k

private theorem lo (w : Win L a G T) (t : ℝ) (ht : t ≤ a) : G t = 0 := w.low ht

private theorem rf (w : Win L a G T) (x y : ℝ) (h : y = L - x) : G x - G y = L / 2 - y := by
  have := w.refl y
  rwa [show L - y = x by rw [h]; ring] at this

/-- `win w k`: window of the clock `k a`. -/
local macro "win " w:ident k:num : tactic =>
  `(tactic| (refine bt_win $w $k $k (by norm_num) (by norm_num) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
    linarith))
/-- `wmon w k`: that window is monotone. -/
local macro "wmon " w:ident k:num : tactic =>
  `(tactic| (refine bt_wmono $w $k $k (by norm_num) ?_ ?_ ?_ <;> linarith))
/-- `anch w r s`: two prefixes with anchors `r a`, `s a`. -/
local macro "anch " w:ident r:num s:num : tactic =>
  `(tactic| (refine bt_anchor $w $r $s $r $s (by norm_num) (by norm_num) ?_ ?_ ?_ ?_ ?_ ?_ <;>
    linarith))
/-- `dil w n k`: `n`-fold dilation of a slice, shifted by `k a`. -/
local macro "dil " w:ident n:num k:num : tactic =>
  `(tactic| (refine bt_dil $w $n $k $n $k (by norm_num) (by norm_num) ?_ ?_ ?_ <;> linarith))

/-! ## The row `(60, 23, 5)` -/

private theorem row4_1 (w : Win 60 a G T) (hl : 23/4 ≤ a) (hr : a ≤ 19/3) :
    G 23 ≤ 5 := by
  have h1 : G (23 - 2 * a) - G (23 - 3 * a) + (G (23 - 2 * a) - G (23 - 3 * a)) ≤
      G (46 - 4 * a) - G (46 - 5 * a) := by win w 1
  have h2 : G (23 - 2 * a) - G (23 - 3 * a) + (G (23 - a) - G (23 - 2 * a)) ≤
      G (46 - 3 * a) - G (46 - 4 * a) := by win w 1
  have h3 : G (23 - 2 * a) - G (23 - 3 * a) + (G 23 - G (23 - a)) ≤
      G (46 - 2 * a) - G (46 - 3 * a) := by win w 1
  have h4 : G (23 - a) - G (23 - 2 * a) + (G (23 - a) - G (23 - 2 * a)) ≤
      G (46 - 2 * a) - G (46 - 3 * a) := by win w 1
  have h5 : G (23 - a) - G (23 - 2 * a) + (G 23 - G (23 - a)) ≤
      G (46 - a) - G (46 - 2 * a) := by win w 1
  have h6 : G (14 + a) - G 14 + (G 23 - G (23 - a)) ≤ G (37 + a) - G 37 := by win w 1
  have h7 : 3 * (G 46 - G (14 + 5 * a)) ≤ G 138 - G (42 + 15 * a) := by dil w 3 0
  linarith [lo w (23 - 3 * a) (by linarith), rf w (46 - 2 * a) (14 + 2 * a) (by ring),
    rf w 37 23 (by ring), rf w (46 - a) (14 + a) (by ring), rf w (37 + a) (23 - a) (by ring),
    rf w (14 + 5 * a) (46 - 5 * a) (by ring), rf w 46 14 (by ring),
    rf w (42 + 15 * a) (18 - 15 * a) (by ring), lo w (18 - 15 * a) (by linarith),
    rf w 138 (-78) (by ring), lo w (-78) (by linarith)]

private theorem row4_2 (w : Win 60 a G T) (hl : 19/3 ≤ a) (hr : a ≤ 20/3) :
    G 23 ≤ 5 := by
  have h1 : G (23 - 2 * a) - G (23 - 3 * a) + (G (23 - 2 * a) - G (23 - 3 * a)) ≤
      G (46 - 4 * a) - G (46 - 5 * a) := by win w 1
  have h2 : G (23 - 2 * a) - G (23 - 3 * a) + (G (23 - a) - G (23 - 2 * a)) ≤
      G (46 - 3 * a) - G (46 - 4 * a) := by win w 1
  have h3 : G (23 - 2 * a) - G (23 - 3 * a) + (G 23 - G (23 - a)) ≤
      G (46 - 2 * a) - G (46 - 3 * a) := by win w 1
  have h4 : G (23 - a) - G (23 - 2 * a) + (G (23 - a) - G (23 - 2 * a)) ≤
      G (46 - 2 * a) - G (46 - 3 * a) := by win w 1
  have h5 : G (23 - a) - G (23 - 2 * a) + (G 23 - G (23 - a)) ≤
      G (46 - a) - G (46 - 2 * a) := by win w 1
  have h6 : G (14 + a) - G 14 + (G 23 - G (23 - a)) ≤ G (37 + a) - G 37 := by win w 1
  have h7 : G (20 + a) - G (20 - a) ≤ G (14 + 2 * a) - G 14 := by wmon w 2
  have h8 : G (46 - 2 * a) - G (46 - 5 * a) ≤ G (40 - a) - G (40 - 4 * a) := by wmon w 3
  have h9 : 3 * (G (40 + a) - G (20 + 4 * a)) ≤ G (120 + 3 * a) - G (60 + 12 * a) := by dil w 3 0
  linarith [lo w (23 - 3 * a) (by linarith), rf w (46 - 2 * a) (14 + 2 * a) (by ring),
    rf w (40 - a) (20 + a) (by ring), rf w 37 23 (by ring), rf w (46 - a) (14 + a) (by ring),
    rf w (37 + a) (23 - a) (by ring), rf w (20 + 4 * a) (40 - 4 * a) (by ring),
    rf w (40 + a) (20 - a) (by ring), rf w (60 + 12 * a) (-12 * a) (by ring),
    lo w (-12 * a) (by linarith), rf w (120 + 3 * a) (-60 - 3 * a) (by ring),
    lo w (-60 - 3 * a) (by linarith)]

private theorem row4_3 (w : Win 60 a G T) (hl : 20/3 ≤ a) (hr : a ≤ 7) :
    G 23 ≤ 5 := by
  have h1 : G (23 - 2 * a) - G (23 - 3 * a) + (G (23 - a) - G (23 - 2 * a)) ≤
      G (46 - 3 * a) - G (46 - 4 * a) := by win w 1
  have h2 : G (23 - 2 * a) - G (23 - 3 * a) + (G 23 - G (23 - a)) ≤
      G (46 - 2 * a) - G (46 - 3 * a) := by win w 1
  have h3 : G (23 - a) - G (23 - 2 * a) + (G (23 - a) - G (23 - 2 * a)) ≤
      G (46 - 2 * a) - G (46 - 3 * a) := by win w 1
  have h4 : G (23 - a) - G (23 - 2 * a) + (G 23 - G (23 - a)) ≤
      G (46 - a) - G (46 - 2 * a) := by win w 1
  have h5 : G (14 + a) - G 14 + (G 23 - G (23 - a)) ≤ G (37 + a) - G 37 := by win w 1
  have h6 : G (23 - 2 * a) + G (23 - 2 * a) ≤
      G (46 - 4 * a) - G (2 * a) + G a + G a := by anch w 1 1
  have h7 : 3 * (G 14 - G (2 * a)) ≤ G (42 + 2 * a) - G (8 * a) := by dil w 3 2
  linarith [lo w (23 - 3 * a) (by linarith), lo w a (by linarith),
    rf w (46 - 2 * a) (14 + 2 * a) (by ring), rf w 37 23 (by ring),
    rf w (46 - a) (14 + a) (by ring), rf w (37 + a) (23 - a) (by ring),
    rf w (8 * a) (60 - 8 * a) (by ring), lo w (60 - 8 * a) (by linarith),
    rf w (42 + 2 * a) (18 - 2 * a) (by ring), lo w (18 - 2 * a) (by linarith)]

private theorem row4_4 (w : Win 60 a G T) (hl : 7 ≤ a) (hr : a ≤ 23/3) :
    G 23 ≤ 5 := by
  have h1 : G 14 - G (14 - a) + (G (2 * a) - G a) ≤ G (14 + 2 * a) - G (14 + a) := by win w 1
  have h2 : G (23 - a) - G (23 - 2 * a) + (G 23 - G (23 - a)) ≤
      G (46 - a) - G (46 - 2 * a) := by win w 1
  have h3 : G (14 + a) - G 14 + (G 23 - G (23 - a)) ≤ G (37 + a) - G 37 := by win w 1
  have h4 : G (23 - a) - G (23 - 3 * a) + (G 23 - G (23 - 2 * a)) ≤
      G (46 - a) - G (46 - 3 * a) := by win w 2
  have h5 : G (23 - 2 * a) + G (23 - a) ≤
      G (46 - 3 * a) - G (3 * a) + G a + G (2 * a) := by anch w 1 2
  have h6 : G (23 - 2 * a) + G 23 ≤ G (46 - 2 * a) - G (4 * a) + G a + G (3 * a) := by anch w 1 3
  have h7 : 3 * (G (46 - 2 * a) - G (60 - 4 * a)) ≤
      G (138 - 6 * a) - G (180 - 12 * a) := by dil w 3 0
  linarith [lo w (23 - 3 * a) (by linarith), lo w (14 - a) (by linarith), lo w a (by linarith),
    rf w (60 - 4 * a) (4 * a) (by ring), rf w (46 - 2 * a) (14 + 2 * a) (by ring),
    rf w 37 23 (by ring), rf w (46 - a) (14 + a) (by ring), rf w (37 + a) (23 - a) (by ring),
    rf w (180 - 12 * a) (12 * a - 120) (by ring), lo w (12 * a - 120) (by linarith),
    rf w (138 - 6 * a) (6 * a - 78) (by ring), lo w (6 * a - 78) (by linarith)]

theorem back_three_4 : Row 60 23 20 5 3 := by
  intro a G T w _ _ hN hN'
  push_cast at hN hN'
  rcases le_total a (19/3) with h1 | h1
  · exact row4_1 w (by linarith) h1
  rcases le_total a (20/3) with h2 | h2
  · exact row4_2 w h1 h2
  rcases le_total a 7 with h3 | h3
  · exact row4_3 w h2 h3
  exact row4_4 w h3 (by linarith)

/-! ## The row `(140, 59, 14)`, in the unit `1/420` -/

private theorem row5_1 (w : Win 420 a G T) (hl : 177/4 ≤ a) (hr : a ≤ 49) :
    G 177 ≤ 42 := by
  have h1 : G 66 - G (66 - a) + (G (177 - 2 * a) - G (177 - 3 * a)) ≤
      G (243 - 2 * a) - G (243 - 3 * a) := by win w 1
  have h2 : G (177 - 2 * a) - G (177 - 3 * a) + (G (177 - 2 * a) - G (177 - 3 * a)) ≤
      G (354 - 4 * a) - G (354 - 5 * a) := by win w 1
  have h3 : G (177 - 2 * a) - G (177 - 3 * a) + (G (177 - a) - G (177 - 2 * a)) ≤
      G (354 - 3 * a) - G (354 - 4 * a) := by win w 1
  have h4 : G (177 - 2 * a) - G (177 - 3 * a) + (G 177 - G (177 - a)) ≤
      G (354 - 2 * a) - G (354 - 3 * a) := by win w 1
  have h5 : G (2 * a) - G a + (G (177 - a) - G (177 - 2 * a)) ≤ G (177 + a) - G 177 := by win w 1
  have h6 : G (2 * a) - G a + (G 177 - G (177 - a)) ≤ G (177 + 2 * a) - G (177 + a) := by win w 1
  have h7 : G (66 + a) - G 66 + (G 177 - G (177 - a)) ≤ G (243 + a) - G 243 := by win w 1
  have h8 : G (177 - a) - G (177 - 2 * a) + (G (3 * a) - G (2 * a)) ≤
      G (177 + 2 * a) - G (177 + a) := by win w 1
  have h9 : G (177 - a) - G (177 - 2 * a) + (G (243 - 2 * a) - G (243 - 3 * a)) ≤
      G (420 - 3 * a) - G (420 - 4 * a) := by win w 1
  have h10 : G (177 - a) - G (177 - 2 * a) + (G (66 + 2 * a) - G (66 + a)) ≤
      G (243 + a) - G 243 := by win w 1
  have h11 : G (3 * a) - G (2 * a) + (G (243 - 2 * a) - G (243 - 3 * a)) ≤
      G (243 + a) - G 243 := by win w 1
  have h12 : 2 * (G 243 - G (420 - 4 * a)) ≤ G 486 - G (840 - 8 * a) := by dil w 2 0
  have h13 : 3 * (G (177 + 3 * a) - G (66 + 5 * a)) ≤
      G (531 + 9 * a) - G (198 + 15 * a) := by dil w 3 0
  linarith [lo w (66 - a) (by linarith), lo w (177 - 3 * a) (by linarith), lo w a (by linarith),
    rf w (354 - 3 * a) (66 + 3 * a) (by ring), rf w (177 + a) (243 - a) (by ring),
    rf w (420 - 4 * a) (4 * a) (by ring), rf w 243 177 (by ring),
    rf w (354 - 2 * a) (66 + 2 * a) (by ring), rf w (177 + 2 * a) (243 - 2 * a) (by ring),
    rf w (420 - 3 * a) (3 * a) (by ring), rf w (243 + a) (177 - a) (by ring),
    rf w (66 + 5 * a) (354 - 5 * a) (by ring), rf w (177 + 3 * a) (243 - 3 * a) (by ring),
    rf w (840 - 8 * a) (8 * a - 420) (by ring), lo w (8 * a - 420) (by linarith),
    rf w 486 (-66) (by ring), lo w (-66) (by linarith),
    rf w (198 + 15 * a) (222 - 15 * a) (by ring), lo w (222 - 15 * a) (by linarith),
    rf w (531 + 9 * a) (-111 - 9 * a) (by ring), lo w (-111 - 9 * a) (by linarith)]

private theorem row5_2 (w : Win 420 a G T) (hl : 49 ≤ a) (hr : a ≤ 51) :
    G 177 ≤ 42 := by
  have h1 : G (3 * a - 66) - G (2 * a - 66) + (G (243 - 2 * a) - G (243 - 3 * a)) ≤
      G (177 + a) - G 177 := by win w 1
  have h2 : G (3 * a - 66) - G (2 * a - 66) + (G (243 - a) - G (243 - 2 * a)) ≤
      G (177 + 2 * a) - G (177 + a) := by win w 1
  have h3 : G (243 - 3 * a) - G (243 - 4 * a) + (G (4 * a - 66) - G (3 * a - 66)) ≤
      G (177 + a) - G 177 := by win w 1
  have h4 : G (243 - 3 * a) - G (243 - 4 * a) + (G (5 * a - 66) - G (4 * a - 66)) ≤
      G (177 + 2 * a) - G (177 + a) := by win w 1
  have h5 : G (243 - 2 * a) - G (243 - 3 * a) + (G (243 - 2 * a) - G (243 - 3 * a)) ≤
      G (486 - 4 * a) - G (486 - 5 * a) := by win w 1
  have h6 : 3 * (G 243 - G (486 - 5 * a)) ≤ G 729 - G (1458 - 15 * a) := by dil w 3 0
  linarith [lo w (2 * a - 66) (by linarith), lo w (243 - 4 * a) (by linarith),
    rf w (177 + a) (243 - a) (by ring), rf w (486 - 5 * a) (5 * a - 66) (by ring),
    rf w 243 177 (by ring), rf w (177 + 2 * a) (243 - 2 * a) (by ring),
    rf w (486 - 4 * a) (4 * a - 66) (by ring), rf w (1458 - 15 * a) (15 * a - 1038) (by ring),
    lo w (15 * a - 1038) (by linarith), rf w 729 (-309) (by ring), lo w (-309) (by linarith)]

private theorem row5_3 (w : Win 420 a G T) (hl : 51 ≤ a) (hr : a ≤ 105/2) :
    G 177 ≤ 42 := by
  have h1 : G (243 - 3 * a) - G (243 - 4 * a) + (G (243 - 2 * a) - G (243 - 3 * a)) ≤
      G (486 - 5 * a) - G (486 - 6 * a) := by win w 1
  have h2 : G (243 - 3 * a) - G (243 - 4 * a) + (G (4 * a - 66) - G (3 * a - 66)) ≤
      G (177 + a) - G 177 := by win w 1
  have h3 : G (243 - 3 * a) - G (243 - 4 * a) + (G (243 - a) - G (243 - 2 * a)) ≤
      G (486 - 4 * a) - G (486 - 5 * a) := by win w 1
  have h4 : G (3 * a - 66) - G (2 * a - 66) + (G (243 - 2 * a) - G (243 - 3 * a)) ≤
      G (177 + a) - G 177 := by win w 1
  have h5 : G (243 - 2 * a) - G (243 - 3 * a) + (G (4 * a - 66) - G (3 * a - 66)) ≤
      G (177 + 2 * a) - G (177 + a) := by win w 1
  have h6 : G (2 * a - 66) - G (-66) + (G 243 - G (243 - 2 * a)) ≤
      G (177 + 2 * a) - G 177 := by win w 2
  -- the Lipschitz bound for `F(486 - 6a)`
  have h7 : G 177 - G (486 - 6 * a) ≤ 3 * (2 * a - 103) ∨ G 177 ≤ G (486 - 6 * a) := by
    rcases le_total a (103 / 2) with h | h
    · right; exact w.mono (by linarith)
    · left; linarith [w.lip (x := 486 - 6 * a) (y := 177) (by linarith)]
  rcases h7 with h7 | h7 <;>
  linarith [lo w (-66) (by linarith), lo w (243 - 4 * a) (by linarith),
    lo w (2 * a - 66) (by linarith), rf w (486 - 5 * a) (5 * a - 66) (by ring),
    rf w (177 + a) (243 - a) (by ring), rf w 243 177 (by ring),
    rf w (486 - 4 * a) (4 * a - 66) (by ring), rf w (177 + 2 * a) (243 - 2 * a) (by ring)]

set_option maxHeartbeats 1000000 in
private theorem row5_4 (w : Win 420 a G T) (hl : 105/2 ≤ a) (hr : a ≤ 54) :
    G 177 ≤ 42 := by
  have h1 : G (177 - 2 * a) - G (177 - 3 * a) + (G (3 * a) - G (2 * a)) ≤
      G (177 + a) - G 177 := by win w 1
  have h2 : G (243 - 3 * a) - G (243 - 4 * a) + (G (243 - 2 * a) - G (243 - 3 * a)) ≤
      G (486 - 5 * a) - G (486 - 6 * a) := by win w 1
  have h3 : G (243 - 3 * a) - G (243 - 4 * a) + (G (4 * a - 66) - G (3 * a - 66)) ≤
      G (177 + a) - G 177 := by win w 1
  have h4 : G (243 - 3 * a) - G (243 - 4 * a) + (G (243 - a) - G (243 - 2 * a)) ≤
      G (486 - 4 * a) - G (486 - 5 * a) := by win w 1
  have h5 : G (3 * a - 66) - G (2 * a - 66) + (G (243 - 2 * a) - G (243 - 3 * a)) ≤
      G (177 + a) - G 177 := by win w 1
  have h6 : G (3 * a - 66) - G (2 * a - 66) + (G (243 - a) - G (243 - 2 * a)) ≤
      G (177 + 2 * a) - G (177 + a) := by win w 1
  have h7 : G (2 * a) - G a + (G (177 - a) - G (177 - 2 * a)) ≤ G (177 + a) - G 177 := by win w 1
  have h8 : G (66 + a) - G 66 + (G 177 - G (177 - a)) ≤ G (243 + a) - G 243 := by win w 1
  have h9 : G (177 - a) - G (177 - 2 * a) + (G (3 * a) - G (2 * a)) ≤
      G (177 + 2 * a) - G (177 + a) := by win w 1
  have h10 : G (243 - 2 * a) - G (243 - 3 * a) + (G (4 * a - 66) - G (3 * a - 66)) ≤
      G (177 + 2 * a) - G (177 + a) := by win w 1
  have h11 : G (177 - 2 * a) + G (243 - 3 * a) ≤
      G (420 - 5 * a) - G (2 * a) + G a + G a := by anch w 1 1
  have h12 : G (177 - 2 * a) + G (243 - 2 * a) ≤
      G (420 - 4 * a) - G (3 * a) + G a + G (2 * a) := by anch w 1 2
  have h13 : G 60 + G 177 ≤ G 237 - G (4 * a) + G a + G (3 * a) := by anch w 1 3
  have h14 : G 54 + G 222 ≤ G 276 - G (5 * a) + G a + G (4 * a) := by anch w 1 4
  have h15 : G 66 + G (354 - 2 * a) ≤ G (420 - 2 * a) - G (5 * a) + G a + G (4 * a) := by anch w 1 4
  have h16 : G (177 - 2 * a) + G 243 ≤
      G (420 - 2 * a) - G (5 * a) + G a + G (4 * a) := by anch w 1 4
  have h17 : G (66 + 2 * a) + G (66 + 2 * a) ≤
      G (132 + 4 * a) - G (6 * a) + G (3 * a) + G (3 * a) := by anch w 3 3
  have h18 : 2 * (G (183 - 2 * a) - G 60) ≤ G (366 - 4 * a) - G 120 := by dil w 2 0
  have h19 : 2 * (G (177 - a) - G (66 + a)) ≤ G (354 - 2 * a) - G (132 + 2 * a) := by dil w 2 0
  have h20 : 2 * (G (177 - a) - G 120) ≤ G (354 - 2 * a) - G 240 := by dil w 2 0
  have h21 : 2 * (G 183 - G 180) ≤ G 366 - G 360 := by dil w 2 0
  have h22 : 3 * (G 66 - G 60) ≤ G 198 - G 180 := by dil w 3 0
  have h23 : 3 * (G (66 + 2 * a) - G (486 - 6 * a)) ≤
      G (198 + 6 * a) - G (1458 - 18 * a) := by dil w 3 0
  have h24 : 3 * (G 183 - G (288 - 2 * a)) ≤ G 549 - G (864 - 6 * a) := by dil w 3 0
  have h25 : 3 * (G 222 - G (4 * a)) ≤ G 666 - G (12 * a) := by dil w 3 0
  have h26 : 3 * (G (54 + 4 * a) - G (5 * a)) ≤ G (162 + 12 * a) - G (15 * a) := by dil w 3 0
  have h27 : 3 * (G 276 - G (486 - 4 * a)) ≤ G 828 - G (1458 - 12 * a) := by dil w 3 0
  have h28 : 3 * (G (486 - 3 * a) - G (6 * a)) ≤ G (1458 - 9 * a) - G (18 * a) := by dil w 3 0
  have h29 : 3 * (G (132 + 4 * a) - G (237 + 2 * a)) ≤
      G (396 + 12 * a) - G (711 + 6 * a) := by dil w 3 0
  linarith [lo w (177 - 3 * a) (by linarith), lo w (243 - 4 * a) (by linarith),
    lo w (2 * a - 66) (by linarith), lo w a (by linarith), rf w (4 * a) (420 - 4 * a) (by ring),
    rf w (486 - 5 * a) (5 * a - 66) (by ring), rf w 222 198 (by ring),
    rf w (177 + a) (243 - a) (by ring), rf w 237 183 (by ring),
    rf w (132 + 2 * a) (288 - 2 * a) (by ring), rf w 240 180 (by ring), rf w 243 177 (by ring),
    rf w (354 - 2 * a) (66 + 2 * a) (by ring), rf w (5 * a) (420 - 5 * a) (by ring),
    rf w (54 + 4 * a) (366 - 4 * a) (by ring), rf w (486 - 4 * a) (4 * a - 66) (by ring),
    rf w 276 144 (by ring), rf w (177 + 2 * a) (243 - 2 * a) (by ring),
    rf w (243 + a) (177 - a) (by ring), rf w (420 - 2 * a) (2 * a) (by ring),
    rf w (6 * a) (420 - 6 * a) (by ring), rf w (486 - 3 * a) (3 * a - 66) (by ring),
    rf w (237 + 2 * a) (183 - 2 * a) (by ring), rf w (132 + 4 * a) (288 - 4 * a) (by ring),
    rf w 360 60 (by ring), rf w 366 54 (by ring), rf w (1458 - 18 * a) (18 * a - 1038) (by ring),
    lo w (18 * a - 1038) (by linarith), rf w (198 + 6 * a) (222 - 6 * a) (by ring),
    lo w (222 - 6 * a) (by linarith), rf w (864 - 6 * a) (6 * a - 444) (by ring),
    lo w (6 * a - 444) (by linarith), rf w 549 (-129) (by ring), lo w (-129) (by linarith),
    rf w (12 * a) (420 - 12 * a) (by ring), lo w (420 - 12 * a) (by linarith),
    rf w 666 (-246) (by ring), lo w (-246) (by linarith), rf w (15 * a) (420 - 15 * a) (by ring),
    lo w (420 - 15 * a) (by linarith), rf w (162 + 12 * a) (258 - 12 * a) (by ring),
    lo w (258 - 12 * a) (by linarith), rf w (1458 - 12 * a) (12 * a - 1038) (by ring),
    lo w (12 * a - 1038) (by linarith), rf w 828 (-408) (by ring), lo w (-408) (by linarith),
    rf w (18 * a) (420 - 18 * a) (by ring), lo w (420 - 18 * a) (by linarith),
    rf w (1458 - 9 * a) (9 * a - 1038) (by ring), lo w (9 * a - 1038) (by linarith),
    rf w (711 + 6 * a) (-291 - 6 * a) (by ring), lo w (-291 - 6 * a) (by linarith),
    rf w (396 + 12 * a) (24 - 12 * a) (by ring), lo w (24 - 12 * a) (by linarith)]

private theorem row5_5 (w : Win 420 a G T) (hl : 54 ≤ a) (hr : a ≤ 59) :
    G 177 ≤ 42 := by
  have h1 : G (177 - 2 * a) - G (177 - 3 * a) + (G (3 * a) - G (2 * a)) ≤
      G (177 + a) - G 177 := by win w 1
  have h2 : G (2 * a) - G a + (G (177 - a) - G (177 - 2 * a)) ≤ G (177 + a) - G 177 := by win w 1
  have h3 : G (2 * a) - G a + (G 177 - G (177 - a)) ≤ G (177 + 2 * a) - G (177 + a) := by win w 1
  have h4 : G (243 - 2 * a) - G (243 - 3 * a) + (G (3 * a) - G (2 * a)) ≤
      G (243 + a) - G 243 := by win w 1
  have h5 : G (177 - 2 * a) + G (243 - 3 * a) ≤
      G (420 - 5 * a) - G (2 * a) + G a + G a := by anch w 1 1
  have h6 : G (243 - 3 * a) + G (177 - a) ≤
      G (420 - 4 * a) - G (3 * a) + G a + G (2 * a) := by anch w 1 2
  have h7 : G (177 - 2 * a) + G 243 ≤ G (420 - 2 * a) - G (5 * a) + G a + G (4 * a) := by anch w 1 4
  have h8 : G (177 - a) + G (243 - 2 * a) ≤
      G (420 - 3 * a) - G (4 * a) + G (2 * a) + G (2 * a) := by anch w 2 2
  have h9 : 2 * (G 177 - G (3 * a)) ≤ G (354 + a) - G (7 * a) := by dil w 2 1
  linarith [lo w (177 - 3 * a) (by linarith), lo w a (by linarith),
    rf w (4 * a) (420 - 4 * a) (by ring), rf w (177 + a) (243 - a) (by ring),
    rf w 243 177 (by ring), rf w (420 - 3 * a) (3 * a) (by ring),
    rf w (5 * a) (420 - 5 * a) (by ring), rf w (177 + 2 * a) (243 - 2 * a) (by ring),
    rf w (243 + a) (177 - a) (by ring), rf w (420 - 2 * a) (2 * a) (by ring),
    rf w (7 * a) (420 - 7 * a) (by ring), lo w (420 - 7 * a) (by linarith),
    rf w (354 + a) (66 - a) (by ring), lo w (66 - a) (by linarith)]

private theorem back_three_5_420 : Row 420 177 168 42 3 := by
  intro a G T w _ _ hN hN'
  push_cast at hN hN'
  rcases le_total a 49 with h1 | h1
  · exact row5_1 w (by linarith) h1
  rcases le_total a 51 with h2 | h2
  · exact row5_2 w h1 h2
  rcases le_total a (105/2) with h3 | h3
  · exact row5_3 w h2 h3
  rcases le_total a 54 with h4 | h4
  · exact row5_4 w h3 h4
  exact row5_5 w h4 (by linarith)

theorem back_three_5 : Row 140 59 56 14 3 := by
  refine Row.scale (c := 3) (by norm_num) ?_
  norm_num
  exact back_three_5_420

end Erdos361.Paper.Window
end
