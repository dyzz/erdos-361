module
public import Erdos361.Paper.Prefix

@[expose] public section


/-!
# Kernels of large prime order in the upper window, dense bottom layer (paper, §7)

`upperCount_dense_large`: for `2 ≤ r ≤ 3`, `l 0 > 1/2` and (`p ≥ 11` or `ν ∉ pG`) the two columns of
layers have total mass at most `p W`.  The proof evaluates the endpoint inequalities (D) of
`Paper/Prefix.lean` at the corners of the table of §7 and interpolates (`Good.lin`, `Good.r_line`).
-/

set_option autoImplicit false
noncomputable section

namespace Erdos361.Paper

open Finset

namespace UpperLarge

/-- The sharp bound for a doubly positive complementary pair. -/
def Ppair (r x : ℝ) : ℝ := max 0 (max ((1 - x) - 2 * (r - 2) / 3) (3 * (2 * (1 - x) - (r - 2)) / 7))

theorem Ppair_nonneg (r x : ℝ) : 0 ≤ Ppair r x := le_max_left _ _

theorem Ppair_lin {s : ℝ} (h0 : 0 ≤ s) (h1 : s ≤ 1) (r0 r1 x0 x1 : ℝ) :
    Ppair ((1 - s) * r0 + s * r1) ((1 - s) * x0 + s * x1) ≤
      (1 - s) * Ppair r0 x0 + s * Ppair r1 x1 := by
  have h1' : 0 ≤ 1 - s := by linarith
  have key : ∀ r x, (1 - x) - 2 * (r - 2) / 3 ≤ Ppair r x ∧
      3 * (2 * (1 - x) - (r - 2)) / 7 ≤ Ppair r x := fun r x =>
    ⟨(le_max_left _ _).trans (le_max_right _ _), (le_max_right _ _).trans (le_max_right _ _)⟩
  have a0 := key r0 x0
  have a1 := key r1 x1
  have b0 := mul_nonneg h1' (Ppair_nonneg r0 x0)
  have b1 := mul_nonneg h0 (Ppair_nonneg r1 x1)
  refine max_le (by linarith) (max_le ?_ ?_)
  · linarith [mul_le_mul_of_nonneg_left a0.1 h1', mul_le_mul_of_nonneg_left a1.1 h0]
  · linarith [mul_le_mul_of_nonneg_left a0.2 h1', mul_le_mul_of_nonneg_left a1.2 h0]

/-- (D) holds at `(r, x, y, w)` with `H = r + κ (1 - x)` for some admissible pair bound `P`. -/
def Good (B : ℝ → ℝ → ℝ) (z θ t κ r x y w : ℝ) : Prop :=
  ∃ P, Ppair r x ≤ P ∧ P ≤ y ∧ EndD B z r x y P w θ (r + κ * (1 - x)) t

variable {N : ℕ} {B : ℝ → ℝ → ℝ} {z θ t κ : ℝ}

theorem Good.lin (hB : Area N z B) (hθ : 0 < θ) (hκ : 0 ≤ κ) {s r0 r1 x0 x1 y0 y1 w0 w1 : ℝ}
    (h0 : 0 ≤ s) (h1 : s ≤ 1) (hr0 : 1 < r0) (hr1 : 1 < r1) (hx0 : x0 ≤ 1) (hx1 : x1 ≤ 1)
    (g0 : Good B z θ t κ r0 x0 y0 w0) (g1 : Good B z θ t κ r1 x1 y1 w1) :
    Good B z θ t κ ((1 - s) * r0 + s * r1) ((1 - s) * x0 + s * x1) ((1 - s) * y0 + s * y1)
      ((1 - s) * w0 + s * w1) := by
  have h1' : 0 ≤ 1 - s := by linarith
  obtain ⟨P0, a0, b0, e0⟩ := g0
  obtain ⟨P1, a1, b1, e1⟩ := g1
  refine ⟨(1 - s) * P0 + s * P1, ?_, ?_, ?_⟩
  · linarith [Ppair_lin h0 h1 r0 r1 x0 x1, mul_le_mul_of_nonneg_left a0 h1',
      mul_le_mul_of_nonneg_left a1 h0]
  · linarith [mul_le_mul_of_nonneg_left b0 h1', mul_le_mul_of_nonneg_left b1 h0]
  · have := EndD.lin hB hθ h0 h1 hr0 hr1 (((Ppair_nonneg _ _).trans a0).trans b0)
      (((Ppair_nonneg _ _).trans a1).trans b1)
      (by linarith [mul_nonneg hκ (by linarith : 0 ≤ 1 - x0)])
      (by linarith [mul_nonneg hκ (by linarith : 0 ≤ 1 - x1)]) e0 e1
    rwa [show (1 - s) * (r0 + κ * (1 - x0)) + s * (r1 + κ * (1 - x1)) =
      (1 - s) * r0 + s * r1 + κ * (1 - ((1 - s) * x0 + s * x1)) by ring] at this

theorem Good.mono {r x y w w' : ℝ} (hz : 0 ≤ z) (h : w ≤ w') (g : Good B z θ t κ r x y w) :
    Good B z θ t κ r x y w' := by
  obtain ⟨P, a, b, e⟩ := g
  have : (1 + z) * (w - P) ≤ (1 + z) * (w' - P) :=
    mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  exact ⟨P, a, b, e.far.trans this, e.left.trans this, e.mid.trans this, e.right.trans this⟩

theorem Good.of_areaf {r x y w : ℝ} (hz : 0 ≤ z) (hθ : 0 < θ) (hκ : 0 ≤ κ) (hr : 1 < r)
    (hx : x ≤ 1) (g : Good (areaf z) z θ t κ r x y w) : Good (areaF N z) z θ t κ r x y w := by
  obtain ⟨P, a, b, e⟩ := g
  exact ⟨P, a, b, e.of_areaf hz hθ hr (((Ppair_nonneg _ _).trans a).trans b)
    (by linarith [mul_nonneg hκ (by linarith : 0 ≤ 1 - x)])⟩

/-- A segment in `x` (and `y`) for fixed `r`, `w`. -/
theorem Good.x_line (hB : Area N z B) (hθ : 0 < θ) (hκ : 0 ≤ κ) {s r x0 x1 y0 y1 w : ℝ}
    (h0 : 0 ≤ s) (h1 : s ≤ 1) (hr : 1 < r) (hx0 : x0 ≤ 1) (hx1 : x1 ≤ 1)
    (g0 : Good B z θ t κ r x0 y0 w) (g1 : Good B z θ t κ r x1 y1 w) :
    Good B z θ t κ r ((1 - s) * x0 + s * x1) ((1 - s) * y0 + s * y1) w := by
  have := Good.lin hB hθ hκ h0 h1 hr hr hx0 hx1 g0 g1
  rwa [show (1 - s) * r + s * r = r by ring, show (1 - s) * w + s * w = w by ring] at this

/-- The lower bounds `W₀ ≤ W`. -/
def Budget (r W : ℝ) : Prop := 2 - 2 * r / 3 ≤ W ∧ 5 / 6 - 11 * r / 72 ≤ W ∧ r / 6 ≤ W

/-- Interpolation in `r` along a line `x = a + b r`, `y = a' + b' r` between the four nodes
`2, 84/37, 60/23, 3`, at which `W₀ = 2/3, 18/37, 10/23, 1/2`. -/
theorem Good.r_line (hB : Area N z B) (hz : 0 ≤ z) (hθ : 0 < θ) (hκ : 0 ≤ κ) {a b a' b' r W : ℝ}
    (hb2 : a + b * 2 ≤ 1) (hb3 : a + b * 3 ≤ 1) (h2 : 2 ≤ r) (h3 : r ≤ 3) (hW : Budget r W)
    (g1 : Good B z θ t κ 2 (a + b * 2) (a' + b' * 2) (2 / 3))
    (g2 : Good B z θ t κ (84 / 37) (a + b * (84 / 37)) (a' + b' * (84 / 37)) (18 / 37))
    (g3 : Good B z θ t κ (60 / 23) (a + b * (60 / 23)) (a' + b' * (60 / 23)) (10 / 23))
    (g4 : Good B z θ t κ 3 (a + b * 3) (a' + b' * 3) (1 / 2)) :
    Good B z θ t κ r (a + b * r) (a' + b' * r) W := by
  obtain ⟨w1, w2, w3⟩ := hW
  have seg : ∀ r0 r1 v0 v1 : ℝ, 2 ≤ r0 → r1 ≤ 3 → r0 ≤ r → r ≤ r1 →
      Good B z θ t κ r0 (a + b * r0) (a' + b' * r0) v0 →
      Good B z θ t κ r1 (a + b * r1) (a' + b' * r1) v1 →
      (∀ s, 0 ≤ s → s ≤ 1 → r = (1 - s) * r0 + s * r1 → (1 - s) * v0 + s * v1 ≤ W) →
      Good B z θ t κ r (a + b * r) (a' + b' * r) W := by
    intro r0 r1 v0 v1 k2 k3 k0 k1 g g' hw
    obtain ⟨s, h0, h1, e⟩ := exists_lin k0 k1
    have l0 : a + b * r0 ≤ 1 := by nlinarith
    have l1 : a + b * r1 ≤ 1 := by nlinarith
    have := (Good.lin hB hθ hκ h0 h1 (by linarith) (by linarith) l0 l1 g g').mono hz (hw s h0 h1 e)
    rwa [← e, show (1 - s) * (a + b * r0) + s * (a + b * r1) = a + b * r by rw [e]; ring,
      show (1 - s) * (a' + b' * r0) + s * (a' + b' * r1) = a' + b' * r by rw [e]; ring] at this
  rcases le_total r (84 / 37) with h | h
  · exact seg _ _ _ _ le_rfl (by norm_num) h2 h g1 g2 fun s _ _ e => by rw [e] at w1; linarith
  · rcases le_total r (60 / 23) with h' | h'
    · exact seg _ _ _ _ (by norm_num) (by norm_num) h h' g2 g3
        fun s _ _ e => by rw [e] at w2; linarith
    · exact seg _ _ _ _ (by norm_num) le_rfl h' h3 g3 g4 fun s _ _ e => by rw [e] at w3; linarith

/-! ## Corner evaluations -/

/-- At a corner, `B = f` and all `z ∈ [0, 1/10]` follow from `z = 0, 1/10`. -/
theorem Good.of_corner {r x y w P : ℝ} (hz : 0 ≤ z) (hz1 : z ≤ 1 / 10) (hθ : 0 < θ) (hκ : 0 ≤ κ)
    (hr : 1 < r) (hx : x ≤ 1) (hP : Ppair r x ≤ P) (hPy : P ≤ y)
    (e0 : EndD (areaf 0) 0 r x y P w θ (r + κ * (1 - x)) t)
    (e1 : EndD (areaf (1 / 10)) (1 / 10) r x y P w θ (r + κ * (1 - x)) t) :
    Good (areaf z) z θ t κ r x y w := by
  obtain ⟨s, h0, h1, e⟩ := exists_lin hz hz1
  refine ⟨P, hP, hPy, ?_⟩
  rw [e]
  exact EndD.lin_z h0 h1 hθ hr (((Ppair_nonneg _ _).trans hP).trans hPy)
    (by linarith [mul_nonneg hκ (by linarith : 0 ≤ 1 - x)]) e0 e1

/-- Evaluate the four inequalities (D) on rational data. -/
local macro "endpoints" : tactic =>
  `(tactic| constructor <;> norm_num [areaU, areaM, areaf, areaF, max_def, sum_range_succ])

/-- Evaluate a corner for all `z ∈ [0, 1/10]`; the argument is the value of `P`. -/
local macro "corner" hz:ident hz1:ident P:term : tactic =>
  `(tactic| exact Good.of_corner (P := $P) $hz $hz1 (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num [Ppair, max_def]) (by norm_num) (by endpoints) (by endpoints))

theorem row_half (hz : 0 ≤ z) (hz1 : z ≤ 1 / 10) {r W : ℝ} (h2 : 2 ≤ r) (h3 : r ≤ 3)
    (hW : Budget r W) : Good (areaf z) z (1 / 4) (1 / 5) (1 / 2) r (1/2) (1/2) W := by
  have := Good.r_line (a := 1/2) (b := 0) (a' := 1/2) (b' := 0) (θ := 1 / 4) (t := 1 / 5) (κ := 1 / 2)
    (Area.areaf 0 hz) hz (by norm_num) (by norm_num) (by norm_num) (by norm_num) h2 h3 hW
    (by corner hz hz1 (1/2))
    (by corner hz hz1 (71/222))
    (by corner hz hz1 (27/161))
    (by corner hz hz1 (0))
  simpa using this

theorem row_mid (hz : 0 ≤ z) (hz1 : z ≤ 1 / 10) {r W : ℝ} (h2 : 2 ≤ r) (h3 : r ≤ 3)
    (hW : Budget r W) : Good (areaf z) z (1 / 4) (1 / 5) (1 / 2) r (3/5) (3/5) W := by
  have := Good.r_line (a := 3/5) (b := 0) (a' := 3/5) (b' := 0) (θ := 1 / 4) (t := 1 / 5) (κ := 1 / 2)
    (Area.areaf 0 hz) hz (by norm_num) (by norm_num) (by norm_num) (by norm_num) h2 h3 hW
    (by corner hz hz1 (2/5))
    (by corner hz hz1 (42/185))
    (by corner hz hz1 (66/805))
    (by corner hz hz1 (0))
  simpa using this

theorem row_mid2 (hz : 0 ≤ z) (hz1 : z ≤ 1 / 10) {r W : ℝ} (h2 : 2 ≤ r) (h3 : r ≤ 3)
    (hW : Budget r W) : Good (areaf z) z (3 / 4) (1 / 5) (1 / 2) r (3/5) (3/5) W := by
  have := Good.r_line (a := 3/5) (b := 0) (a' := 3/5) (b' := 0) (θ := 3 / 4) (t := 1 / 5) (κ := 1 / 2)
    (Area.areaf 0 hz) hz (by norm_num) (by norm_num) (by norm_num) (by norm_num) h2 h3 hW
    (by corner hz hz1 (2/5))
    (by corner hz hz1 (42/185))
    (by corner hz hz1 (66/805))
    (by corner hz hz1 (0))
  simpa using this

theorem row_third (hz : 0 ≤ z) (hz1 : z ≤ 1 / 10) {r W : ℝ} (h2 : 2 ≤ r) (h3 : r ≤ 3)
    (hW : Budget r W) : Good (areaf z) z (3 / 4) (1 / 5) (1 / 2) r (2/3) (2/3) W := by
  have := Good.r_line (a := 2/3) (b := 0) (a' := 2/3) (b' := 0) (θ := 3 / 4) (t := 1 / 5) (κ := 1 / 2)
    (Area.areaf 0 hz) hz (by norm_num) (by norm_num) (by norm_num) (by norm_num) h2 h3 hW
    (by corner hz hz1 (1/3))
    (by corner hz hz1 (44/259))
    (by corner hz hz1 (4/161))
    (by corner hz hz1 (0))
  simpa using this

theorem row_third2 (hz : 0 ≤ z) (hz1 : z ≤ 1 / 10) {r W : ℝ} (h2 : 2 ≤ r) (h3 : r ≤ 3)
    (hW : Budget r W) : Good (areaf z) z (1) (0) (0) r (2/3) (2/3) W := by
  have := Good.r_line (a := 2/3) (b := 0) (a' := 2/3) (b' := 0) (θ := 1) (t := 0) (κ := 0)
    (Area.areaf 0 hz) hz (by norm_num) (by norm_num) (by norm_num) (by norm_num) h2 h3 hW
    (by corner hz hz1 (1/3))
    (by corner hz hz1 (44/259))
    (by corner hz hz1 (4/161))
    (by corner hz hz1 (0))
  simpa using this

theorem row11_split {r W : ℝ} (h2 : 2 ≤ r) (h3 : r ≤ 3) (hW : Budget r W) :
    Good (areaf (1 / 10)) (1 / 10) 1 0 0 r (1 + (-1 / 22) * r) (1 + (-1 / 22) * r) W := by
  have hz : (0 : ℝ) ≤ 1 / 10 := by norm_num
  exact Good.r_line (Area.areaf 0 hz) hz (by norm_num) (by norm_num) (by norm_num) (by norm_num) h2 h3 hW
    ⟨1/11, by norm_num [Ppair, max_def], by norm_num, by endpoints⟩
    ⟨0, by norm_num [Ppair, max_def], by norm_num, by endpoints⟩
    ⟨0, by norm_num [Ppair, max_def], by norm_num, by endpoints⟩
    ⟨0, by norm_num [Ppair, max_def], by norm_num, by endpoints⟩

theorem row11_one {r W : ℝ} (h2 : 2 ≤ r) (h3 : r ≤ 3) (hW : Budget r W) :
    Good (areaf (1 / 10)) (1 / 10) 1 0 0 r (1 + 0 * r) (1 + (-1 / 11) * r) W := by
  have hz : (0 : ℝ) ≤ 1 / 10 := by norm_num
  exact Good.r_line (Area.areaf 0 hz) hz (by norm_num) (by norm_num) (by norm_num) (by norm_num) h2 h3 hW
    ⟨0, by norm_num [Ppair, max_def], by norm_num, by endpoints⟩
    ⟨0, by norm_num [Ppair, max_def], by norm_num, by endpoints⟩
    ⟨0, by norm_num [Ppair, max_def], by norm_num, by endpoints⟩
    ⟨0, by norm_num [Ppair, max_def], by norm_num, by endpoints⟩

theorem row5_half {r : ℝ} (h2 : 2 ≤ r) (h3 : r ≤ 3) :
    Good (areaF 4 (1 / 4)) (1 / 4) 1 0 0 r (1/2) (1/2) (2 / 5 * (2 - r / 4)) := by
  have g0 : Good (areaF 4 (1 / 4)) (1 / 4) 1 0 0 2 (1/2) (1/2) (3/5) :=
    ⟨1/2, by norm_num [Ppair, max_def], by norm_num, by endpoints⟩
  have g1 : Good (areaF 4 (1 / 4)) (1 / 4) 1 0 0 3 (1/2) (1/2) (1/2) :=
    ⟨0, by norm_num [Ppair, max_def], by norm_num, by endpoints⟩
  obtain ⟨s, h0, h1, e⟩ := exists_lin h2 h3
  have := Good.lin (Area.areaF 4 (by norm_num)) (by norm_num) le_rfl h0 h1 (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) g0 g1
  convert this using 1 <;> (try rw [e]) <;> ring

theorem row5_one {r : ℝ} (h2 : 2 ≤ r) (h3 : r ≤ 3) :
    Good (areaF 4 (1 / 4)) (1 / 4) 1 0 0 r (1) (1) (2 / 5 * (2 - r / 4)) := by
  have g0 : Good (areaF 4 (1 / 4)) (1 / 4) 1 0 0 2 (1) (1) (3/5) :=
    ⟨0, by norm_num [Ppair, max_def], by norm_num, by endpoints⟩
  have g1 : Good (areaF 4 (1 / 4)) (1 / 4) 1 0 0 3 (1) (1) (1/2) :=
    ⟨0, by norm_num [Ppair, max_def], by norm_num, by endpoints⟩
  obtain ⟨s, h0, h1, e⟩ := exists_lin h2 h3
  have := Good.lin (Area.areaF 4 (by norm_num)) (by norm_num) le_rfl h0 h1 (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) g0 g1
  convert this using 1 <;> (try rw [e]) <;> ring

theorem row7_half {r : ℝ} (h2 : 2 ≤ r) (h3 : r ≤ 3) :
    Good (areaF 6 (1 / 6)) (1 / 6) 1 0 0 r (1/2) (1/2) (2 / 7 * (3 - r / 2)) := by
  have g0 : Good (areaF 6 (1 / 6)) (1 / 6) 1 0 0 2 (1/2) (1/2) (4/7) :=
    ⟨1/2, by norm_num [Ppair, max_def], by norm_num, by endpoints⟩
  have g1 : Good (areaF 6 (1 / 6)) (1 / 6) 1 0 0 3 (1/2) (1/2) (3/7) :=
    ⟨0, by norm_num [Ppair, max_def], by norm_num, by endpoints⟩
  obtain ⟨s, h0, h1, e⟩ := exists_lin h2 h3
  have := Good.lin (Area.areaF 6 (by norm_num)) (by norm_num) le_rfl h0 h1 (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) g0 g1
  convert this using 1 <;> (try rw [e]) <;> ring

theorem row7_one {r : ℝ} (h2 : 2 ≤ r) (h3 : r ≤ 3) :
    Good (areaF 6 (1 / 6)) (1 / 6) 1 0 0 r (1) (1) (2 / 7 * (3 - r / 2)) := by
  have g0 : Good (areaF 6 (1 / 6)) (1 / 6) 1 0 0 2 (1) (1) (4/7) :=
    ⟨0, by norm_num [Ppair, max_def], by norm_num, by endpoints⟩
  have g1 : Good (areaF 6 (1 / 6)) (1 / 6) 1 0 0 3 (1) (1) (3/7) :=
    ⟨0, by norm_num [Ppair, max_def], by norm_num, by endpoints⟩
  obtain ⟨s, h0, h1, e⟩ := exists_lin h2 h3
  have := Good.lin (Area.areaF 6 (by norm_num)) (by norm_num) le_rfl h0 h1 (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) g0 g1
  convert this using 1 <;> (try rw [e]) <;> ring

/-! ## The endpoint `x = 1` -/

/-- The prime staircase in terms of `F`: `2 (z + F(r,1)) ≤ (1+z) W`. -/
def Stair (p : ℕ) (z r W : ℝ) : Prop := 2 * (z + areaF (p - 1) z r 1) ≤ (1 + z) * W

theorem stair_of_active {p : ℕ} (hp : 2 ≤ p) {r W : ℝ} (hr : 1 ≤ r) (hz : z * ((p : ℝ) - 1) = 1)
    (h : 2 * (r * Final.stair p (1 / r)) ≤ W) : Stair p z r W := by
  obtain ⟨n, rfl⟩ : ∃ n, p = n + 2 := ⟨p - 2, by omega⟩
  have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hz' : z * ((n : ℝ) + 1) = 1 := by push_cast at hz; linarith
  have hz0 : z = 1 / ((n : ℝ) + 1) := by field_simp; linarith
  have e : r * Final.stair (n + 2) (1 / r) * ((n : ℝ) + 2) =
      1 + ∑ i ∈ range (n + 1), max 0 (1 - ((i : ℝ) + 1) * z * r) := by
    unfold Final.stair
    rw [show n + 2 - 1 = n + 1 by omega, sum_range_succ']
    rw [sum_range_succ (fun i : ℕ => max 0 (1 - ((i : ℝ) + 1) * z * r)), max_eq_left
      (by rw [mul_comm _ z, hz']; linarith : 1 - ((n : ℝ) + 1) * z * r ≤ 0)]
    have e1 : ∀ i : ℕ, max 0 (1 - ((i : ℝ) + 1) * z * r) =
        r * max 0 (1 / r - ((i + 1 : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ)) := by
      intro i
      rw [mul_max_of_nonneg _ _ (by linarith : 0 ≤ r), mul_zero, hz0]
      congr 1
      push_cast; field_simp
    rw [sum_congr rfl fun i _ => e1 i, ← mul_sum]
    have e2 : max 0 (1 / r - ((0 : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ)) = 1 / r := by
      have : 0 ≤ 1 / r := by positivity
      simp
      linarith
    rw [e2]
    push_cast
    field_simp
    ring
  unfold Stair areaF
  rw [show n + 2 - 1 = n + 1 by omega]
  have e3 : 1 + z = z * ((n : ℝ) + 2) := by linarith
  have hzp : 0 ≤ z := by rw [hz0]; positivity
  have := mul_le_mul_of_nonneg_left h (mul_nonneg hzp (by positivity : (0 : ℝ) ≤ (n : ℝ) + 2))
  rw [e3]
  calc _ = z * ((n : ℝ) + 2) * (2 * (r * Final.stair (n + 2) (1 / r))) := by
        linear_combination (-2 * z) * e
    _ ≤ _ := this

theorem stair_thirteen {r W : ℝ} (h2 : 2 ≤ r) (h3 : r ≤ 3) (hW : Budget r W) :
    Stair 13 (1 / 12) r W := by
  obtain ⟨w1, w2, w3⟩ := hW
  obtain ⟨k, hk, e⟩ := exists_sum_pos_part 1 (by positivity : (0 : ℝ) ≤ 1 / 12 * r) 12
  rw [sum_progression] at e
  simp only [← mul_assoc] at e
  unfold Stair areaF
  rw [show 13 - 1 = 12 by rfl, e]
  interval_cases k <;> norm_num <;> linarith

theorem stair_large {p : ℕ} {r W : ℝ} (hz : 0 ≤ z) (hz1 : z ≤ 1 / 16) (h2 : 2 ≤ r) (h3 : r ≤ 3)
    (hW : Budget r W) : Stair p z r W := by
  obtain ⟨w1, w2, w3⟩ := hW
  have hr : 0 < r := by linarith
  have a1 := areaF_le_areaf (N := p - 1) hz hr 1
  have a2 : areaf z r 1 = 1 / (2 * r) - z / 2 + z ^ 2 * r / 8 := by
    unfold areaf
    rw [max_eq_right (by nlinarith)]
    field_simp; ring
  have a3 : z ^ 2 * r ≤ z * (r / 16) := by nlinarith [mul_nonneg hz hr.le]
  -- the chord of `1 / r` on `[a, b]`
  have key : ∀ a b k : ℝ, 0 ≤ k → k * (a * b) = 1 → a ≤ r → r ≤ b →
      1 / (2 * r) ≤ k * (a + b - r) / 2 := by
    intro a b k hk hkab hab hb
    rw [div_le_iff₀ (by positivity)]
    linarith [mul_nonneg hk (mul_nonneg (sub_nonneg.mpr hab) (sub_nonneg.mpr hb))]
  have fin : ∀ c : ℝ, 1 / (2 * r) ≤ c / 2 → c ≤ W → c + (1 + r / 64) / 16 ≤ 17 / 16 * W →
      Stair p z r W := by
    intro c b1 b2 b3
    unfold Stair
    nlinarith [mul_nonneg (by linarith : 0 ≤ 1 - 16 * z) (sub_nonneg.mpr b2),
      mul_nonneg hz (sub_nonneg.mpr b3)]
  rcases le_total r (84 / 37) with h | h
  · exact fin _ (key 2 (84 / 37) (37 / 168) (by norm_num) (by norm_num) h2 h) (by linarith)
      (by linarith)
  · rcases le_total r (60 / 23) with h' | h'
    · exact fin _ (key (84 / 37) (60 / 23) (851 / 5040) (by norm_num) (by norm_num) h h')
        (by linarith) (by linarith)
    · exact fin _ (key (60 / 23) 3 (23 / 180) (by norm_num) (by norm_num) h' h3) (by linarith)
        (by linarith)

/-- (D) at `x = y = 1` is the prime staircase. -/
theorem row_one {p : ℕ} {r W : ℝ} (hz : 0 ≤ z) (hz1 : z ≤ 1 / 10) (h2 : 2 ≤ r) (h3 : r ≤ 3)
    (hW : Budget r W) (hS : Stair p z r W) : Good (areaF (p - 1) z) z 1 0 0 r 1 1 W := by
  have hP : Ppair r 1 ≤ 0 := max_le le_rfl (max_le (by linarith) (by linarith))
  have hl : z + areaF (p - 1) z (r - 1) 1 ≤ (1 + z) * W := by
    obtain ⟨w1, w2, w3⟩ := hW
    have hr : 0 < r - 1 := by linarith
    have a1 := areaF_le_areaf (N := p - 1) hz hr 1
    have a2 : areaf z (r - 1) 1 = 1 / (2 * (r - 1)) - z / 2 + z ^ 2 * (r - 1) / 8 := by
      unfold areaf
      rw [max_eq_right (by nlinarith)]
      field_simp; ring
    have a3 : z ^ 2 * (r - 1) ≤ z * (1 / 5) := by nlinarith [mul_nonneg hz hr.le]
    have a4 : 1 / (2 * (r - 1)) ≤ (4 - r) / 4 := by
      rw [div_le_div_iff₀ (by linarith) (by norm_num)]
      nlinarith
    have b2 : (4 - r) / 4 ≤ W := by
      rcases le_total r (84 / 37) with h | h <;> linarith
    have b3 : (4 - r) / 4 + 21 / 400 ≤ 11 / 10 * W := by
      rcases le_total r (84 / 37) with h | h <;> linarith
    nlinarith [mul_nonneg (by linarith : 0 ≤ 1 - 10 * z) (sub_nonneg.mpr b2),
      mul_nonneg hz (sub_nonneg.mpr b3)]
  have u : ∀ c, areaU (areaF (p - 1) z) z 1 0 1 c = z + areaF (p - 1) z c 1 := by
    intro c; unfold areaU; norm_num
  have m : areaM (areaF (p - 1) z) z r 1 0 0 r = z + areaF (p - 1) z r 1 := by
    unfold areaM; norm_num
  unfold Stair at hS
  refine ⟨0, hP, zero_le_one, ?_⟩
  constructor
  · rw [u]; norm_num; linarith
  · rw [u]; linarith
  · rw [show r - 1 + 1 = r by ring, u, m]; linarith
  · rw [u]; norm_num; rw [m]; linarith

/-! ## Assembly -/

section Final

variable {p : ℕ} {r W : ℝ} {A : Prop} {l v β : ℕ → ℝ}

theorem count_of_good (h : UpperRows p r W A l v β) (hx : 1 / 2 < l 0) {y w : ℝ}
    (hz : z * ((p : ℝ) - 1) = 1) (hy : v 0 ≤ y) (hB : Area (p - 1) z B) (hθ : 0 < θ) (hθ1 : θ ≤ 1)
    (hκ : 0 ≤ κ) (hw : w ≤ W) (g : Good B z θ t κ r (l 0) y w) :
    ∑ i ∈ range p, (l i + v i) ≤ p * W := by
  obtain ⟨P, a, b, e⟩ := g
  refine (two_prefix_dense h.toRows (by have := h.five_le; omega) hx.le hz
    ((Ppair_nonneg _ _).trans a) b hy (fun i j hi hj hij => (h.pair hx i j hi hj hij).trans a)
    hB hθ hθ1 ?_ e).trans (mul_le_mul_of_nonneg_left hw (by positivity))
  linarith [mul_nonneg hκ (by linarith [h.l_le_one 0] : 0 ≤ 1 - l 0)]

/-- `z ≤ 1/10` (that is `p ≥ 11`), `x ≤ 2/3`. -/
theorem large_left (h : UpperRows p r W A l v β) (hx : 1 / 2 < l 0)
    (hz : z * ((p : ℝ) - 1) = 1) (hz0 : 0 ≤ z) (hz1 : z ≤ 1 / 10) (hW : Budget r W)
    (hx2 : l 0 ≤ 2 / 3) : ∑ i ∈ range p, (l i + v i) ≤ p * W := by
  have h2 := h.two_le_r
  have h3 := h.r_le
  have hv := h.v_le_l 0
  have hB := Area.areaf (p - 1) hz0
  rcases le_total (l 0) (3 / 5) with h5 | h5
  · obtain ⟨s, h0, h1, e⟩ := exists_lin hx.le h5
    have g := Good.x_line hB (by norm_num) (by norm_num) h0 h1 (by linarith) (by norm_num)
      (by norm_num) (row_half hz0 hz1 h2 h3 hW) (row_mid hz0 hz1 h2 h3 hW)
    rw [← e] at g
    exact count_of_good h hx hz hv hB (by norm_num) (by norm_num) (by norm_num) le_rfl g
  · obtain ⟨s, h0, h1, e⟩ := exists_lin h5 hx2
    have g := Good.x_line hB (by norm_num) (by norm_num) h0 h1 (by linarith) (by norm_num)
      (by norm_num) (row_mid2 hz0 hz1 h2 h3 hW) (row_third hz0 hz1 h2 h3 hW)
    rw [← e] at g
    exact count_of_good h hx hz hv hB (by norm_num) (by norm_num) (by norm_num) le_rfl g

/-- `p ≥ 11`, `x ≥ 2/3`, when the prime staircase is paid. -/
theorem large_right (h : UpperRows p r W A l v β) (hx : 1 / 2 < l 0)
    (hz : z * ((p : ℝ) - 1) = 1) (hz0 : 0 ≤ z) (hz1 : z ≤ 1 / 10) (hW : Budget r W)
    (hx2 : 2 / 3 ≤ l 0) (hS : Stair p z r W) : ∑ i ∈ range p, (l i + v i) ≤ p * W := by
  have h2 := h.two_le_r
  have h3 := h.r_le
  have hB := Area.areaF (p - 1) hz0
  obtain ⟨s, h0, h1, e⟩ := exists_lin hx2 (h.l_le_one 0)
  have g := Good.x_line hB (by norm_num) le_rfl h0 h1 (by linarith) (by norm_num) (by norm_num)
    ((row_third2 hz0 hz1 h2 h3 hW).of_areaf hz0 (by norm_num) le_rfl (by linarith) (by norm_num))
    (row_one hz0 hz1 h2 h3 hW hS)
  rw [← e] at g
  exact count_of_good h hx hz (h.v_le_l 0) hB (by norm_num) le_rfl le_rfl le_rfl g

/-- `p = 11`, `ν ∈ pG`, `x ≥ 2/3`: short reflection. -/
theorem eleven_right (h : UpperRows 11 r W A l v β) (hA : A) (hx : 1 / 2 < l 0) (hW : Budget r W)
    (hx2 : 2 / 3 ≤ l 0) : ∑ i ∈ range 11, (l i + v i) ≤ (11 : ℕ) * W := by
  have h2 := h.two_le_r
  have h3 := h.r_le
  have hz : (1 / 10 : ℝ) * (((11 : ℕ) : ℝ) - 1) = 1 := by norm_num
  have hB := Area.areaf (11 - 1) (by norm_num : (0 : ℝ) ≤ 1 / 10)
  rcases le_total (l 0) (1 - r / 22) with h5 | h5
  · obtain ⟨s, h0, h1, e⟩ := exists_lin hx2 h5
    have g0 := row11_split h2 h3 hW
    rw [show 1 + -1 / 22 * r = 1 - r / 22 by ring] at g0
    have g := Good.x_line hB (by norm_num) le_rfl h0 h1 (by linarith) (by norm_num)
      (by linarith) (row_third2 (by norm_num) le_rfl h2 h3 hW) g0
    rw [← e] at g
    exact count_of_good h hx hz (h.v_le_l 0) hB (by norm_num) le_rfl le_rfl le_rfl g
  · obtain ⟨s, h0, h1, e⟩ := exists_lin h5 (h.l_le_one 0)
    have g0 := row11_split h2 h3 hW
    have g1 := row11_one h2 h3 hW
    rw [show 1 + -1 / 22 * r = 1 - r / 22 by ring] at g0
    rw [show 1 + 0 * r = 1 by ring] at g1
    have g := Good.x_line hB (by norm_num) le_rfl h0 h1 (by linarith) (by linarith) le_rfl g0 g1
    rw [← e] at g
    refine count_of_good h hx hz ?_ hB (by norm_num) le_rfl le_rfl le_rfl g
    have hs := h.short hA
    push_cast at hs
    rw [max_eq_right (by linarith)] at hs
    have e2 : (1 - s) * (1 - r / 22) + s * (1 + -1 / 11 * r) = 2 - r / 11 - l 0 := by rw [e]; ring
    rw [e2]; linarith

/-- `p = 5`, `ν ∉ pG`. -/
theorem five_dense (h : UpperRows 5 r W A l v β) (hA : ¬ A) (hx : 1 / 2 < l 0) :
    ∑ i ∈ range 5, (l i + v i) ≤ (5 : ℕ) * W := by
  have h2 := h.two_le_r
  have h3 := h.r_le
  have hz : (1 / 4 : ℝ) * (((5 : ℕ) : ℝ) - 1) = 1 := by norm_num
  have hB := Area.areaF (5 - 1) (by norm_num : (0 : ℝ) ≤ 1 / 4)
  have hS := stair_of_active (by norm_num) (by linarith) hz (h.active hA)
  have hw : 2 / 5 * (2 - r / 4) ≤ W := by
    have := sum_le_areaF (by norm_num : 1 ≤ 5 - 1) (by norm_num : (0 : ℝ) ≤ 1 / 4) r 1
    unfold Stair at hS
    norm_num at this hS
    linarith
  obtain ⟨s, h0, h1, e⟩ := exists_lin hx.le (h.l_le_one 0)
  have g := Good.x_line hB (by norm_num) le_rfl h0 h1 (by linarith) (by norm_num) (by norm_num)
    (row5_half h2 h3) (row5_one h2 h3)
  rw [← e] at g
  exact count_of_good h hx hz (h.v_le_l 0) hB (by norm_num) le_rfl le_rfl hw g

/-- `p = 7`, `ν ∉ pG`. -/
theorem seven_dense (h : UpperRows 7 r W A l v β) (hA : ¬ A) (hx : 1 / 2 < l 0) :
    ∑ i ∈ range 7, (l i + v i) ≤ (7 : ℕ) * W := by
  have h2 := h.two_le_r
  have h3 := h.r_le
  have hz : (1 / 6 : ℝ) * (((7 : ℕ) : ℝ) - 1) = 1 := by norm_num
  have hB := Area.areaF (7 - 1) (by norm_num : (0 : ℝ) ≤ 1 / 6)
  have hS := stair_of_active (by norm_num) (by linarith) hz (h.active hA)
  have hw : 2 / 7 * (3 - r / 2) ≤ W := by
    have := sum_le_areaF (by norm_num : 2 ≤ 7 - 1) (by norm_num : (0 : ℝ) ≤ 1 / 6) r 1
    unfold Stair at hS
    norm_num [sum_range_succ] at this hS
    linarith
  obtain ⟨s, h0, h1, e⟩ := exists_lin hx.le (h.l_le_one 0)
  have g := Good.x_line hB (by norm_num) le_rfl h0 h1 (by linarith) (by norm_num) (by norm_num)
    (row7_half h2 h3) (row7_one h2 h3)
  rw [← e] at g
  exact count_of_good h hx hz (h.v_le_l 0) hB (by norm_num) le_rfl le_rfl hw g

end Final

end UpperLarge

open UpperLarge in
/-- **§7.**  The count for a dense bottom layer in the upper window, except `p ∈ {5,7}`, `ν ∈ pG`. -/
theorem upperCount_dense_large : ∀ (p : ℕ) (r W : ℝ) (A : Prop) (l v β : ℕ → ℝ),
    UpperRows p r W A l v β → 1 / 2 < l 0 → (11 ≤ p ∨ ¬ A) →
    ∑ i ∈ Finset.range p, (l i + v i) ≤ p * W := by
  intro p r W A l v β h hx hpA
  have h2 := h.two_le_r
  have h3 := h.r_le
  have hW : Budget r W := Num.W_upper h2 h3 h.env
  have hprime := h.prime
  rcases lt_or_ge p 11 with hp | hp
  · have hA : ¬ A := hpA.resolve_left (by omega)
    have h5 := h.five_le
    have : p = 5 ∨ p = 7 := by interval_cases p <;> first | omega | (exfalso; revert hprime; norm_num)
    rcases this with rfl | rfl
    · exact five_dense h hA hx
    · exact seven_dense h hA hx
  · have hpR : (11 : ℝ) ≤ p := by exact_mod_cast hp
    have hp1 : (0 : ℝ) < (p : ℝ) - 1 := by linarith
    obtain ⟨z, hzd⟩ : ∃ z : ℝ, z = 1 / ((p : ℝ) - 1) := ⟨_, rfl⟩
    have hz : z * ((p : ℝ) - 1) = 1 := by rw [hzd]; field_simp
    have hz0 : 0 ≤ z := by rw [hzd]; positivity
    have hz1 : z ≤ 1 / 10 := by rw [hzd]; exact one_div_le_one_div_of_le (by norm_num) (by linarith)
    rcases le_total (l 0) (2 / 3) with hx2 | hx2
    · exact large_left h hx hz hz0 hz1 hW hx2
    by_cases hA : A
    · rcases Nat.lt_or_ge p 17 with hp' | hp'
      · have : p = 11 ∨ p = 13 := by
          interval_cases p <;> first | omega | (exfalso; revert hprime; norm_num)
        rcases this with rfl | rfl
        · exact eleven_right h hA hx hW hx2
        · have : z = 1 / 12 := by rw [hzd]; norm_num
          subst this
          exact large_right h hx hz hz0 hz1 hW hx2 (stair_thirteen h2 h3 hW)
      · have hpR' : (17 : ℝ) ≤ p := by exact_mod_cast hp'
        have hz2 : z ≤ 1 / 16 := by
          rw [hzd]; exact one_div_le_one_div_of_le (by norm_num) (by linarith)
        exact large_right h hx hz hz0 hz1 hW hx2 (stair_large hz0 hz2 h2 h3 hW)
    · exact large_right h hx hz hz0 hz1 hW hx2
        (stair_of_active (by omega) (by linarith) hz (h.active hA))

end Erdos361.Paper
end
