module
public import Erdos361.Paper.Window.Basic

@[expose] public section


/-!
# §5: the statements of the corner estimates

`Row L D e B N`: the corner `D` of a segment with left end `e`, in the unit `1/L`, when `D` splits
into `N` windows of length `a` (and a rest).  `LowCorners`: the corners `t_m`, `m = n - 3 ≥ 4`.
-/

set_option autoImplicit false
noncomputable section
namespace Erdos361.Paper.Window

/-- The corners `D = n/((n-1)(n-2))`, `B = 1/((n-1)(n-2))`, `n ≥ 7`, in the unit `1/L`. -/
def LowCorners (L : ℝ) (G : ℝ → ℝ) : Prop :=
  ∀ n : ℕ, 7 ≤ n → G (L * (n / ((n - 1) * (n - 2)))) ≤ L * (1 / ((n - 1) * (n - 2)))

/-- The corner bound `G D ≤ B` for `N = ⌊D/a⌋`; the bound at `e` is known from the previous row. -/
def Row (L D e B : ℝ) (N : ℕ) : Prop :=
  ∀ (a : ℝ) (G : ℝ → ℝ) (T : Set ℝ), Win L a G T → LowCorners L G → G e ≤ B →
    N * a ≤ D → D ≤ (N + 1) * a → G D ≤ B

/-- **(Z2)**: `x = N a + r`, `0 ≤ r ≤ a`, `p x ≤ L`, `a ≤ u ≤ a + r`. -/
def Z2 (L a : ℝ) (G : ℝ → ℝ) : Prop :=
  ∀ (N p : ℕ) (x u : ℝ), 2 ≤ N → 0 < p → N * a ≤ x → x ≤ (N + 1) * a → p * x ≤ L →
    a ≤ u → u ≤ x - (N - 1) * a →
    p * (p - (p - 1) / N) * G x ≤ G (p * x) - G (p * u) + p * G u

theorem LowCorners.scale {L c : ℝ} {G : ℝ → ℝ} (hc : 0 < c) (h : LowCorners L G) :
    LowCorners (c * L) (fun t => c * G (t / c)) := by
  intro n hn
  have := mul_le_mul_of_nonneg_left (h n hn) hc.le
  change c * G (c * L * _ / c) ≤ _
  rw [mul_assoc, mul_div_cancel_left₀ _ hc.ne', mul_assoc]
  exact this

/-- Rows do not depend on the unit. -/
theorem Row.scale {L D e B c : ℝ} {N : ℕ} (hc : 0 < c) (h : Row (c * L) (c * D) (c * e) (c * B) N) :
    Row L D e B N := by
  intro a G T hw hl he h1 h2
  have e1 : ∀ t : ℝ, c * t / c = t := fun t => mul_div_cancel_left₀ _ hc.ne'
  have := h (c * a) _ _ (hw.scale hc) (hl.scale hc)
    (by change c * G (c * e / c) ≤ _; rw [e1]; exact mul_le_mul_of_nonneg_left he hc.le)
    (by nlinarith) (by nlinarith)
  change c * G (c * D / c) ≤ _ at this
  rw [e1] at this
  exact le_of_mul_le_mul_left this hc

end Erdos361.Paper.Window
end
