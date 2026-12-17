module
public import Shortcut.W8LOW.P8.CheckRow

@[expose] public section


/-! # W8LOW: `prop:cj-unirec` (old 8.158) and `rem:cj-unirec-ell7` (old 8.184 row) — no window system survives
the rows of `p8final`

`Sys C M L H B u h U wf Fs` collects the window/score facts of the proof of 8.158 (s8.8.txt) for an unpaid model
in normalised units; deriving them from a model is the analytic part (§8.7) and is *not* done here. -/

set_option autoImplicit false

namespace Shortcut.W8LOW.P8

/-- **8.158, table rows**: for each of the 11 parameter rows `(Q_0, H, B, L)` no window system exists. -/
theorem p8_rows : ∀ r ∈ rows, ∀ C : Coef, mkCoef r.1 r.2.2.2 (floorN r.2.1) = some C →
    ∀ (u h U : ℝ) (wf Fs : ℝ → ℝ), ¬ Sys C r.1 r.2.2.2 (r.2.1 : ℝ) (r.2.2.1 : ℝ) u h U wf Fs := by
  intro r hr C hC u h U wf Fs S
  have hall := allRowsOK_ok
  unfold allRowsOK at hall
  rw [List.all_eq_true] at hall
  exact row_sound (hall r hr) hC S (by
    have := le_trans S.one_le_u S.u_le_U
    exact_mod_cast this)

/-- **8.184's additional row** `(Q_0,H,B,L) = (16, 1628/511, 104/511, 7)` for `U ≥ 2`. -/
theorem p8_extra : ∀ C : Coef, mkCoef 16 7 (floorN (1628 / 511)) = some C →
    ∀ (u h U : ℝ) (wf Fs : ℝ → ℝ), 2 ≤ U →
      ¬ Sys C 16 7 ((1628 / 511 : ℚ) : ℝ) ((104 / 511 : ℚ) : ℝ) u h U wf Fs := by
  intro C hC u h U wf Fs hU S
  exact row_sound extraRowOK_ok hC S (by exact_mod_cast hU)

/-- name used by W8T: `prop:cj-unirec` (11 rows) -/
alias unified_window := p8_rows

/-- name used by W8T: `rem:cj-unirec-ell7` (the `ℓ = 7` row, `U ≥ 2`) -/
alias unified_window_ell7 := p8_extra

end Shortcut.W8LOW.P8

#print axioms Shortcut.W8LOW.P8.unified_window
#print axioms Shortcut.W8LOW.P8.unified_window_ell7
#print axioms Shortcut.W8LOW.P8.p8_rows
#print axioms Shortcut.W8LOW.P8.p8_extra
