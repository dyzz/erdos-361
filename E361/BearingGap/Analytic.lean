module
public import BearingGap.Profile
public import W0Lean.TerminalMass

@[expose] public section


/-! Small-root analysis for the original-window profile. -/
noncomputable section
open Set MeasureTheory
namespace Erdos361.BearingGap
variable {a : ℝ} {G : ℝ → ℝ}
def win (a : ℝ) (G : ℝ → ℝ) (t : ℝ) : ℝ := (G t-G (t-a))/a

theorem Profile.monotone (p : Profile a G) : Monotone G := by
  intro x y h
  have hh := p.mono x y h
  linarith


theorem win_nonneg (p : Profile a G) (t : ℝ) : 0 ≤ win a G t := by
  apply div_nonneg _ p.a_pos.le
  exact sub_nonneg.mpr (p.monotone (by linarith [p.a_pos]))












end Erdos361.BearingGap
