module
public import W0Lean.WindowIntegral

@[expose] public section


/-! The terminal-window mass estimate, proved by two explicit integral bounds. -/
noncomputable section
open MeasureTheory Set
namespace Erdos361.W0TerminalMass
open Erdos361.W0Contract Erdos361.W0Completion Erdos361.W0Foundations
open Erdos361.W0WindowEstimates Erdos361.W0WindowIntegral

/-- A monotone 1-Lipschitz profile lies above its initial value and its terminal
slope-one cone. Integrating the two pieces proves the required sharp bound. -/
theorem terminal_integral_lower {G : ℝ → ℝ} (hc : Continuous G) (hm : Monotone G)
    (hl : ∀ x y,x≤y → G y≤G x+(y-x)) {a : ℝ} (ha : 0≤a) (d : ℝ) :
    a*G (d-a)+(G d-G (d-a))^2/2≤∫ t in d-a..d,G t := by
  let w := G d-G (d-a)
  have hw0 : 0≤w := sub_nonneg.mpr (hm (by linarith : d-a≤d))
  have hwa : w≤a := by have hh := hl (d-a) d (by linarith); dsimp [w]; linarith
  have hleft := intervalIntegral.integral_mono_on (μ := volume) (show d-a≤d-w by linarith)
    (intervalIntegrable_const (c := G (d-a))) (hc.intervalIntegrable (d-a) (d-w))
    (fun t ht => hm ht.1)
  have hright := intervalIntegral.integral_mono_on (μ := volume) (show d-w≤d by linarith)
    ((continuous_const.add continuous_id).intervalIntegrable (d-w) d)
    (hc.intervalIntegrable (d-w) d) (show ∀ t∈Icc (d-w) d,G d-d+t≤G t from by
      intro t ht
      have hh := hl t d ht.2
      linarith)
  have hsum := intervalIntegral.integral_add_adjacent_intervals
    (hc.intervalIntegrable (μ := volume) (d-a) (d-w)) (hc.intervalIntegrable (d-w) d)
  change (∫ t in d-w..d,G d-d+t)≤∫ t in d-w..d,G t at hright
  rw [intervalIntegral.integral_add (f := fun _ : ℝ => G d-d) (g := fun t : ℝ => t)
    (intervalIntegrable_const (c := G d-d)) (continuous_id.intervalIntegrable _ _),
    integral_id] at hright
  simp only [intervalIntegral.integral_const,smul_eq_mul] at hleft hright
  dsimp only [w] at *
  nlinarith

variable {Q : Type*} [Fintype Q] [AddCommGroup Q] {Ω : Q → Set ℝ}

/-- The actual prefix mass differs from the integrated window by at most the
terminal concentration term a*(z-z²/2), z being the actual window density. -/
theorem terminal_mass_bound (hΩ : Admissible Ω) {a : ℝ} (ha : 0<a) (d : ℝ) :
    prefixMass (completed Ω) d-windowIntegral Ω a d≤
      a*(normalizedWindow Ω a d-(normalizedWindow Ω a d)^2/2) := by
  have hi := terminal_integral_lower (mass_continuous hΩ) (fun _ _ h => prefixMass_mono _ h)
    (fun _ _ h => prefixMass_lipschitz _ h) ha.le d
  rw [← window_integral_strip hΩ ha d] at hi
  have he : a*normalizedWindow Ω a d=
      prefixMass (completed Ω) d-prefixMass (completed Ω) (d-a) := by
    unfold normalizedWindow
    rw [mul_div_cancel₀ _ ha.ne']
  rw [← he] at hi
  have hmul := congrArg (fun x : ℝ => a*x) he
  have hp : 0≤a*(a*(normalizedWindow Ω a d-(normalizedWindow Ω a d)^2/2)-
      (prefixMass (completed Ω) d-windowIntegral Ω a d)) := by nlinarith
  exact sub_nonneg.mp ((mul_nonneg_iff_of_pos_left ha).mp hp)

end Erdos361.W0TerminalMass
