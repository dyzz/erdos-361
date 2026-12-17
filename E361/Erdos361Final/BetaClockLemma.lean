module
public import Erdos361Final.BetaReturnCarrier
public import W0Lean.PeriodKneser

@[expose] public section


/-!
# The clock lemma: window superadditivity along any root whose label generates the target

Let `(ρ, σ) ∈ Ω` be an actual root with `ρ > 0` and suppose the forbidden label is a natural multiple
of `σ`: `j • σ = nu`.  Project the actual model (not its reflection completion) to the anchor quotient
`(ℝ × Q)/ℤ(ρ,σ)` and lift to the finite root-orbit carrier on the circle of period `|Q| ρ`, exactly as
`BetaReturnCarrier` does for the completed model.  The forbidden point `(1, nu)` has the same image as
`(1 - jρ, 0)`, which lies on the label-`0` circle; every carrier of a window `[0,u]` with `u < 1 + ρ`
misses it.  The rooted Kneser theorem `W0PeriodKneser.borel_missing_axis` then gives

  `W_ρ(x) + W_ρ(y) ≤ W_ρ(x+y)`  for `x, y ≥ 0`, `x + y < 1 + ρ`,  `W_ρ(u) = F(u) - F(u-ρ)`.

For `Q = C_(2^e)` and `nu = 2` the hypothesis `∃ j, j • σ = nu` holds exactly when `σ` is odd or
`σ ≡ 2 (mod 4)`: the least root (when its label is not in `4Q`), the first odd point and the first
`2 mod 4` point are all clocks.  The all-root budget of `BetaAllRootBudget` follows for such clocks by
applying the lemma twice.
-/
noncomputable section
open MeasureTheory Set
open scoped Pointwise
namespace Erdos361.Final.Clock
open Erdos361.W0Contract Erdos361.W0Foundations Erdos361.ZeroFibre
open Erdos361.Final.ReturnProjection Erdos361.Final.ReturnOrbit Erdos361.Final.ReturnCarrier
open Erdos361.W0CircleProjection
variable {Q : Type*} [Fintype Q] [AddCommGroup Q] {Ω : Q → Set ℝ} {nu : Q}

/-! ### Raw projected prefixes and windows of the actual model -/










/-! ### Raw root-orbit carriers -/











/-! ### The clock lemma -/



end Erdos361.Final.Clock
