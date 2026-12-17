module
-- W8EX port: verbatim copy of `CoreJia.PaperInterfaces` (port436), module/namespace renamed (tools/port.py).
public import Shortcut.W8EX.Port.Physical

@[expose] public section

namespace CoreJia
end CoreJia

@[expose] public section


/-! Exact first-pass interfaces, NOT proofs of the cited paper results.
No global assumptions are installed. Each use requires an explicit argument.
This is only the named installed union, not the ENTIRE historical union. -/
noncomputable section
namespace Shortcut.W8EX.CoreJia
open _root_.CoreJia
open Model



/-- Source: SMALLEST_WINDOW... §6b, L3 E3(c)+DENSE composition. -/
def ZeroTopMiddle : Prop := ∀ q ℓ [NeZero q] (X : Model q ℓ),
  X.topMass = 0 → 1 / 4 ≤ X.d → X.d ≤ 1 / 3 → X.Paid



/-- Source: 3714, complete original half-cutoff exit. -/
def HalfCutoff : Prop := ∀ q ℓ [NeZero q] (X : Model q ℓ),
  X.d = 1 / 2 → X.Paid

/-- Source: 4077 D, ALL original parameters; deliberately no zero-TOP gate. -/
def DenseSmall : Prop := ∀ q ℓ [NeZero q] (X : Model q ℓ),
  X.d ≤ 1 / 3 → X.d / 2 ≤ X.bottomMass → X.Paid



/-- Concrete remaining predicate AFTER only the installed consumers above.
Not asserted to be inhabited; not the exact complement of all historical payers. -/
structure HardCase {q ℓ : ℕ} [NeZero q] (X : Model q ℓ) : Prop where
  bottom_target : (1 : ℝ) ∈ X.layers 0 X.eta
  positive_top : 0 < X.topMass
  beyond_small : 1 / ((ℓ - 2 : ℕ) : ℝ) < X.d
  below_half : X.d < 1 / 2
  nonscalar : q ≠ 1
  not_fixed : ¬(ℓ = 7 ∧ X.eta = 0 ∧ X.d = 5 / 12)
  not_dense : ¬(X.d ≤ 1 / 3 ∧ X.d / 2 ≤ X.bottomMass)
  above_stair : Erdos361.Final.stair ℓ X.d < X.score X.d
  no_positive_grade_zero : ∀ i, 0 < i → i ≤ ℓ - 1 → ∀ g,
    (0 : ℝ) ∉ X.layers i g


end Shortcut.W8EX.CoreJia
