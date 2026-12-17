module
public import Shortcut.W8.Reduction
public import Shortcut.W8EX.ZeroTop
public import Shortcut.W8UP.Paid2
public import Shortcut.W8T.Model.LowPlug
public import Shortcut.W8LOW.Low.LowCutModel

@[expose] public section


/-!
# The new §8: the statement `Erdos361.Final.CoreJia` from the short proofs

* reduction to reduced models (Prop 8.47): `Shortcut.W8.original_of_reduced_upper`;
* small cutoff (E1): `Shortcut.W8EX.smallCutoffPaid`;
* zero top mass (E6): `Shortcut.W8EX.zeroTopPaid_of_upper`, from the upper window;
* upper window `1/3 ≤ d`: `Shortcut.W8UP.paid_of_upper'`;
* windows below `1/3`: `Shortcut.W8T.Model.below_third`, with the low cut from `Shortcut.W8LOW.Low`.

`original` has the statement of `CoreJiaLive.original` and replaces it in `Erdos361Unconditional`.
-/

set_option autoImplicit false

namespace Shortcut.W8ASM
open CoreJia

/-- Theorem 8.221: every model with `1/3 ≤ d` is paid. -/
theorem upper_paid : ∀ (q ℓ : ℕ) [NeZero q] (X : Model q ℓ), 1 / 3 ≤ X.d → X.Paid :=
  fun _ _ _ X hd => Shortcut.W8UP.paid_of_upper' X hd

/-- Low cut (i): reduced models with `d ≤ 1/8` are paid. -/
theorem lowCutI_holds : Shortcut.W8T.Model.LowCutI := fun _ _ _ _ X hR hd =>
  Shortcut.W8LOW.Low.lowcut_i_model X hR hd

/-- Low cut (ii): half-full indices are at least 25 for `1/8 < d ≤ 1/6`. -/
theorem lowCutII_holds : Shortcut.W8T.Model.LowCutII :=
  fun _ _ _ _ X a ρ hR hu h1 h2 ha had hρ hl H hσ hν y hy =>
    Shortcut.W8LOW.Low.lowcut_ii_model X a ρ hR hu h1 h2 ha had hρ hl H hσ hν y hy

/-- All reduced models with `d < 1/3` are paid. -/
theorem below_third : ∀ (q ℓ : ℕ) [NeZero q] (X : Model q ℓ), Shortcut.W8.Reduced X →
    Shortcut.W8.MinimalBelow q → X.d < 1 / 3 → X.Paid :=
  Shortcut.W8T.Model.below_third lowCutI_holds lowCutII_holds

/-- **The CoreJia statement.** Same statement as `CoreJiaLive.original`. -/
theorem original : Erdos361.Final.CoreJia :=
  Shortcut.W8.original_of_reduced_upper Shortcut.W8EX.smallCutoffPaid
    (Shortcut.W8EX.zeroTopPaid_of_upper upper_paid) upper_paid below_third

end Shortcut.W8ASM

#print axioms Shortcut.W8ASM.original
