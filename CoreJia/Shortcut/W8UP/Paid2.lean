module
public import Shortcut.W8UP.Paid
public import Shortcut.W8UP.Inputs

@[expose] public section


/-! # Theorem 8.221 for models, unconditionally

`Shortcut.W8UP.Paid.paid_of_upper` with its two hypotheses discharged by
`Shortcut.W8UP.Inputs.{upperStab, scalarRelM1S}`.  This is the form the two assembly modules
`CoreJiaAssembly_Mg0` and `CoreJiaG1UpperLow` need: they sit below `Leanify.CoreJiaLiveBase`,
where the live assembly discharges the two inputs, so they cannot take them as arguments. -/

set_option autoImplicit false
noncomputable section
open CoreJia

namespace Shortcut.W8UP

variable {q ℓ : ℕ} [NeZero q]

/-- **Theorem 8.221 for models, unconditional.** Every original model with `1/3 ≤ d` is paid. -/
theorem paid_of_upper' (X : Model q ℓ) (hd : 1 / 3 ≤ X.d) : X.Paid :=
  paid_of_upper Inputs.upperStab Inputs.scalarRelM1S X hd


end Shortcut.W8UP
end

#print axioms Shortcut.W8UP.paid_of_upper'
