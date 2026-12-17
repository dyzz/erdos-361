module
public import Leanify.LowDense.Rows
public import CoreJia.DenseConductor
public import CoreJia.Mass

@[expose] public section

-- cj_merge: transitive imports that the original version of a replaced module brought

/-!
# The original model provides the rows (round 12 §1)

Reflection conductor `[2g,∞)×H ⊂ D_0`, the top layer, BIRTH and WORD.
-/

set_option autoImplicit false
noncomputable section

namespace Leanify.LowDense
open Erdos361.Final Erdos361.W0Contract MeasureTheory Set
open scoped Pointwise

section Helpers
set_option linter.unusedSectionVars false
variable {Q : Type*} [Fintype Q] [AddCommGroup Q]










end Helpers


end Leanify.LowDense
