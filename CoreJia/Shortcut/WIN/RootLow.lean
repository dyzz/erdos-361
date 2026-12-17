module
public import Shortcut.WIN.Root
public import Shortcut.WIN.Merge

@[expose] public section


/-! # The WIN root, conditional only on the ordinary 8.56 (`LowCutI`, `LowCutII`) -/

set_option autoImplicit false
namespace Shortcut.WIN
open Erdos361.Final Erdos361.W0Contract

/-- the endpoint `d = 1/3` by W8UP's `upper_window` (Theorem 8.221) -/
theorem thirdEndpoint_of_inputs (hU : Shortcut.W8UP.UpperStab) (hS : Shortcut.W8UP.ScalarRelM1S) :
    ThirdEndpoint := by
  intro q _ ν A hA rad
  have hb := Summit.candidate_budget q ν.val (1 / 3)
  refine Shortcut.W8UP.upper_window hU hS hA le_rfl (by norm_num) hb.env (Prep.div_of_budget hb) ?_
  intro p hp hpq hpν
  rw [ZMod.card] at hpq
  exact absurd (Summit.inMul_of_dvd_val' ν (rad p hp hpq)) hpν

theorem thirdEndpoint : ThirdEndpoint :=
  thirdEndpoint_of_inputs Shortcut.W8UP.Inputs.upperStab Shortcut.W8UP.Inputs.scalarRelM1S


end Shortcut.WIN

#print axioms Shortcut.WIN.radical_of_lowcut
