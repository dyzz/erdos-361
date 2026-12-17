module
public import ZeroFibre.Arrival
public import ZeroFibre.Socle

@[expose] public section


/-! Extra necessary constraints on the common ACTUAL rays in a critical trio.
This file does not assume the draft's full structural extraction theorem. -/
noncomputable section
open Set
open scoped Pointwise
namespace Erdos361.CriticalWindow
open Erdos361.ZeroFibre
variable {Q : Type*} [Fintype Q] [AddCommGroup Q] [DecidableEq Q]
    {Ω : Q → Set ℝ} {nu : Q}

def sumPower (R : Finset Q) : ℕ → Finset Q
  | 0 => 0
  | n+1 => R + sumPower R n

@[simp] theorem sumPower_one (R : Finset Q) : sumPower R 1 = R := by
  simp [sumPower]








end Erdos361.CriticalWindow
