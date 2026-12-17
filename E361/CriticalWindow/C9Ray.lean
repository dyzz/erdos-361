module
public import CriticalWindow.RayBudget
public import CriticalWindow.LateArrival
public import Mathlib.Data.ZMod.Basic

@[expose] public section


/-! The M=9 full-zero-ray case, with finite word obstructions checked by Lean. -/
noncomputable section
open Set MeasureTheory
namespace Erdos361.CriticalWindow
open Erdos361.ZeroFibre Erdos361.W0Contract Erdos361.W0Foundations

variable {Q : Type*} [Fintype Q] [AddCommGroup Q] [DecidableEq Q]
    {Ω : Q → Set ℝ} {nu : Q}








end Erdos361.CriticalWindow
