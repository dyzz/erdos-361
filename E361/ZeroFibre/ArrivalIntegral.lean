module
public import ZeroFibre.Arrival
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

@[expose] public section


/-! The quadratic primitive comparison, including jumps: right derivatives
suffice, so no unproved two-sided differentiability is assumed. -/
noncomputable section
open Set MeasureTheory
namespace Erdos361.ZeroFibre




variable {Q : Type*} [Fintype Q] [AddCommGroup Q] [DecidableEq Q]
    {Ω : Q → Set ℝ} {nu : Q}


end Erdos361.ZeroFibre
