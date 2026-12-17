module

public import CoreJia.HalfGap
public import CoreJia.RealReflection

@[expose] public section





/-! Actual finite words and interval seeds for the half-cutoff proof.
The gap bound is obtained from the same physical source mass. -/

noncomputable section
open Set MeasureTheory
open scoped Pointwise BigOperators
namespace CoreJia.HalfRealSeeds
open RealFiniteGrowth RealReflection HalfGap
variable {Q : Type*} [Fintype Q] [AddCommGroup Q]














end CoreJia.HalfRealSeeds

