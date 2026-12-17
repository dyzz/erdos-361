module
public import CoreJia.RealReflection
public import W0Lean.Foundations

@[expose] public section

-- cj_merge: transitive imports that the original version of a replaced module brought

@[expose] public section


/-! Quantitative prefix tools for actual finite-label sources. These preserve
the original counting normalization and require actual nonempty anchors when
using growth. No layered or ordinary conclusion is assumed. -/

noncomputable section
open Set MeasureTheory
open scoped Pointwise BigOperators
namespace CoreJia.FinitePrefix
open Erdos361.W0Contract Erdos361.W0Foundations
open RealFiniteGrowth RealReflection

variable {Q : Type*} [Fintype Q] [AddCommGroup Q]




end CoreJia.FinitePrefix

