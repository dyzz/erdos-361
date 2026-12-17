module
-- W8EX port: verbatim copy of `CoreJia.HalfModelPrefix` (port436), module/namespace renamed (tools/port.py).
public import Shortcut.W8EX.Port.HalfCutoff
public import Shortcut.W8EX.Port.HalfSupport
public import Shortcut.W8EX.Port.DenseConductor
public import CoreJia.HalfRealSeeds
public import Mathlib.Topology.Order.Compact
public import Mathlib.Topology.Instances.ZMod

@[expose] public section

namespace CoreJia
end CoreJia
-- cj_merge: transitive imports that the original version of a replaced module brought

@[expose] public section


/-! Exact P06 transport from the original layered model to the subgroup
spanned by ALL actual bottom-prefix labels, followed by the cyclic grade lift.
There is no quotient of the source labels and no removal of null atoms. -/
noncomputable section
open Set MeasureTheory
open scoped BigOperators Pointwise
namespace Shortcut.W8EX.CoreJia.HalfModelPrefix
open _root_.CoreJia
open Model Erdos361.Final Erdos361.W0Contract Erdos361.W0Foundations
open CoreJia.HalfSupport



variable {q ℓ : ℕ} [NeZero q]









/-- Exact finite sum restriction, with the outside fibres proved empty. -/
theorem layer_sum_restrict (X : Model q ℓ) (H : AddSubgroup (ZMod q)) [Fintype H]
    (hsupport : prefixLabels X ⊆ H) {i : ℕ} (hi : i ≤ ℓ-1) :
    (∑ g : ZMod q, intervalMass (X.layers i g) X.d) =
      ∑ g : H, intervalMass (X.layers i g.val) X.d := by
  classical
  let f : ZMod q → ℝ := fun g => intervalMass (X.layers i g) X.d
  have hz (g : ZMod q) (hg : g ∉ H) : f g = 0 := by
    have he : X.layers i g ∩ Icc 0 X.d = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      intro t ht
      exact hg (hsupport ⟨t, X.valid.nested 0 i (Nat.zero_le _) hi g ht.1, ht.2.2⟩)
    simp [f, intervalMass, he]
  calc
    (∑ g : ZMod q, intervalMass (X.layers i g) X.d)
        = ∑ g ∈ Finset.univ.filter (fun g : ZMod q => g ∈ H), f g := by
      symm
      apply Finset.sum_subset (Finset.filter_subset _ _)
      intro g _ hg
      exact hz g (by simpa using hg)
    _ = ∑ g : H, intervalMass (X.layers i g.val) X.d :=
      Finset.sum_subtype _ (fun g => by simp) f


















end Shortcut.W8EX.CoreJia.HalfModelPrefix



