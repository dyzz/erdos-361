module
-- W8EX port: verbatim copy of `CoreJia.FinitePrefix` (port436), module/namespace renamed (tools/port.py).
public import CoreJia.RealReflection
public import W0Lean.Foundations

@[expose] public section

namespace CoreJia
end CoreJia
-- cj_merge: transitive imports that the original version of a replaced module brought

@[expose] public section


/-! Quantitative prefix tools for actual finite-label sources. These preserve
the original counting normalization and require actual nonempty anchors when
using growth. No layered or ordinary conclusion is assumed. -/

noncomputable section
open Set MeasureTheory
open scoped Pointwise BigOperators
namespace Shortcut.W8EX.CoreJia.FinitePrefix
open _root_.CoreJia
open Erdos361.W0Contract Erdos361.W0Foundations
open RealFiniteGrowth RealReflection

variable {Q : Type*} [Fintype Q] [AddCommGroup Q]

omit [AddCommGroup Q] in
theorem actual_point_of_prefix_pos (A : Q → Set ℝ) {d : ℝ}
    (hp : 0 < prefixMass A d) : ∃ g t, t ∈ A g ∧ t ∈ Icc 0 d := by
  classical
  by_contra hn
  have he (g : Q) : A g ∩ Icc 0 d = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro t ht
    exact hn ⟨g,t,ht.1,ht.2⟩
  have hz : prefixMass A d = 0 := by simp [prefixMass,intervalMass,he]
  linarith

/-- An absent actual reflected target bounds the complete original prefix. -/
theorem reflection_prefix_le (A : Q → Set ℝ)
    (hAm : ∀ g, MeasurableSet (A g)) {b : ℝ} (hb : 0 ≤ b) {η : Q}
    (hmiss : b ∉ sumset A A η) : prefixMass A b ≤ b / 2 := by
  classical
  by_contra hn
  let B : Q → Set ℝ := fun g => A g ∩ Icc 0 b
  have hBm (g : Q) : MeasurableSet (B g) := (hAm g).inter measurableSet_Icc
  have hlarge : b-0 < mass B + mass B := by
    change b-0 < prefixMass A b + prefixMass A b
    linarith
  have hactual : b ∈ sumset B B η := by
    apply reflection_of_mass_gt B B hBm hBm hb
      (fun g t ht => ht.2) ?_ hlarge
    intro g t ht
    have ht' : 0 ≤ b-t ∧ b-t ≤ b := ht.2
    constructor <;> linarith
  obtain ⟨g,s,hs,t,ht,hst⟩ := Set.mem_iUnion.mp hactual
  exact hmiss (Set.mem_iUnion.mpr ⟨g,s,hs.1,t,ht.1,hst⟩)


end Shortcut.W8EX.CoreJia.FinitePrefix

