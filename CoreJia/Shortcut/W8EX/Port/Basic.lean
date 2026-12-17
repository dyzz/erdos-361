module
-- W8EX port: verbatim copy of `CoreJia.Basic` (port436), module/namespace renamed (tools/port.py).
public import CoreJia.Contract

@[expose] public section

namespace CoreJia
end CoreJia
-- cj_merge: transitive imports that the original version of a replaced module brought

@[expose] public section


noncomputable section
open Set MeasureTheory
open scoped BigOperators
namespace Shortcut.W8EX.CoreJia
open _root_.CoreJia
open Model
open Erdos361.Final Erdos361.W0Contract Erdos361.W0Foundations

theorem intervalMass_subset {A B : Set ℝ} (h : A ⊆ B) (d : ℝ) :
    intervalMass A d ≤ intervalMass B d := by
  exact ENNReal.toReal_mono (intervalMass_lt_top B d).ne
    (measure_mono (Set.inter_subset_inter_left _ h))

theorem prefixMass_subset {Q : Type*} [Fintype Q] [AddCommGroup Q]
    {A B : Q → Set ℝ} (h : ∀ g, A g ⊆ B g) (d : ℝ) :
    prefixMass A d ≤ prefixMass B d := by
  unfold prefixMass
  exact div_le_div_of_nonneg_right
    (Finset.sum_le_sum fun g _ => intervalMass_subset (h g) d) (Nat.cast_nonneg _)

variable {q ℓ : ℕ} [NeZero q] (X : Model q ℓ)


theorem score_le_bottom (x : ℝ) : X.score x ≤ prefixMass (X.layers 0) x := by
  unfold score layerMass
  have hn : (0 : ℝ) < ((ℓ - 1 + 1 : ℕ) : ℝ) := by positivity
  apply (div_le_iff₀ hn).mpr
  calc
    (∑ i ∈ Finset.range (ℓ - 1 + 1), prefixMass (X.layers i) x)
      ≤ ∑ _i ∈ Finset.range (ℓ - 1 + 1), prefixMass (X.layers 0) x := by
        apply Finset.sum_le_sum
        intro i hi
        apply prefixMass_subset
        intro g
        exact X.valid.nested 0 i (Nat.zero_le _) (by simpa using Nat.le_of_lt_succ (Finset.mem_range.mp hi)) g
    _ = prefixMass (X.layers 0) x * ((ℓ - 1 + 1 : ℕ) : ℝ) := by
      simp [mul_comm]


theorem topMass_nonneg : 0 ≤ X.topMass := prefixMass_nonneg _ _




theorem paid_of_stair_dominates (h : X.score X.d ≤ stair ℓ X.d) : X.Paid :=
  h.trans (le_max_left _ _)

end Shortcut.W8EX.CoreJia
