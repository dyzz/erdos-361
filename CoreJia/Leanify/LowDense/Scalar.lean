module
public import Erdos361Final.Statement

@[expose] public section

-- cj_merge: transitive imports that the original version of a replaced module brought

/-!
# Scalar inequalities for the dense quarter theorem (round 12 §3, §5–§7)
-/

set_option autoImplicit false
noncomputable section

namespace Leanify.LowDense
open Erdos361.Final Erdos361.W0Contract MeasureTheory

/-- Ray exit: `R_I` is a partial sum of the staircase. -/
theorem ray_le_stair {m I : ℕ} (hm : 1 ≤ m) (hI : I + 1 ≤ m) {d : ℝ} (_hd : 0 ≤ d) :
    ((I : ℝ) + 1) * d - (I : ℝ) * ((I : ℝ) + 1) / (2 * (m : ℝ)) ≤
      ((m : ℝ) + 1) * stair (m + 1) d := by
  have hmR : (0:ℝ) < m := by exact_mod_cast hm
  unfold stair
  have hc : ((m + 1 : ℕ) : ℝ) = (m:ℝ) + 1 := by push_cast; ring
  simp only [Nat.add_sub_cancel, hc]
  rw [mul_div_cancel₀ _ (by positivity)]
  have hsub : Finset.range (I+1) ⊆ Finset.range m := Finset.range_subset_range.mpr hI
  calc ((I : ℝ) + 1) * d - (I : ℝ) * ((I : ℝ) + 1) / (2 * (m : ℝ))
      = ∑ j ∈ Finset.range (I+1), (d - (j:ℝ)/m) := by
        rw [Finset.sum_sub_distrib, ← Finset.sum_div]
        have h2n := Finset.sum_range_id_mul_two (I+1)
        simp only [Nat.add_sub_cancel] at h2n
        have h2 : (∑ j ∈ Finset.range (I+1), (j:ℝ)) * 2 = ((I:ℝ)+1) * I := by
          have := congrArg (Nat.cast (R := ℝ)) h2n
          push_cast at this
          linarith
        simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        push_cast
        field_simp
        linarith
    _ ≤ ∑ j ∈ Finset.range (I+1), max 0 (d - (j:ℝ)/m) :=
        Finset.sum_le_sum fun j _ => le_max_right _ _
    _ ≤ ∑ j ∈ Finset.range m, max 0 (d - (j:ℝ)/m) :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => le_max_left _ _)















end Leanify.LowDense
