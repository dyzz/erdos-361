module
public import CoreJia.DenseBirthPrice
public import CoreJia.TriangleBounds

@[expose] public section


@[expose] public section


/-! Exact fixed-layer birth kernels.  The finite triangle is evaluated at
its actual positive cutoff, so reciprocal endpoints retain their zero term.
The final statements concern the unchanged original model and conductor. -/
noncomputable section
open Set
open scoped BigOperators
namespace CoreJia.DenseFixedLow
open Model Erdos361.Final Erdos361.W0Contract Erdos361.W0Foundations
open SmallHoleBudget TriangleBounds DenseBirthPrice

def frameTriangle (m : ℕ) (d : ℝ) : ℝ :=
  d + finiteHoleSum d (1/(m : ℝ)) (m-1)


theorem stair_numerator {ℓ : ℕ} (hℓ : 2 ≤ ℓ) {d : ℝ} (hd : 0 ≤ d) :
    (ℓ : ℝ)*stair ℓ d = frameTriangle (ℓ-1) d := by
  have hne : (ℓ : ℝ) ≠ 0 := by exact_mod_cast (show ℓ ≠ 0 by omega)
  have hlen : ℓ-2+1=ℓ-1 := by omega
  have he : (ℓ : ℝ)*stair ℓ d =
      ∑ j ∈ Finset.range (ℓ-1), max 0 (d-(j : ℝ)/(ℓ-1:ℕ)) := by
    unfold stair
    field_simp
  rw [he, ← hlen, Finset.sum_range_succ']
  simp only [Nat.cast_zero,zero_div,sub_zero,max_eq_right hd]
  rw [hlen]
  unfold frameTriangle finiteHoleSum
  have hn : ℓ-1-1=ℓ-2 := by omega
  rw [hn,add_comm]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  congr 1
  push_cast
  ring







variable {q ℓ : ℕ} [NeZero q]







end CoreJia.DenseFixedLow

#print axioms CoreJia.DenseFixedLow.stair_numerator
