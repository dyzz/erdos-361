module
public import CoreJia.Mass
public import ProFocusContract

@[expose] public section

-- cj_merge: transitive imports that the original version of a replaced module brought

@[expose] public section
set_option autoImplicit false
noncomputable section

namespace CoreJiaG2WindowPropagation
open CoreJia CoreJia.Model Erdos361.Final Erdos361.W0Contract Erdos361.W0Foundations
open Erdos361.W0AllCorners Erdos361.W0Propagation
open CoreJia.TriangleBounds CoreJia.DenseFixedLow

variable {q ℓ : ℕ} [NeZero q]





private theorem stair_le_of_denominator {p : ℕ} {m d B : ℝ} (hp : 2 ≤ p)
    (hm : 0 < m) (hn : m ≤ ((p - 1 : ℕ) : ℝ)) (hd : 0 ≤ d)
    (hB : d^2/2 ≤ B) (hbudget : d/2 + 1/(8*m) ≤ B + m*(B-d^2/2)) :
    stair p d ≤ B := by
  let N : ℝ := ((p - 1 : ℕ) : ℝ)
  have hmN : m ≤ N := hn
  have hN : 0 < N := hm.trans_le hmN
  have hstair := stair_numerator hp hd
  have hTriangle := scaled_triangle_bound (d := d) (T := 1) (m := N)
    (by norm_num) hN (p-1-1)
  have hrecip : 1/(8*N) ≤ 1/(8*m) :=
    one_div_le_one_div_of_le (by positivity) (by linarith only [hmN])
  have hmono := mul_le_mul_of_nonneg_right hmN (sub_nonneg.mpr hB)
  have hpR : (p : ℝ) = N+1 := by
    dsimp [N]
    exact_mod_cast (show p = p-1+1 by omega)
  have hpPos : 0 < (p : ℝ) := by exact_mod_cast (show 0 < p by omega)
  apply (mul_le_mul_iff_right₀ hpPos).mp
  rw [hstair, hpR]
  unfold frameTriangle
  change d + CoreJia.SmallHoleBudget.finiteHoleSum d (1/N) (p-1-1) ≤ (N+1)*B
  nlinarith only [hTriangle,hrecip,hmono,hbudget]












end CoreJiaG2WindowPropagation

