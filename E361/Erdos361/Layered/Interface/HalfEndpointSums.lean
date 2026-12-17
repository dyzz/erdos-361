module

public import Erdos361.Layered.Interface.HalfEndpointLift

@[expose] public section





/-! Actual two- and three-fold endpoint gains.  The source is the original
compact family, with actual points at (0,0) and (h,σ).  All masses keep the
original finite-label denominator. -/
noncomputable section
open Set MeasureTheory
open scoped Pointwise BigOperators
namespace CoreJia.HalfEndpointSums
open Erdos361.W0RootOrbit Erdos361.W0CarrierAlgebra Erdos361.W0AnchorProjection
open CoreJia.HalfActualBridge CoreJia.HalfEndpointLift CoreJia.RealFiniteGrowth
variable {Q : Type*} [Fintype Q] [AddCommGroup Q]














/-- A full actual carrier has quotient mass exactly h in the original label
normalization, independently of the finite covering degree. -/
theorem quotientMass_of_full {T h : ℝ} [Fact (0 < T)] (σ : Q) {n : ℕ}
    (hn : 0 < n) (hnT : (n : ℝ)*h = T) (A : Q → Set ℝ)
    (hfull : ∀ q, circleOrbit T A h σ n q = univ) :
    quotientMass T A h σ n = h := by
  have hnR : (n:ℝ) ≠ 0 := ne_of_gt (Nat.cast_pos.mpr hn)
  have hcard : (Fintype.card Q:ℝ) ≠ 0 := ne_of_gt (Nat.cast_pos.mpr Fintype.card_pos)
  unfold quotientMass
  simp_rw [hfull, AddCircle.measure_univ, ENNReal.toReal_ofReal (le_of_lt (Fact.out : 0<T))]
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [← hnT]
  field_simp



end CoreJia.HalfEndpointSums

#print axioms CoreJia.HalfEndpointSums.quotientMass_of_full
