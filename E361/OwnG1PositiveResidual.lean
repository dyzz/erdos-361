module
public import OwnG1Residual

@[expose] public section


set_option autoImplicit false
noncomputable section
namespace OwnG1
open Erdos361.Final Erdos361.W0Contract

/-- Nesting bounds the ORIGINAL whole five-layer score, including atoms,
by the bottom prefix mass. No phase, induction or II assumption. -/
theorem layerMass_le_bottom {Q : Type*} [Fintype Q] [AddCommGroup Q]
    {η : Q} {D : ℕ → Q → Set ℝ} (hD : Layered 4 η D) (d : ℝ) :
    layerMass 4 D d≤prefixMass (D 0) d := by
  change (∑ i ∈ Finset.range 5, prefixMass (D i) d)/(5:ℝ)≤prefixMass (D 0) d
  apply (div_le_iff₀ (by norm_num : (0:ℝ)<5)).mpr
  calc
    (∑ i ∈ Finset.range 5, prefixMass (D i) d)
        ≤ ∑ _i ∈ Finset.range 5, prefixMass (D 0) d := by
          apply Finset.sum_le_sum
          intro i hi
          exact Erdos361.A5Payment.prefixMass_layer_mono hD (Nat.zero_le i)
            (by have := Finset.mem_range.mp hi; omega) d
    _ = prefixMass (D 0) d * 5 := by simp [mul_comm]

theorem zero_bottom_paid {n : ℕ} [NeZero n]
    {η : ZMod n} {D : ℕ → ZMod n → Set ℝ} (hD : Layered 4 η D)
    {d : ℝ} (hzero : prefixMass (D 0) d=0) :
    layerMass 4 D d≤max (stair 5 d) (cyclicCandidate n η.val d) := by
  have hm := layerMass_le_bottom hD d
  rw [hzero] at hm
  exact hm.trans ((stair_nonneg 5 d).trans (le_max_left _ _))

theorem ii_excess_forces_positive_residual {n : ℕ} [NeZero n] (h5 : ¬5 ∣ n)
    {η : ZMod n} {D : ℕ → ZMod n → Set ℝ} (hD : Layered 4 η D)
    (ih : Erdos361.A5Payment.SmallerUpper (5*n))
    {d : ℝ} (hd : 0<d) (hdhalf : d≤1/2)
    (hII : ∃ τ : ℝ, τ∈D 4 η ∧ τ<1)
    (hexcess : max (stair 5 d) (cyclicCandidate n η.val d) < layerMass 4 D d) :
    1/3<d ∧ (2 ∣ n ∨ 13/28<d) ∧ 0<prefixMass (D 0) d ∧ prefixMass (D 0) d<d/2 := by
  obtain ⟨hl,hw,hm⟩ := ii_excess_forces_residual h5 hD ih hd hdhalf hII hexcess
  have hp : 0<layerMass 4 D d :=
    lt_of_le_of_lt ((stair_nonneg 5 d).trans (le_max_left _ _)) hexcess
  exact ⟨hl,hw,hp.trans_le (layerMass_le_bottom hD d),hm⟩

#print axioms layerMass_le_bottom
#print axioms zero_bottom_paid
#print axioms ii_excess_forces_positive_residual
#check @zero_bottom_paid
#check @ii_excess_forces_positive_residual
end OwnG1

