module
public import OwnSafeQuotientV2

@[expose] public section


set_option autoImplicit false
noncomputable section
open Set
namespace OwnSafeQuotient
open Erdos361.Final Erdos361.W0Contract Erdos361.A5Payment Erdos361.A5H


theorem layerMass_le_bottom {Q : Type*} [Fintype Q] [AddCommGroup Q]
    {η : Q} {D : ℕ → Q → Set ℝ} (hD : Layered 4 η D) (d : ℝ) :
    layerMass 4 D d≤prefixMass (D 0) d := by
  have hh : (∑ i∈Finset.range 5,prefixMass (D i) d)≤5*prefixMass (D 0) d := by
    calc
      _ ≤ ∑ _i∈Finset.range 5,prefixMass (D 0) d := by
        apply Finset.sum_le_sum
        intro i hi
        exact prefixMass_layer_mono hD (Nat.zero_le i)
          (by have hh := Finset.mem_range.mp hi; omega) d
      _ = _ := by simp
  change (∑ i∈Finset.range 5,prefixMass (D i) d)/5≤_
  linarith

theorem bottom_missing_paid {n : ℕ} [NeZero n]
    {η : ZMod n} {D : ℕ → ZMod n → Set ℝ}
    (hD : Layered 4 η D) (ih : SmallerUpper (5*n))
    (hmiss : (1:ℝ)∉D 0 η) {d : ℝ} (hd : 0<d) (hdhalf : d≤1/2) :
    layerMass 4 D d≤max (stair 5 d) (cyclicCandidate n η.val d) := by
  have hO : TargetAdmissible (D 0) η := {
    nonnegative := hD.nonnegative 0 (by omega)
    closed := hD.closed 0 (by omega)
    origin := hD.origin
    additive := fun g h s t hs ht => zero_additive hD hs ht
    avoids := hmiss }
  have hsmall : n<5*n := by have hn := Nat.pos_of_ne_zero (NeZero.ne n); omega
  exact ((layerMass_le_bottom hD d).trans (ih n hsmall η (D 0) hO d hd hdhalf)).trans
    (le_max_right _ _)

theorem excess_forces_bottom_return {n : ℕ} [NeZero n]
    {η : ZMod n} {D : ℕ → ZMod n → Set ℝ}
    (hD : Layered 4 η D) (ih : SmallerUpper (5*n))
    {d : ℝ} (hd : 0<d) (hdhalf : d≤1/2)
    (hex : max (stair 5 d) (cyclicCandidate n η.val d)<layerMass 4 D d) :
    (1:ℝ)∈D 0 η := by
  by_contra hh
  exact (not_lt_of_ge (bottom_missing_paid hD ih hh hd hdhalf)) hex

#print axioms layerMass_le_bottom
#print axioms bottom_missing_paid
#print axioms excess_forces_bottom_return
end OwnSafeQuotient
