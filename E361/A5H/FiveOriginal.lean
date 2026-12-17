module
public import A5Payment.CRTCandidate

@[expose] public section


set_option autoImplicit false
noncomputable section
open Set
namespace Erdos361.A5H
open Erdos361.Final Erdos361.W0Contract Erdos361.A5Payment

def fiveRank (z : ZMod 5) : ℕ := z.val

theorem fiveRank_le (z : ZMod 5) : fiveRank z≤4 := by
  fin_cases z <;> decide

theorem fiveRank_add (z w : ZMod 5) :
    fiveRank (z+w)≤min (fiveRank z+fiveRank w) 4 := by
  fin_cases z <;> fin_cases w <;> decide

def fiveObject {Q : Type*} (D : ℕ → Q → Set ℝ) (g : Q×ZMod 5) : Set ℝ :=
  D (fiveRank g.2) g.1

theorem fiveObject_admissible {Q : Type*} [AddCommGroup Q]
    {η : Q} {D : ℕ → Q → Set ℝ} (hD : Layered 4 η D) :
    TargetAdmissible (fiveObject D) (η,4) := by
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro g t ht
    exact hD.nonnegative _ (fiveRank_le _) _ _ ht
  · intro g
    exact hD.closed _ (fiveRank_le _) _
  · simpa [fiveObject,fiveRank] using hD.origin
  · intro g h s t hs ht
    have hh := hD.additive _ _ (fiveRank_le g.2) (fiveRank_le h.2) g.1 h.1 s t hs ht
    exact hD.nested _ _ (fiveRank_add g.2 h.2) (Nat.min_le_right _ _) _ hh
  · change 1∉D (fiveRank (4 : ZMod 5)) η
    have hh : fiveRank (4 : ZMod 5)=4 := by decide
    rw [hh]
    exact hD.avoids

theorem fiveObject_mass {Q : Type*} [Fintype Q]
    (D : ℕ → Q → Set ℝ) (d : ℝ) :
    prefixMass (fiveObject D) d=layerMass 4 D d := by
  classical
  unfold prefixMass layerMass
  rw [Fintype.sum_prod_type,Fintype.card_prod]
  have hz (g : Q) : (∑ z : ZMod 5,intervalMass (fiveObject D (g,z)) d)=
      ∑ i∈Finset.range 5,intervalMass (D i g) d := by
    have he := Equiv.sum_comp (ZMod.finEquiv 5).toEquiv
      (fun z => intervalMass (fiveObject D (g,z)) d)
    rw [←he]
    simp only [Fin.sum_univ_succ,Finset.sum_range_succ,Finset.sum_range_zero]
    change intervalMass (D 0 g) d+(intervalMass (D 1 g) d+
      (intervalMass (D 2 g) d+(intervalMass (D 3 g) d+
        (intervalMass (D 4 g) d+0))))=_
    ring
  simp_rw [hz]
  rw [Finset.sum_comm]
  simp only [ZMod.card,Nat.cast_mul,Nat.cast_ofNat]
  simp only [prefixMass]
  norm_num only at *
  simp_rw [div_eq_mul_inv,Finset.sum_mul]
  simp only [mul_inv_rev]
  apply Finset.sum_congr rfl
  intro i hi
  apply Finset.sum_congr rfl
  intro g hg
  ring

def fiveCyclic {n : ℕ} [NeZero n] (hcop : Nat.Coprime n 5)
    (D : ℕ → ZMod n → Set ℝ) : ZMod (n*5) → Set ℝ :=
  fun g => fiveObject D (ZMod.chineseRemainder hcop g)

theorem fiveCyclic_admissible {n : ℕ} [NeZero n] (hcop : Nat.Coprime n 5)
    {η : ZMod n} {D : ℕ → ZMod n → Set ℝ} (hD : Layered 4 η D) :
    TargetAdmissible (fiveCyclic hcop D)
      ((ZMod.chineseRemainder hcop).symm (η,4)) :=
  admissible_pullback (ZMod.chineseRemainder hcop).toAddEquiv (fiveObject_admissible hD)

theorem fiveCyclic_mass {n : ℕ} [NeZero n] (hcop : Nat.Coprime n 5)
    (D : ℕ → ZMod n → Set ℝ) (d : ℝ) :
    prefixMass (fiveCyclic hcop D) d=layerMass 4 D d :=
  (prefix_pullback (ZMod.chineseRemainder hcop).toAddEquiv (fiveObject D) d).trans
    (fiveObject_mass D d)


/-- The actual H outlet has the original P3 price, not necessarily P5. -/
theorem active_three_price {n : ℕ} {η : ZMod n} {d : ℝ} (hd : 0≤d)
    (hn3 : 3∣n) (hη3 : ¬3∣η.val) :
    d/3≤max (stair 5 d) (cyclicCandidate n η.val d) :=
  (divisor_price_le_candidate hd (by norm_num) hn3 hη3).trans (le_max_right _ _)

#print axioms fiveCyclic_admissible
#print axioms fiveCyclic_mass
#print axioms active_three_price
end Erdos361.A5H
