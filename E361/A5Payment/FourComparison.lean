module
public import A5Payment.Reflection
public import Mathlib.Data.ZMod.Basic

@[expose] public section


set_option autoImplicit false
noncomputable section
open Set
namespace Erdos361.A5Payment
open Erdos361.Final Erdos361.W0Contract
variable {Q R : Type*} [Fintype Q] [Fintype R] [AddCommGroup Q] [AddCommGroup R]

/-- Transport an entire physical object, rather than only its positive mass. -/
theorem admissible_pullback (e : Q ≃+ R) {A : R → Set ℝ} {ζ : R}
    (hA : TargetAdmissible A ζ) : TargetAdmissible (fun g => A (e g)) (e.symm ζ) := by
  refine ⟨?_,?_,?_,?_,?_⟩
  · exact fun g t ht => hA.nonnegative (e g) t ht
  · exact fun g => hA.closed (e g)
  · simpa using hA.origin
  · intro g h s t hs ht
    simpa using hA.additive (e g) (e h) s t hs ht
  · simpa using hA.avoids

theorem prefix_pullback (e : Q ≃+ R) (A : R → Set ℝ) (d : ℝ) :
    prefixMass (fun g => A (e g)) d=prefixMass A d := by
  unfold prefixMass
  rw [Fintype.card_congr e.toEquiv]
  congr 1
  exact Equiv.sum_comp e.toEquiv (fun g => intervalMass (A g) d)

/-- The four-label comparison has precisely the original layer mass stated in
its paper proof, with no subgroup normalization change. -/
theorem fourObject_mass {D : ℕ → Q → Set ℝ} (d : ℝ) :
    prefixMass (fourObject D) d =
      (prefixMass (D 0) d+2*prefixMass (D 2) d+prefixMass (D 4) d)/4 := by
  classical
  unfold prefixMass
  rw [Fintype.sum_prod_type, Fintype.card_prod]
  have hz (g : Q) : (∑ z : ZMod 4, intervalMass (fourObject D (g,z)) d) =
      intervalMass (D 0 g) d + 2*intervalMass (D 2 g) d + intervalMass (D 4 g) d := by
    have he := Equiv.sum_comp (ZMod.finEquiv 4).toEquiv
      (fun z => intervalMass (fourObject D (g,z)) d)
    rw [← he]
    simp only [Fin.sum_univ_succ]
    change intervalMass (D (fourRank 0) g) d +
      (intervalMass (D (fourRank 1) g) d +
      (intervalMass (D (fourRank 2) g) d +
      (intervalMass (D (fourRank 3) g) d + 0))) = _
    have h0 : fourRank 0=0 := by decide
    have h1 : fourRank 1=2 := by decide
    have h2 : fourRank 2=4 := by decide
    have h3 : fourRank 3=2 := by decide
    rw [h0,h1,h2,h3]
    ring
  simp_rw [hz]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
  have hc : (Fintype.card Q : ℝ) ≠ 0 := ne_of_gt Erdos361.W0Foundations.card_pos'
  simp only [ZMod.card, Nat.cast_mul, Nat.cast_ofNat]
  field_simp

/-- Actual cyclic output when the companion is coprime to four. Oddness is
used precisely here; no even-companion cyclic identification is asserted. -/
def fourCyclic {n : ℕ} [NeZero n] (hcop : Nat.Coprime n 4)
    (D : ℕ → ZMod n → Set ℝ) : ZMod (n*4) → Set ℝ :=
  fun g => fourObject D (ZMod.chineseRemainder hcop g)

theorem fourCyclic_admissible {n : ℕ} [NeZero n] (hcop : Nat.Coprime n 4)
    {η : ZMod n} {D : ℕ → ZMod n → Set ℝ} (hD : Layered 4 η D) :
    TargetAdmissible (fourCyclic hcop D)
      ((ZMod.chineseRemainder hcop).symm (η,2)) :=
  admissible_pullback (ZMod.chineseRemainder hcop).toAddEquiv (fourObject_admissible hD)

theorem fourCyclic_mass {n : ℕ} [NeZero n] (hcop : Nat.Coprime n 4)
    (D : ℕ → ZMod n → Set ℝ) (d : ℝ) :
    prefixMass (fourCyclic hcop D) d =
      (prefixMass (D 0) d+2*prefixMass (D 2) d+prefixMass (D 4) d)/4 := by
  change prefixMass (fun g => fourObject D (ZMod.chineseRemainder hcop g)) d = _
  exact (prefix_pullback (ZMod.chineseRemainder hcop).toAddEquiv (fourObject D) d).trans
    (fourObject_mass d)

/-- The genuine smaller-modulus call with the actual CRT target and candidate.
The comparison of that candidate with max(C,d/4) is not postulated here. -/
theorem fourCyclic_induction {n : ℕ} [NeZero n] (hcop : Nat.Coprime n 4)
    {η : ZMod n} {D : ℕ → ZMod n → Set ℝ} (hD : Layered 4 η D)
    (ih : SmallerUpper (5*n)) {d : ℝ} (hd : 0<d) (hdmax : d≤1/2) :
    (prefixMass (D 0) d+2*prefixMass (D 2) d+prefixMass (D 4) d)/4 ≤
      cyclicCandidate (n*4) ((ZMod.chineseRemainder hcop).symm (η,2)).val d := by
  have hlt : n*4<5*n := by have := NeZero.pos n; omega
  have h := ih (n*4) hlt _ _ (fourCyclic_admissible hcop hD) d hd hdmax
  rwa [fourCyclic_mass] at h

#print axioms fourObject_mass
#print axioms fourCyclic_admissible
#print axioms fourCyclic_induction
end Erdos361.A5Payment
