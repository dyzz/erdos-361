module
public import Erdos361Final.Models
public import Mathlib.Algebra.Order.Floor.Div
public import W0Lean.Vendor.Kneser

@[expose] public section


set_option autoImplicit false

open scoped Pointwise

namespace Erdos361.Final.UnitST

/-- Section 1 of 655(A) in witness form. The exponent is supplied by the
actual sumset stabilizer, and the ceilings count its cosets. -/
theorem primePower_kneser_ceiling {p e : ℕ} [NeZero (p ^ e)]
    (hp : p.Prime) (A B : Finset (ZMod (p ^ e))) (hA : A.Nonempty) (hB : B.Nonempty) :
    ∃ j ≤ e, p ^ j * (A.card ⌈/⌉ p ^ j + B.card ⌈/⌉ p ^ j - 1) ≤ (A + B).card := by
  classical
  let S := A + B
  have hS : S.Nonempty := hA.add hB
  have huniv : (Finset.univ : Finset (ZMod (p ^ e))).addStab = Finset.univ := by
    apply Finset.coe_injective
    rw [Finset.coe_addStab Finset.univ_nonempty, Finset.coe_univ, AddAction.stabilizer_univ]
    rfl
  have hdiv : S.addStab.card ∣ p ^ e := by
    have h := Finset.card_addStab_dvd_card_addStab hS
      (show S.addStab ⊆ Finset.univ.addStab by rw [huniv]; exact Finset.subset_univ _)
    simpa only [huniv, Finset.card_univ, ZMod.card] using h
  obtain ⟨j, hj, horder⟩ := (Nat.dvd_prime_pow hp).mp hdiv
  have hjpos : 0 < p ^ j := pow_pos hp.pos _
  obtain ⟨a, ha⟩ := Finset.card_addStab_dvd_card_add_addStab A S
  obtain ⟨b, hb⟩ := Finset.card_addStab_dvd_card_add_addStab B S
  have ha' : A.card ≤ p ^ j * a := by
    simpa only [ha, horder] using Finset.card_le_card_add_right (s := A) hS.addStab
  have hb' : B.card ≤ p ^ j * b := by
    simpa only [hb, horder] using Finset.card_le_card_add_right (s := B) hS.addStab
  have hca := (ceilDiv_le_iff_le_mul hjpos).mpr ha'
  have hcb := (ceilDiv_le_iff_le_mul hjpos).mpr hb'
  have hk := Finset.add_kneser A B
  change (A + S.addStab).card + (B + S.addStab).card ≤ S.card + S.addStab.card at hk
  rw [ha, hb, horder] at hk
  have hceil : A.card ⌈/⌉ p ^ j + B.card ⌈/⌉ p ^ j - 1 ≤ a + b - 1 := by omega
  refine ⟨j, hj, (Nat.mul_le_mul_left _ hceil).trans ?_⟩
  change p ^ j * (a + b - 1) ≤ S.card
  rw [Nat.mul_sub_left_distrib, Nat.mul_add, Nat.mul_one]
  omega

end Erdos361.Final.UnitST

#print axioms Erdos361.Final.UnitST.primePower_kneser_ceiling
