module
public import Shortcut.W8UP.Top
public import CoreJiaR7BridgeCyc
public import V4OrdinaryCompatibility
public import CoreJia.CapacityInterfaces

@[expose] public section


/-! # The model corollary of Theorem 8.221

`paid_of_upper`: every original model with `1/3 ≤ d` is paid, with no condition on `q`.

The index hypothesis `hJ` of `upper_window` is supplied by the lifted-quotient price
(a copy of `Leanify.LowSparseComposite.{active_index_dvd_and_nondivisor,
cutoff_div_active_index_le_bound}`, whose module drags a large assembly), the prime
hypothesis `hP` by the grade stair and `CoreJia.Ordinary.active_prime_stair_le_ordinarySup`. -/

set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section
open Set MeasureTheory
open Erdos361.Final Erdos361.W0Contract
open CoreJia
open CoreJiaR7 (InMul layerMass_le_ordinarySup inMul_prod_iff)

namespace Shortcut.W8UP

variable {q ℓ : ℕ} [NeZero q]

/-- Copy of `Leanify.LowSparseComposite.active_index_dvd_and_nondivisor` for the target
`(η, -1)`. -/
theorem active_index_dvd (X : Model q ℓ) (H : AddSubgroup (ZMod q × ZMod ℓ))
    (hν : ((X.eta, -1) : ZMod q × ZMod ℓ) ∉ H) (hgrade : ¬ ℓ ∣ H.index) :
    H.index ∣ q ∧ ¬ H.index ∣ X.eta.val := by
  have hsdvd : H.index ∣ q * ℓ := by
    simpa [Nat.card_eq_fintype_card, Fintype.card_prod, ZMod.card] using H.index_dvd_card
  have hcop := X.prime.coprime_iff_not_dvd.mpr hgrade
  refine ⟨hcop.symm.dvd_of_dvd_mul_right hsdvd, ?_⟩
  rintro ⟨k, hk⟩
  have : Fact ℓ.Prime := ⟨X.prime⟩
  have hu : (H.index : ZMod ℓ) ≠ 0 :=
    fun he => hgrade ((ZMod.natCast_eq_zero_iff H.index ℓ).mp he)
  let v : ZMod ℓ := (H.index : ZMod ℓ)⁻¹ * (-1)
  have hv : (H.index : ℕ) • v = (-1 : ZMod ℓ) := by
    rw [nsmul_eq_mul]
    change (H.index : ZMod ℓ) * ((H.index : ZMod ℓ)⁻¹ * (-1)) = _
    rw [← mul_assoc, mul_inv_cancel₀ hu, one_mul]
  have hg : (H.index : ℕ) • (k : ZMod q) = X.eta := by
    rw [nsmul_eq_mul, ← Nat.cast_mul, ← hk, ZMod.natCast_zmod_val]
  have he : (H.index : ℕ) • ((k : ZMod q), v) = ((X.eta, -1) : ZMod q × ZMod ℓ) := Prod.ext hg hv
  let π := QuotientAddGroup.mk' H
  have hz : H.index • π ((k : ZMod q), v) = 0 :=
    card_nsmul_eq_zero' (x := π ((k : ZMod q), v))
  rw [← map_nsmul, he] at hz
  exact hν ((QuotientAddGroup.eq_zero_iff _).mp hz)

/-- Copy of `Leanify.LowSparseComposite.cutoff_div_active_index_le_bound`: a quotient that
separates the target prices its own index inside the model's budget. -/
theorem index_le_bound (X : Model q ℓ) (H : AddSubgroup (ZMod q × ZMod ℓ))
    (hν : ((X.eta, -1) : ZMod q × ZMod ℓ) ∉ H) : X.d / (H.index : ℝ) ≤ X.bound := by
  haveI : NeZero ℓ := ⟨X.prime.ne_zero⟩
  have hs : 0 < H.index := Nat.pos_of_ne_zero H.index_ne_zero_of_finite
  by_cases hgrade : ℓ ∣ H.index
  · have hle : (ℓ : ℝ) ≤ (H.index : ℝ) := by exact_mod_cast Nat.le_of_dvd hs hgrade
    exact (div_le_div_of_nonneg_left X.positive.le (by exact_mod_cast X.prime.pos) hle).trans
      ((CoreJia.Capacity.div_le_stair (by have := X.large; omega) X.positive.le).trans
        (le_max_left _ _))
  · obtain ⟨hsq, hsη⟩ := active_index_dvd X H hν hgrade
    exact (CoreJia.Ordinary.eligible_divisor_le_ordinarySup hs hsq X.eta hsη
      X.positive.le).trans (le_max_right _ _)

/-- Copy of `Leanify.Upper.inMul_of_dvd_val`. -/
theorem inMul_of_dvd_val {p : ℕ} (η : ZMod q) (h : p ∣ η.val) : InMul p η := by
  obtain ⟨k, hk⟩ := h
  exact ⟨(k : ZMod q), by rw [nsmul_eq_mul, ← Nat.cast_mul, ← hk, ZMod.natCast_zmod_val]⟩

/-- **Theorem 8.221 for models.** Every original model with `1/3 ≤ d` is paid. -/
theorem paid_of_upper (hU : UpperStab) (hS : ScalarRelM1S) (X : Model q ℓ)
    (hd : 1 / 3 ≤ X.d) : X.Paid := by
  have hp := X.prime
  have h7 := X.large
  have hcop := X.coprime
  have hd0 := X.positive
  cases ℓ with
  | zero => omega
  | succ n =>
    have : Fact (n + 1).Prime := ⟨hp⟩
    have hcyc : IsAddCyclic (ZMod q × ZMod (n + 1)) := CoreJiaR7.isAddCyclic_zmod_prod hcop
    have hcard : Fintype.card (ZMod q × ZMod (n + 1)) = q * (n + 1) := by
      simp [Fintype.card_prod, ZMod.card]
    have hscore : X.score X.d ≤ ordinarySup ((X.eta, -1) : ZMod q × ZMod (n + 1)) X.d :=
      layerMass_le_ordinarySup X.valid hd0.le
    have hbnd : ordinarySup ((X.eta, -1) : ZMod q × ZMod (n + 1)) X.d ≤ X.bound := by
      refine upper_capacity hU hS hd (by linarith [X.half]) ?_ ?_ ?_
      · exact (CoreJia.Ordinary.envelope_le_ordinarySup X.eta hd0.le).trans (le_max_right _ _)
      · intro J hJν
        exact index_le_bound X J hJν
      · intro p hpp hpd hact
        by_cases hpl : p = n + 1
        · subst hpl; exact le_max_left _ _
        have hnd : ¬ (n + 1) ∣ p := fun h =>
          hpl ((Nat.prime_dvd_prime_iff_eq hp hpp).mp h).symm
        have hpq : p ∣ q := by
          rw [hcard] at hpd
          rcases (Nat.Prime.dvd_mul hpp).mp hpd with h | h
          · exact h
          · exact absurd ((Nat.prime_dvd_prime_iff_eq hpp hp).mp h) hpl
        have hactq : ¬ InMul p X.eta := fun h =>
          hact ((inMul_prod_iff (ℓ := n + 1) (c := p) hnd X.eta (-1)).mpr h)
        exact (CoreJia.Ordinary.active_prime_stair_le_ordinarySup hpp hpq X.eta
          (fun h => hactq (inMul_of_dvd_val X.eta h)) hd0.le (by linarith [X.half])).trans
          (le_max_right _ _)
    exact hscore.trans hbnd


end Shortcut.W8UP
end

#print axioms Shortcut.W8UP.index_le_bound
#print axioms Shortcut.W8UP.paid_of_upper
