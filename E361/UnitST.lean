module
public import UnitSTCompression
public import UnitSTFibres

@[expose] public section


set_option autoImplicit false

noncomputable section

open Set

namespace Erdos361.Final.UnitST
open Erdos361.W0Contract OwnSafeQuotient

private theorem admissible_relabel {A B : Type*} [AddCommGroup A] [AddCommGroup B]
    (E : A ≃+ B) {Ω : A → Set ℝ} {ν : A} (hΩ : TargetAdmissible Ω ν) :
    TargetAdmissible (Ω ∘ E.symm) (E ν) := by
  refine ⟨fun x t ht => hΩ.nonnegative _ t ht, fun x => hΩ.closed _, ?_, ?_, ?_⟩
  · simpa only [Function.comp_apply, map_zero] using hΩ.origin
  · intro x y s t hs ht
    simpa only [Function.comp_apply, map_add] using hΩ.additive (E.symm x) (E.symm y) s t hs ht
  · simpa only [Function.comp_apply, AddEquiv.symm_apply_apply] using hΩ.avoids

private theorem prefixMass_relabel {A B : Type*} [Fintype A] [Fintype B]
    [AddCommGroup A] [AddCommGroup B] (E : A ≃+ B) (Ω : A → Set ℝ) (d : ℝ) :
    prefixMass (Ω ∘ E.symm) d = prefixMass Ω d := by
  have hs := E.symm.toEquiv.sum_comp (fun x => intervalMass (Ω x) d)
  unfold prefixMass
  exact congrArg₂ (· / ·) hs (congrArg (fun n : ℕ => (n : ℝ))
    (Fintype.card_congr E.symm.toEquiv))

private theorem ordinarySup_relabel {A B : Type*} [Fintype A] [Fintype B]
    [AddCommGroup A] [AddCommGroup B] (E : A ≃+ B) (ν : A) {d : ℝ} (hd : 0 ≤ d) :
    ordinarySup (E ν) d ≤ ordinarySup ν d := by
  refine csSup_le (s := ordinaryValues (E ν) d) ⟨0, Or.inl rfl⟩ ?_
  rintro x (rfl | ⟨Ω, hΩ, rfl⟩)
  · exact le_csSup (ordinaryValues_bdd ν hd) (Or.inl rfl)
  · have hs := admissible_relabel E.symm hΩ
    rw [E.symm_apply_apply] at hs
    apply le_csSup (ordinaryValues_bdd ν hd)
    exact Or.inr ⟨_, hs, (prefixMass_relabel E.symm Ω d).symm⟩

/-- Sections 2–5 of 655(A), on the exact product coordinates after
normalization and restriction to the canonical trivial zero-time slice. -/
theorem normalized_prefix_le_quotient_sup {M : Type*} [Fintype M] [AddCommGroup M]
    {p e : ℕ} [NeZero p] [NeZero (p ^ e)] [NeZero (p ^ (e + 1))]
    (hp : p.Prime) (he : 0 < e) {ν : M}
    {Ω : M × ZMod (p ^ (e + 1)) → Set ℝ} (hΩ : TargetAdmissible Ω (ν, -1))
    (hzero : ∀ x, (0 : ℝ) ∈ Ω x → x = 0) {d : ℝ} (hd : 0 ≤ d) :
    prefixMass Ω d ≤ ordinarySup (ν, (-1 : ZMod (p ^ e))) d := by
  let π := project (p ^ e) p
  let r := (ZMod.castHom (dvd_pow_self p he.ne') (ZMod p)).toAddMonoidHom
  have hπ : Function.Surjective π := ZMod.castHom_surjective (dvd_mul_right (p ^ e) p)
  have hr : Function.Surjective r := ZMod.castHom_surjective (dvd_pow_self p he.ne')
  have hval (z : ZMod (p ^ e * p)) : (r (π z)).val = z.val % p := by
    change (ZMod.cast (ZMod.cast z : ZMod (p ^ e)) : ZMod p).val = _
    rw [ZMod.cast_eq_val z, ZMod.cast_natCast (dvd_pow_self p he.ne'), ZMod.val_natCast]
  have hπneg : π (-1) = -1 := by
    change ZMod.castHom (dvd_mul_right (p ^ e) p) (ZMod (p ^ e)) (-1) = -1
    rw [map_neg, map_one]
  have hrneg : r (-1) = -1 := by
    change ZMod.castHom (dvd_pow_self p he.ne') (ZMod p) (-1) = -1
    rw [map_neg, map_one]
  have hν : (r (π (-1))).val = p - 1 := by rw [hπneg, hrneg, val_neg_one]
  let Ω' := compress Ω
  have hΩ' := compress_admissible hp hΩ
  have hD := projectedLayers_admissible hp hΩ'
  have hscore := layerMass_le_ordinarySup_of_compression hp.one_lt π r (hr.comp hπ)
    hΩ' (compress_trivial_zero hzero) hν
    (fun g t a b ht hb => compress_lower_digit ht (by rwa [hval, hval] at hb))
    hD (projectedLayers_ground (Ω := Ω')) (projectedLayers_full (Ω := Ω')) hd
  calc
    prefixMass Ω d = prefixMass Ω' d := (compress_mass hΩ.closed d).symm
    _ = layerMass (p - 1) (projectedLayers Ω') d := (projectedLayers_mass hΩ'.closed d).symm
    _ ≤ _ := by
      change layerMass (p - 1) (projectedLayers Ω') d ≤ ordinarySup (ν, π (-1)) d at hscore
      rwa [hπneg] at hscore

private def mulUnit {A : Type*} [Ring A] (u : Aˣ) : A ≃+ A :=
  { u.mulLeft with map_add' := fun x y => mul_add (u : A) x y }

/-- The original repeated unit-prime stability exit, for the canonical
source used by the cyclic modulus induction. Relabeling upstairs and
downstairs uses the same actual unit, reduced in the smaller modulus. -/
theorem repeated_unit_prime_prefix_le {m p e : ℕ} [NeZero m] [NeZero (m * p ^ (e + 1))]
    (hp : p.Prime) (he : 0 < e) (hcop : m.Coprime p)
    {ν : ZMod (m * p ^ (e + 1))} {Ω : ZMod (m * p ^ (e + 1)) → Set ℝ}
    (hΩ : TargetAdmissible Ω ν) (hzero : ∀ x, (0 : ℝ) ∈ Ω x → x = 0)
    (hunit : ¬p ∣ ν.val) {d : ℝ} (hd : 0 ≤ d) :
    letI : NeZero (m * p ^ e) := ⟨Nat.mul_ne_zero (NeZero.ne m) (pow_ne_zero _ hp.ne_zero)⟩
    prefixMass Ω d ≤ ordinarySup (ν.val : ZMod (m * p ^ e)) d := by
  let : NeZero p := ⟨hp.ne_zero⟩
  let : NeZero (p ^ e) := ⟨pow_ne_zero _ hp.ne_zero⟩
  let : NeZero (p ^ (e + 1)) := ⟨pow_ne_zero _ hp.ne_zero⟩
  let : NeZero (m * p ^ e) := ⟨Nat.mul_ne_zero (NeZero.ne m) (pow_ne_zero _ hp.ne_zero)⟩
  let E := (ZMod.chineseRemainder (hcop.pow_right (e + 1))).toAddEquiv
  let E₀ := (ZMod.chineseRemainder (hcop.pow_right e)).toAddEquiv
  let π : ZMod (p ^ (e + 1)) →+* ZMod (p ^ e) :=
    ZMod.castHom (by rw [Nat.pow_succ]; exact dvd_mul_right (p ^ e) p) (ZMod (p ^ e))
  have hν : (E ν).2 = (ν.val : ZMod (p ^ (e + 1))) := by
    change (ZMod.cast ν : ZMod m × ZMod (p ^ (e + 1))).2 = _
    rw [Prod.snd_zmod_cast, ZMod.cast_eq_val]
  obtain ⟨v, hv⟩ := (ZMod.isUnit_natCast_iff_not_dvd_pow hp (Nat.succ_pos e)).mpr hunit
  let u : (ZMod (p ^ (e + 1)))ˣ := -v⁻¹
  let u₀ := Units.map π.toMonoidHom u
  let T := E.trans (AddEquiv.prodCongr (AddEquiv.refl _) (mulUnit u))
  let T₀ := E₀.trans (AddEquiv.prodCongr (AddEquiv.refl _) (mulUnit u₀))
  let Ω' := Ω ∘ T.symm
  have hnorm : (T ν).2 = -1 := by
    change (↑u : ZMod (p ^ (e + 1))) * (E ν).2 = -1
    rw [hν, ← hv]
    simp [u]
  have htarget : T₀ (ν.val : ZMod (m * p ^ e)) = ((T ν).1, (-1 : ZMod (p ^ e))) := by
    apply Prod.ext
    · change (ZMod.cast (ν.val : ZMod (m * p ^ e)) : ZMod m × ZMod (p ^ e)).1 =
        (ZMod.cast ν : ZMod m × ZMod (p ^ (e + 1))).1
      rw [Prod.fst_zmod_cast, Prod.fst_zmod_cast, ZMod.cast_eq_val ν,
        ZMod.cast_natCast (dvd_mul_right m (p ^ e))]
    · change (↑u₀ : ZMod (p ^ e)) *
        (ZMod.cast (ν.val : ZMod (m * p ^ e)) : ZMod m × ZMod (p ^ e)).2 = -1
      rw [Prod.snd_zmod_cast, ZMod.cast_natCast (dvd_mul_left (p ^ e) m)]
      have hπtarget : π (T ν).2 = (-1 : ZMod (p ^ e)) := by rw [hnorm, map_neg, map_one]
      have hmap : π (ν.val : ZMod (p ^ (e + 1))) = (ν.val : ZMod (p ^ e)) :=
        map_natCast π _
      change π ((↑u : ZMod (p ^ (e + 1))) * (E ν).2) = _ at hπtarget
      rw [map_mul, hν, hmap] at hπtarget
      exact hπtarget
  have hA : TargetAdmissible Ω' ((T ν).1, (-1 : ZMod (p ^ (e + 1)))) := by
    simpa only [← hnorm, Prod.mk.eta] using admissible_relabel T hΩ
  have h₀ : ∀ x, (0 : ℝ) ∈ Ω' x → x = 0 := by
    intro x hx
    apply T.symm.injective
    exact (hzero (T.symm x) hx).trans (map_zero T.symm).symm
  rw [← prefixMass_relabel T Ω d]
  exact (normalized_prefix_le_quotient_sup hp he hA h₀ hd).trans
    (htarget ▸ ordinarySup_relabel T₀ (ν.val : ZMod (m * p ^ e)) hd)

end Erdos361.Final.UnitST

#print axioms Erdos361.Final.UnitST.normalized_prefix_le_quotient_sup
#print axioms Erdos361.Final.UnitST.repeated_unit_prime_prefix_le
