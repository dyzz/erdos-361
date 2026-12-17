module
public import OwnG1PositiveResidual

@[expose] public section


set_option autoImplicit false
noncomputable section
open Set
namespace OwnSafeQuotient
open Erdos361.Final Erdos361.W0Contract Erdos361.W0Foundations
open Erdos361.A5Payment Erdos361.A5H

variable {Q R : Type*} [Fintype Q] [Fintype R]
  [AddCommGroup Q] [AddCommGroup R]

def push (f : Q →+ R) (Ω : Q → Set ℝ) (c : R) : Set ℝ :=
  {t | ∃ g, f g=c ∧ t∈Ω g}

/-- Safety is required at the actual endpoint 1, for the whole target fibre. -/
theorem push_admissible (f : Q →+ R) {Ω : Q → Set ℝ} {ν : Q}
    (hΩ : TargetAdmissible Ω ν)
    (hsafe : ∀ g, f g=f ν → (1:ℝ)∉Ω g) :
    TargetAdmissible (push f Ω) (f ν) := by
  refine ⟨?_,?_,?_,?_,?_⟩
  · rintro c t ⟨g,_,ht⟩
    exact hΩ.nonnegative g t ht
  · intro c
    have he : push f Ω c=⋃ g:Q, ⋃ (_ : f g=c), Ω g := by
      ext t
      simp [push]
    rw [he]
    apply isClosed_iUnion_of_finite
    intro g
    by_cases hh : f g=c
    · simpa [hh] using hΩ.closed g
    · simp [hh]
  · exact ⟨0,map_zero _,hΩ.origin⟩
  · rintro c e s t ⟨g,hg,hs⟩ ⟨h,hh,ht⟩
    refine ⟨g+h,?_,hΩ.additive g h s t hs ht⟩
    rw [map_add,hg,hh]
  · rintro ⟨g,hg,ht⟩
    exact hsafe g hg ht

/-- Equal fibres of a finite surjection give the exact normalized pullback. -/
theorem pullback_mass (f : Q →+ R) (hf : Function.Surjective f)
    (A : R → Set ℝ) (d : ℝ) :
    prefixMass (fun g => A (f g)) d=prefixMass A d := by
  classical
  letI : Fintype f.ker := Fintype.ofFinite _
  letI : Fintype (Q ⧸ f.ker) := Fintype.ofFinite _
  let eqv : Q ≃ R×f.ker :=
    (AddSubgroup.addGroupEquivQuotientProdAddSubgroup (s := f.ker)).trans
      (Equiv.prodCongr (QuotientAddGroup.quotientKerEquivOfSurjective f hf).toEquiv
        (Equiv.refl f.ker))
  have hfst (g : Q) : (eqv g).1=f g := rfl
  have hsum : (∑ g:Q,intervalMass (A (f g)) d)=
      (Fintype.card f.ker:ℝ)*∑ c:R,intervalMass (A c) d := by
    have he := eqv.sum_comp (fun p:R×f.ker => intervalMass (A p.1) d)
    simp only [hfst] at he
    rw [he,Fintype.sum_prod_type]
    simp only [Finset.sum_const,nsmul_eq_mul,Finset.card_univ]
    rw [←Finset.mul_sum]
  have hcard : Fintype.card Q=Fintype.card R*Fintype.card f.ker := by
    rw [Fintype.card_congr eqv,Fintype.card_prod]
  have hK : (Fintype.card f.ker:ℝ)≠0 := by exact_mod_cast Fintype.card_ne_zero
  unfold prefixMass
  rw [hsum,hcard,Nat.cast_mul]
  field_simp

/-- Union projection may strictly increase mass; it never decreases it. -/
theorem push_mass_ge (f : Q →+ R) (hf : Function.Surjective f)
    (Ω : Q → Set ℝ) (d : ℝ) :
    prefixMass Ω d≤prefixMass (push f Ω) d := by
  rw [←pullback_mass f hf (push f Ω) d]
  unfold prefixMass
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  apply Finset.sum_le_sum
  intro g _
  unfold intervalMass
  apply ENNReal.toReal_mono (intervalMass_lt_top _ _).ne
  apply MeasureTheory.measure_mono
  exact Set.inter_subset_inter_left _ (fun t ht => ⟨g,rfl,ht⟩)

theorem candidate_divisor_le {m N r : ℕ} (hm : m∣N) {d : ℝ} (hd : 0≤d) :
    cyclicCandidate m (r%m) d≤cyclicCandidate N r d := by
  apply max_le (le_max_left _ _)
  apply csSup_le (s := cyclicValues m (r%m) d) ⟨0,Or.inl (Or.inl rfl)⟩
  rintro x ((rfl | ⟨k,hk,hkm,hkr,rfl⟩) | ⟨p,hp,hpm,hpr,rfl⟩)
  · exact (envelope_nonneg d).trans (le_max_left _ _)
  · exact divisor_price_le_candidate hd hk (hkm.trans hm)
      (fun hh => hkr ((Nat.dvd_mod_iff hkm).mpr hh))
  · exact prime_price_le_candidate hd hp (hpm.trans hm)
      (fun hh => hpr ((Nat.dvd_mod_iff hpm).mpr hh))




#print axioms push_admissible
#print axioms pullback_mass
#print axioms push_mass_ge
#print axioms candidate_divisor_le
end OwnSafeQuotient
