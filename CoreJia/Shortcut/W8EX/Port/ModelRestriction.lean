module
-- W8EX port: verbatim copy of `CoreJia.ModelRestriction` (port436), module/namespace renamed (tools/port.py).
public import Shortcut.W8EX.Port.HalfModelPrefix
public import Mathlib.GroupTheory.SpecificGroups.Cyclic
public import Mathlib.GroupTheory.Coset.Card

@[expose] public section

namespace CoreJia
end CoreJia

@[expose] public section


/-! Restrict the original model to a subgroup of its actual scoring labels.
The subgroup is identified with its genuine cyclic group of cardinality n;
the prime, coprimality, target, cutoff and all fibre points are transported.
The original score is exactly kappa times the restricted score. Every
restricted ordinary object is embedded back into the original group. -/
noncomputable section
open Set MeasureTheory
open scoped BigOperators
namespace Shortcut.W8EX.CoreJia.ModelRestriction
open _root_.CoreJia
open Model Erdos361.Final Erdos361.W0Contract Erdos361.W0Foundations

variable {q ℓ : ℕ} [NeZero q]

instance cardinal_neZero (H : AddSubgroup (ZMod q)) : NeZero (Nat.card H) :=
  ⟨Nat.ne_of_gt Nat.card_pos⟩

def labelEquiv (H : AddSubgroup (ZMod q)) : ZMod (Nat.card H) ≃+ H :=
  zmodAddCyclicAddEquiv inferInstance

def embedding (H : AddSubgroup (ZMod q)) : ZMod (Nat.card H) →+ ZMod q :=
  H.subtype.comp (labelEquiv H).toAddMonoidHom

omit [NeZero q] in
theorem embedding_injective (H : AddSubgroup (ZMod q)) :
    Function.Injective (embedding H) :=
  Subtype.val_injective.comp (labelEquiv H).injective

def ratio (H : AddSubgroup (ZMod q)) : ℝ := (Nat.card H : ℝ)/q

theorem ratio_pos (H : AddSubgroup (ZMod q)) : 0 < ratio H := by
  exact div_pos (by exact_mod_cast (Nat.card_pos : 0 < Nat.card H))
    (by exact_mod_cast NeZero.pos q)

theorem ratio_le_one (H : AddSubgroup (ZMod q)) : ratio H ≤ 1 := by
  have hcard : Nat.card H ≤ q := by
    have h := Nat.card_le_card_of_injective (f := fun h : H => (h : ZMod q))
      Subtype.val_injective
    simpa only [Nat.card_zmod] using h
  exact (div_le_one (by exact_mod_cast NeZero.pos q : (0 : ℝ) < q)).mpr
    (by exact_mod_cast hcard)

/-- The same original full-axis fibres, restricted only in the label group. -/
def restrict (X : Model q ℓ) (H : AddSubgroup (ZMod q)) (hη : X.eta ∈ H) :
    Model (Nat.card H) ℓ where
  prime := X.prime
  large := X.large
  coprime := X.coprime.of_dvd_left (by
    have h := AddSubgroup.card_addSubgroup_dvd_card H
    simpa only [Nat.card_zmod] using h)
  eta := (labelEquiv H).symm ⟨X.eta,hη⟩
  layers := fun i g => X.layers i (embedding H g)
  valid := by
    refine ⟨?_,?_,?_,?_,?_,?_⟩
    · intro i hi g t ht
      exact X.valid.nonnegative i hi _ t ht
    · intro i hi g
      exact X.valid.closed i hi _
    · intro i j hij hj g
      exact X.valid.nested i j hij hj _
    · simpa only [map_zero] using X.valid.origin
    · intro i j hi hj g h s t hs ht
      simpa only [map_add] using X.valid.additive i j hi hj _ _ s t hs ht
    · have he : embedding H ((labelEquiv H).symm ⟨X.eta,hη⟩)=X.eta := by
        change (labelEquiv H ((labelEquiv H).symm ⟨X.eta,hη⟩)).val=X.eta
        rw [AddEquiv.apply_symm_apply]
      simpa only [he] using X.valid.avoids
  d := X.d
  positive := X.positive
  half := X.half

theorem restrict_layer_mass (X : Model q ℓ) (H : AddSubgroup (ZMod q))
    (hη : X.eta ∈ H) (hsupport : HalfSupport.prefixLabels X ⊆ H)
    {i : ℕ} (hi : i ≤ ℓ - 1) :
    prefixMass (X.layers i) X.d =
      ratio H * prefixMass ((restrict X H hη).layers i) X.d := by
  classical
  let : Fintype H := Fintype.ofFinite H
  have hs := HalfModelPrefix.layer_sum_restrict X H hsupport hi
  have he : (∑ g : ZMod (Nat.card H), intervalMass (X.layers i (embedding H g)) X.d) =
      ∑ g : H, intervalMass (X.layers i g.val) X.d :=
    Equiv.sum_comp (labelEquiv H).toEquiv (fun g : H => intervalMass (X.layers i g.val) X.d)
  have hn : (Nat.card H : ℝ) ≠ 0 := by exact_mod_cast (NeZero.ne (Nat.card H))
  change (∑ g : ZMod q, intervalMass (X.layers i g) X.d)/(Fintype.card (ZMod q) : ℝ) =
    ((Nat.card H : ℝ)/q) *
      ((∑ g : ZMod (Nat.card H), intervalMass (X.layers i (embedding H g)) X.d)/
        (Fintype.card (ZMod (Nat.card H)) : ℝ))
  rw [hs,he]
  simp only [ZMod.card]
  field_simp

theorem restrict_score (X : Model q ℓ) (H : AddSubgroup (ZMod q))
    (hη : X.eta ∈ H) (hsupport : HalfSupport.prefixLabels X ⊆ H) :
    X.score X.d = ratio H * (restrict X H hη).score (restrict X H hη).d := by
  have hs : (∑ i ∈ Finset.range (ℓ-1+1), prefixMass (X.layers i) X.d) =
      ratio H * ∑ i ∈ Finset.range (ℓ-1+1),
        prefixMass ((restrict X H hη).layers i) X.d := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i hi
    exact restrict_layer_mass X H hη hsupport (by have := Finset.mem_range.mp hi; omega)
  unfold Model.score layerMass
  change _ = ratio H * ((∑ i ∈ Finset.range (ℓ-1+1),
    prefixMass ((restrict X H hη).layers i) X.d)/(ℓ-1+1 : ℕ))
  rw [hs]
  ring

/-- Empty fibres outside H, with every actual point of the restricted
ordinary family retained on its own original label. -/
def extend (H : AddSubgroup (ZMod q)) (Ω : ZMod (Nat.card H) → Set ℝ)
    (g : ZMod q) : Set ℝ := by
  classical
  exact if hg : g ∈ H then Ω ((labelEquiv H).symm ⟨g,hg⟩) else ∅

omit [NeZero q] in
theorem extend_at (H : AddSubgroup (ZMod q)) (Ω : ZMod (Nat.card H) → Set ℝ)
    (g : ZMod (Nat.card H)) : extend H Ω (embedding H g) = Ω g := by
  classical
  have hg : embedding H g ∈ H := (labelEquiv H g).property
  simp only [extend,dite_eq_left hg]
  exact congrArg Ω ((labelEquiv H).symm_apply_apply g)

theorem extend_admissible (X : Model q ℓ) (H : AddSubgroup (ZMod q))
    (hη : X.eta ∈ H) (Ω : ZMod (Nat.card H) → Set ℝ)
    (hΩ : TargetAdmissible Ω (restrict X H hη).eta) :
    TargetAdmissible (extend H Ω) X.eta := by
  classical
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro g t ht
    by_cases hg : g ∈ H
    · exact hΩ.nonnegative _ t (by simpa only [extend,dite_eq_left hg] using ht)
    · simp only [extend,dite_eq_right hg,Set.mem_empty_iff_false] at ht
  · intro g
    by_cases hg : g ∈ H
    · simpa only [extend,dite_eq_left hg] using hΩ.closed ((labelEquiv H).symm ⟨g,hg⟩)
    · simp only [extend,dite_eq_right hg,isClosed_empty]
  · simpa only [← map_zero (embedding H),extend_at] using hΩ.origin
  · intro g h s t hs ht
    by_cases hg : g ∈ H
    · by_cases hh : h ∈ H
      · have hs' : s ∈ Ω ((labelEquiv H).symm ⟨g,hg⟩) := by simpa [extend,hg] using hs
        have ht' : t ∈ Ω ((labelEquiv H).symm ⟨h,hh⟩) := by simpa [extend,hh] using ht
        have hm := hΩ.additive _ _ s t hs' ht'
        have he : (⟨g,hg⟩ : H) + ⟨h,hh⟩ = ⟨g+h,H.add_mem hg hh⟩ := Subtype.ext rfl
        have hm' : s+t ∈ Ω ((labelEquiv H).symm ⟨g+h,H.add_mem hg hh⟩) := by
          rw [← he,map_add]
          exact hm
        simpa only [extend,dite_eq_left (H.add_mem hg hh)] using hm'
      · simp [extend,hh] at ht
    · simp [extend,hg] at hs
  · simpa only [restrict,extend,dite_eq_left hη] using hΩ.avoids

theorem extend_mass (H : AddSubgroup (ZMod q)) (Ω : ZMod (Nat.card H) → Set ℝ)
    (d : ℝ) : prefixMass (extend H Ω) d = ratio H * prefixMass Ω d := by
  classical
  let : Fintype H := Fintype.ofFinite H
  let f : ZMod q → ℝ := fun g => intervalMass (extend H Ω g) d
  have hs : (∑ g : ZMod q, f g) = ∑ g : H, intervalMass (Ω ((labelEquiv H).symm g)) d := by
    calc
      (∑ g : ZMod q, f g) = ∑ g ∈ Finset.univ.filter (fun g : ZMod q => g ∈ H), f g := by
        symm
        apply Finset.sum_subset (Finset.filter_subset _ _)
        intro g _ hg
        have hg' : g ∉ H := by simpa using hg
        simp [f,extend,hg',intervalMass]
      _ = ∑ g : H, f g.val := Finset.sum_subtype _ (fun g => by simp) f
      _ = _ := by
        apply Finset.sum_congr rfl
        intro g _
        simp only [f,extend,dite_eq_left g.property]
  have he : (∑ g : H, intervalMass (Ω ((labelEquiv H).symm g)) d) =
      ∑ g : ZMod (Nat.card H), intervalMass (Ω g) d :=
    Equiv.sum_comp (labelEquiv H).symm.toEquiv (fun g => intervalMass (Ω g) d)
  have hn : (Nat.card H : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne (Nat.card H)
  unfold prefixMass
  change (∑ g : ZMod q, f g)/(Fintype.card (ZMod q) : ℝ) = _
  rw [hs,he]
  simp only [ratio,ZMod.card]
  field_simp

/-- Only the required direction: the ORIGINAL ordinary supremum pays every
embedded restricted ordinary candidate. No identity U=S is used. -/
theorem restrict_ordinary_le (X : Model q ℓ) (H : AddSubgroup (ZMod q))
    (hη : X.eta ∈ H) : ratio H * (restrict X H hη).ordinary ≤ X.ordinary := by
  have hr := ratio_pos H
  have hU : 0 ≤ X.ordinary :=
    le_csSup (ordinaryValues_bdd X.eta X.positive.le) (Or.inl rfl)
  have hs : (restrict X H hη).ordinary ≤ X.ordinary/ratio H := by
    apply csSup_le (s := ordinaryValues (restrict X H hη).eta X.d) ⟨0,Or.inl rfl⟩
    rintro x (rfl | ⟨Ω,hΩ,rfl⟩)
    · exact div_nonneg hU hr.le
    · apply (le_div_iff₀ hr).mpr
      have hp : prefixMass (extend H Ω) X.d ≤ X.ordinary :=
        le_csSup (ordinaryValues_bdd X.eta X.positive.le)
          (Or.inr ⟨extend H Ω,extend_admissible X H hη Ω hΩ,rfl⟩)
      rw [extend_mass] at hp
      simpa only [mul_comm] using hp
  have hm := (le_div_iff₀ hr).mp hs
  simpa only [mul_comm] using hm

/-- A proved restricted payment transfers to the complete original score,
with kappa≤1 applied only to the unchanged nonnegative stair term. -/
theorem paid_of_restrict (X : Model q ℓ) (H : AddSubgroup (ZMod q))
    (hη : X.eta ∈ H) (hsupport : HalfSupport.prefixLabels X ⊆ H)
    (hpaid : (restrict X H hη).Paid) : X.Paid := by
  have hr := ratio_pos H
  have hr1 := ratio_le_one H
  have hU := restrict_ordinary_le X H hη
  have hP := stair_nonneg ℓ X.d
  change (restrict X H hη).score X.d ≤ max (stair ℓ X.d) (restrict X H hη).ordinary at hpaid
  change X.score X.d ≤ max (stair ℓ X.d) X.ordinary
  rw [restrict_score X H hη hsupport]
  apply (mul_le_mul_of_nonneg_left hpaid hr.le).trans
  rw [mul_max_of_nonneg _ _ hr.le]
  apply max_le
  · exact (mul_le_of_le_one_left hP hr1).trans (le_max_left _ _)
  · exact hU.trans (le_max_right _ _)

end Shortcut.W8EX.CoreJia.ModelRestriction

