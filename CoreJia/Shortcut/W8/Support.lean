module
public import Shortcut.W8.Basic

@[expose] public section


/-!
# Lemma 8.31 (support restriction)

Let `H` be a subgroup of `ℤ/q` containing every label whose bottom layer has positive mass on `[0, d]`.
(i) if `η ∉ H`, `X` is paid; (ii) if `η ∈ H`, payment of the restriction of `X` to `H ≅ ℤ/|H|` implies payment of
`X`.

The restriction / extension machinery is copied from `CoreJia.ModelRestriction` (`labelEquiv`, `embedding`,
`ratio`, `restrict`, `extend`, `extend_admissible`, `extend_mass`, `restrict_ordinary_le`), which sits in the old
CoreJia closure. The mass identities are proved directly from "zero bottom mass outside `H`" (the original goes
through `HalfModelPrefix` and a trimmed model, `CoreJiaG6Support`).
-/

set_option autoImplicit false

noncomputable section

open Set MeasureTheory
open scoped BigOperators

namespace Shortcut.W8
open CoreJia CoreJia.Model Erdos361.Final Erdos361.W0Contract Erdos361.W0Foundations

variable {q ℓ : ℕ} [NeZero q]

/-- Labels with positive bottom mass on `[0, d]`. -/
def massLabels (X : Model q ℓ) : Set (ZMod q) :=
  {g | 0 < intervalMass (X.layers 0 g) X.d}

theorem intervalMass_mono {A B : Set ℝ} (h : A ⊆ B) (d : ℝ) : intervalMass A d ≤ intervalMass B d :=
  ENNReal.toReal_mono (intervalMass_lt_top B d).ne (measure_mono (inter_subset_inter_left _ h))

theorem prefixMass_mono_fibre {Q : Type*} [Fintype Q] {A B : Q → Set ℝ} (h : ∀ g, A g ⊆ B g)
    (d : ℝ) : prefixMass A d ≤ prefixMass B d := by
  unfold prefixMass
  gcongr with g
  exact intervalMass_mono (h g) d

/-- Every layer of a model is dominated by its bottom layer. -/
theorem layerMass_le_bottom {Q : Type*} [Fintype Q] [AddCommGroup Q] {m : ℕ} {η : Q}
    {D : ℕ → Q → Set ℝ} (hD : Layered m η D) (d : ℝ) :
    layerMass m D d ≤ prefixMass (D 0) d := by
  unfold layerMass
  rw [div_le_iff₀ (by positivity)]
  calc
    ∑ i ∈ Finset.range (m + 1), prefixMass (D i) d ≤
        ∑ _i ∈ Finset.range (m + 1), prefixMass (D 0) d := by
      refine Finset.sum_le_sum fun i hi => prefixMass_mono_fibre (fun g =>
        hD.nested 0 i (Nat.zero_le i) (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)) g) d
    _ = _ := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_comm]

theorem zero_mass_outside (X : Model q ℓ) {H : AddSubgroup (ZMod q)} (hs : massLabels X ⊆ H)
    {g : ZMod q} (hg : g ∉ H) {i : ℕ} (hi : i ≤ ℓ - 1) : intervalMass (X.layers i g) X.d = 0 := by
  have h0 : ¬ 0 < intervalMass (X.layers 0 g) X.d := fun h => hg (hs h)
  have hm := intervalMass_mono (X.valid.nested 0 i (Nat.zero_le i) hi g) X.d
  linarith [intervalMass_nonneg (X.layers i g) X.d]

/-! ### (i) target outside the support subgroup -/

/-- The subgroup ray `H × [0, ∞)`. -/
def subgroupRay (H : AddSubgroup (ZMod q)) (g : ZMod q) : Set ℝ := {t | g ∈ H ∧ 0 ≤ t}

omit [NeZero q] in
theorem subgroupRay_admissible (H : AddSubgroup (ZMod q)) {η : ZMod q} (hη : η ∉ H) :
    TargetAdmissible (subgroupRay H) η := by
  refine ⟨fun g t ht => ht.2, fun g => ?_, ⟨H.zero_mem, le_rfl⟩,
    fun g h s t hs ht => ⟨H.add_mem hs.1 ht.1, add_nonneg hs.2 ht.2⟩, fun h => hη h.1⟩
  by_cases hg : g ∈ H
  · simp only [subgroupRay, hg, true_and]
    exact isClosed_Ici
  · simp only [subgroupRay, hg, false_and, ofPred_false]
    exact isClosed_empty

/-- Lemma 8.31(i). -/
theorem paid_of_eta_outside (X : Model q ℓ) (H : AddSubgroup (ZMod q)) (hs : massLabels X ⊆ H)
    (hη : X.eta ∉ H) : X.Paid := by
  have hb : prefixMass (X.layers 0) X.d ≤ prefixMass (subgroupRay H) X.d := by
    unfold prefixMass
    gcongr with g
    by_cases hg : g ∈ H
    · refine ENNReal.toReal_mono (intervalMass_lt_top _ _).ne (measure_mono ?_)
      rintro t ⟨-, ht0, htd⟩
      exact ⟨⟨hg, ht0⟩, ht0, htd⟩
    · rw [zero_mass_outside X hs hg (Nat.zero_le _)]
      exact intervalMass_nonneg _ _
  have hu := prefixMass_le_ordinarySup (subgroupRay_admissible H hη) X.positive.le
  unfold Model.Paid Model.bound Model.ordinary Model.score
  exact (layerMass_le_bottom X.valid X.d).trans (hb.trans (hu.trans (le_max_right _ _)))

/-! ### (ii) restriction to the support subgroup (copied from `CoreJia.ModelRestriction`) -/

instance cardinal_neZero (H : AddSubgroup (ZMod q)) : NeZero (Nat.card H) :=
  ⟨Nat.ne_of_gt Nat.card_pos⟩

def labelEquiv (H : AddSubgroup (ZMod q)) : ZMod (Nat.card H) ≃+ H :=
  zmodAddCyclicAddEquiv inferInstance

def embedding (H : AddSubgroup (ZMod q)) : ZMod (Nat.card H) →+ ZMod q :=
  H.subtype.comp (labelEquiv H).toAddMonoidHom

def ratio (H : AddSubgroup (ZMod q)) : ℝ := (Nat.card H : ℝ) / q

theorem ratio_pos (H : AddSubgroup (ZMod q)) : 0 < ratio H :=
  div_pos (by exact_mod_cast (Nat.card_pos : 0 < Nat.card H)) (by exact_mod_cast NeZero.pos q)

theorem ratio_le_one (H : AddSubgroup (ZMod q)) : ratio H ≤ 1 := by
  have hcard : Nat.card H ≤ q := by
    have h := Nat.card_le_card_of_injective (f := fun h : H => (h : ZMod q)) Subtype.val_injective
    simpa only [Nat.card_zmod] using h
  exact (div_le_one (by exact_mod_cast NeZero.pos q : (0 : ℝ) < q)).mpr (by exact_mod_cast hcard)

/-- The same fibres, restricted in the label group only. -/
def restrict (X : Model q ℓ) (H : AddSubgroup (ZMod q)) (hη : X.eta ∈ H) :
    Model (Nat.card H) ℓ where
  prime := X.prime
  large := X.large
  coprime := X.coprime.of_dvd_left (by
    have h := AddSubgroup.card_addSubgroup_dvd_card H
    simpa only [Nat.card_zmod] using h)
  eta := (labelEquiv H).symm ⟨X.eta, hη⟩
  layers := fun i g => X.layers i (embedding H g)
  valid := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro i hi g t ht
      exact X.valid.nonnegative i hi _ t ht
    · intro i hi g
      exact X.valid.closed i hi _
    · intro i j hij hj g
      exact X.valid.nested i j hij hj _
    · simpa only [map_zero] using X.valid.origin
    · intro i j hi hj g h s t hs ht
      simpa only [map_add] using X.valid.additive i j hi hj _ _ s t hs ht
    · have he : embedding H ((labelEquiv H).symm ⟨X.eta, hη⟩) = X.eta := by
        change (labelEquiv H ((labelEquiv H).symm ⟨X.eta, hη⟩)).val = X.eta
        rw [AddEquiv.apply_symm_apply]
      simpa only [he] using X.valid.avoids
  d := X.d
  positive := X.positive
  half := X.half

/-- Sum over `ℤ/q` of a function vanishing off `H` = sum over `ℤ/|H|` through the embedding. -/
theorem sum_eq_sum_embedding (H : AddSubgroup (ZMod q)) (f : ZMod q → ℝ)
    (hf : ∀ g, g ∉ H → f g = 0) :
    ∑ g : ZMod q, f g = ∑ x : ZMod (Nat.card H), f (embedding H x) := by
  classical
  let : Fintype H := Fintype.ofFinite H
  calc
    ∑ g : ZMod q, f g = ∑ g ∈ Finset.univ.filter (fun g : ZMod q => g ∈ H), f g := by
      symm
      apply Finset.sum_subset (Finset.filter_subset _ _)
      intro g _ hg
      exact hf g (by simpa using hg)
    _ = ∑ g : H, f g.val := Finset.sum_subtype _ (fun g => by simp) f
    _ = ∑ x : ZMod (Nat.card H), f (embedding H x) :=
      (Equiv.sum_comp (labelEquiv H).toEquiv (fun g : H => f g.val)).symm

theorem restrict_score (X : Model q ℓ) (H : AddSubgroup (ZMod q)) (hη : X.eta ∈ H)
    (hs : massLabels X ⊆ H) :
    X.score X.d = ratio H * (restrict X H hη).score X.d := by
  have hn : (Nat.card H : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne (Nat.card H)
  have hq : (q : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne q
  have hl : ∀ i ∈ Finset.range (ℓ - 1 + 1), prefixMass (X.layers i) X.d =
      ratio H * prefixMass ((restrict X H hη).layers i) X.d := by
    intro i hi
    have hil : i ≤ ℓ - 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have hsum := sum_eq_sum_embedding H (fun g => intervalMass (X.layers i g) X.d)
      (fun g hg => zero_mass_outside X hs hg hil)
    change (∑ g : ZMod q, intervalMass (X.layers i g) X.d) / (Fintype.card (ZMod q) : ℝ) =
      ((Nat.card H : ℝ) / q) *
        ((∑ g : ZMod (Nat.card H), intervalMass (X.layers i (embedding H g)) X.d) /
          (Fintype.card (ZMod (Nat.card H)) : ℝ))
    rw [hsum]
    simp only [ZMod.card]
    field_simp
  unfold Model.score layerMass
  change _ = ratio H * ((∑ i ∈ Finset.range (ℓ - 1 + 1),
    prefixMass ((restrict X H hη).layers i) X.d) / (ℓ - 1 + 1 : ℕ))
  rw [Finset.sum_congr rfl hl, ← Finset.mul_sum]
  ring

/-- Empty fibres outside `H`. -/
def extend (H : AddSubgroup (ZMod q)) (Ω : ZMod (Nat.card H) → Set ℝ) (g : ZMod q) : Set ℝ := by
  classical
  exact if hg : g ∈ H then Ω ((labelEquiv H).symm ⟨g, hg⟩) else ∅

omit [NeZero q] in
theorem extend_at (H : AddSubgroup (ZMod q)) (Ω : ZMod (Nat.card H) → Set ℝ)
    (g : ZMod (Nat.card H)) : extend H Ω (embedding H g) = Ω g := by
  classical
  have hg : embedding H g ∈ H := (labelEquiv H g).property
  simp only [extend, dite_eq_left hg]
  exact congrArg Ω ((labelEquiv H).symm_apply_apply g)

theorem extend_admissible (X : Model q ℓ) (H : AddSubgroup (ZMod q)) (hη : X.eta ∈ H)
    (Ω : ZMod (Nat.card H) → Set ℝ) (hΩ : TargetAdmissible Ω (restrict X H hη).eta) :
    TargetAdmissible (extend H Ω) X.eta := by
  classical
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro g t ht
    by_cases hg : g ∈ H
    · exact hΩ.nonnegative _ t (by simpa only [extend, dite_eq_left hg] using ht)
    · simp only [extend, dite_eq_right hg, Set.mem_empty_iff_false] at ht
  · intro g
    by_cases hg : g ∈ H
    · simpa only [extend, dite_eq_left hg] using hΩ.closed ((labelEquiv H).symm ⟨g, hg⟩)
    · simp only [extend, dite_eq_right hg, isClosed_empty]
  · simpa only [← map_zero (embedding H), extend_at] using hΩ.origin
  · intro g h s t hs ht
    by_cases hg : g ∈ H
    · by_cases hh : h ∈ H
      · have hs' : s ∈ Ω ((labelEquiv H).symm ⟨g, hg⟩) := by simpa [extend, hg] using hs
        have ht' : t ∈ Ω ((labelEquiv H).symm ⟨h, hh⟩) := by simpa [extend, hh] using ht
        have hm := hΩ.additive _ _ s t hs' ht'
        have he : (⟨g, hg⟩ : H) + ⟨h, hh⟩ = ⟨g + h, H.add_mem hg hh⟩ := Subtype.ext rfl
        have hm' : s + t ∈ Ω ((labelEquiv H).symm ⟨g + h, H.add_mem hg hh⟩) := by
          rw [← he, map_add]
          exact hm
        simpa only [extend, dite_eq_left (H.add_mem hg hh)] using hm'
      · simp [extend, hh] at ht
    · simp [extend, hg] at hs
  · simpa only [restrict, extend, dite_eq_left hη] using hΩ.avoids

theorem extend_mass (H : AddSubgroup (ZMod q)) (Ω : ZMod (Nat.card H) → Set ℝ) (d : ℝ) :
    prefixMass (extend H Ω) d = ratio H * prefixMass Ω d := by
  classical
  have hs := sum_eq_sum_embedding H (fun g => intervalMass (extend H Ω g) d) (by
    intro g hg
    simp [extend, hg, intervalMass])
  simp only [extend_at] at hs
  have hn : (Nat.card H : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne (Nat.card H)
  have hq : (q : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne q
  unfold prefixMass
  rw [hs]
  simp only [ratio, ZMod.card]
  field_simp

theorem restrict_ordinary_le (X : Model q ℓ) (H : AddSubgroup (ZMod q)) (hη : X.eta ∈ H) :
    ratio H * (restrict X H hη).ordinary ≤ X.ordinary := by
  have hr := ratio_pos H
  have hU : 0 ≤ X.ordinary := ordinarySup_nonneg X.eta X.positive.le
  have hs : (restrict X H hη).ordinary ≤ X.ordinary / ratio H := by
    apply csSup_le (s := ordinaryValues (restrict X H hη).eta X.d) ⟨0, Or.inl rfl⟩
    rintro x (rfl | ⟨Ω, hΩ, rfl⟩)
    · exact div_nonneg hU hr.le
    · apply (le_div_iff₀ hr).mpr
      have hp : prefixMass (extend H Ω) X.d ≤ X.ordinary :=
        prefixMass_le_ordinarySup (extend_admissible X H hη Ω hΩ) X.positive.le
      rw [extend_mass] at hp
      simpa only [mul_comm] using hp
  have hm := (le_div_iff₀ hr).mp hs
  simpa only [mul_comm] using hm

/-- Lemma 8.31(ii). -/
theorem paid_of_restrict (X : Model q ℓ) (H : AddSubgroup (ZMod q)) (hη : X.eta ∈ H)
    (hs : massLabels X ⊆ H) (hpaid : (restrict X H hη).Paid) : X.Paid := by
  have hr := ratio_pos H
  have hr1 := ratio_le_one H
  have hU := restrict_ordinary_le X H hη
  have hP := stair_nonneg ℓ X.d
  change (restrict X H hη).score X.d ≤ max (stair ℓ X.d) (restrict X H hη).ordinary at hpaid
  change X.score X.d ≤ max (stair ℓ X.d) X.ordinary
  rw [restrict_score X H hη hs]
  apply (mul_le_mul_of_nonneg_left hpaid hr.le).trans
  rw [mul_max_of_nonneg _ _ hr.le]
  apply max_le
  · exact (mul_le_of_le_one_left hP hr1).trans (le_max_left _ _)
  · exact hU.trans (le_max_right _ _)

/-- A proper subgroup of `ℤ/q` has fewer than `q` elements. -/
theorem card_lt_of_ne_top {H : AddSubgroup (ZMod q)} (hH : H ≠ ⊤) : Nat.card H < q := by
  have h1 := H.card_mul_index
  rw [Nat.card_zmod] at h1
  have h2 := H.one_lt_index_of_ne_top hH
  have h3 : 0 < Nat.card H := Nat.card_pos
  nlinarith

end Shortcut.W8

#print axioms Shortcut.W8.paid_of_eta_outside
#print axioms Shortcut.W8.paid_of_restrict
#print axioms Shortcut.W8.card_lt_of_ne_top
