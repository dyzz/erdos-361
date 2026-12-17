module
public import Leanify.Exit3.MG
public import CoreJiaR7Bridge

@[expose] public section


/-! merged module `Leanify.ScalarR4.Source` (cj_cluster): `Leanify.ScalarR4.Growth`, `Leanify.ScalarR4.Source` -/

section
-- from `Leanify.ScalarR4.Growth`
set_option autoImplicit false
noncomputable section
open MeasureTheory Set
open scoped BigOperators Pointwise

namespace Leanify.ScalarR4

/-- The trivial labelling of `ℕ` by `Unit`. -/
def unitLab : Leanify.Exit3.Labelling Unit where
  f := 0
  surj := fun _ => ⟨0, rfl⟩
  period := rfl

theorem mass_unit (A : Unit → Set ℝ) : Leanify.Exit3.mass A = (volume (A ())).toReal := by
  simp [Leanify.Exit3.mass]

theorem fiter_unit (A : Set ℝ) (k : ℕ) :
    Leanify.Exit3.fiter (fun _ : Unit => A) (fun _ : Unit => A) k () = (k + 1) • A := by
  induction k with
  | zero => simp [Leanify.Exit3.fiter]
  | succ k ih =>
    have hu : (⋃ g : Unit, Leanify.Exit3.fiter (fun _ : Unit => A) (fun _ : Unit => A) k g + A)
        = Leanify.Exit3.fiter (fun _ : Unit => A) (fun _ : Unit => A) k () + A := by
      ext x; simp only [Set.mem_iUnion]
      exact ⟨fun ⟨⟨⟩, h⟩ => h, fun h => ⟨(), h⟩⟩
    show (⋃ g : Unit, Leanify.Exit3.fiter (fun _ : Unit => A) (fun _ : Unit => A) k g + A) = _
    rw [hu, ih, succ_nsmul _ (k + 1)]


/-- **Summed growth.** `|(k+1)A| ≥ e + Σ_{j<k} min(ρ, (j+2)e)`. -/
theorem growth_sum (A : Set ℝ) {ρ : ℝ} (hA : IsCompact A) (hsub : A ⊆ Icc 0 ρ)
    (h0 : (0 : ℝ) ∈ A) (hρ : ρ ∈ A) (k : ℕ) :
    (volume A).toReal + ∑ j ∈ Finset.range k,
        min ρ ((volume A).toReal + (j + 1) * (volume A).toReal) ≤
      (volume ((k + 1) • A)).toReal := by
  have h := Leanify.Exit3.mixed_growth unitLab (fun _ : Unit => A) (fun _ : Unit => A)
    (fun _ => hA) (fun _ => hA) (fun _ => hsub) (fun _ => hsub) h0 ⟨(), hρ⟩
    (Subsingleton.elim _ _) ⟨(), 0, h0⟩ k
  simp only [mass_unit] at h
  rw [fiter_unit] at h
  exact h

/-- **(G).** `|(k+1)A| ≥ e + k · min(ρ, 2e)`. -/
theorem growth_iter (A : Set ℝ) {ρ : ℝ} (hA : IsCompact A) (hsub : A ⊆ Icc 0 ρ)
    (h0 : (0 : ℝ) ∈ A) (hρ : ρ ∈ A) (k : ℕ) :
    (volume A).toReal + k * min ρ (2 * (volume A).toReal) ≤
      (volume ((k + 1) • A)).toReal := by
  refine le_trans ?_ (growth_sum A hA hsub h0 hρ k)
  have he : 0 ≤ (volume A).toReal := ENNReal.toReal_nonneg
  have : ∑ j ∈ Finset.range k, min ρ (2 * (volume A).toReal) ≤
      ∑ j ∈ Finset.range k, min ρ ((volume A).toReal + (j + 1) * (volume A).toReal) := by
    refine Finset.sum_le_sum (fun j _ => min_le_min le_rfl ?_)
    have : (0 : ℝ) ≤ j * (volume A).toReal := mul_nonneg (Nat.cast_nonneg _) he
    nlinarith
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at this
  linarith

/-- **(E), self form.** `|A + A| ≥ e + min(ρ, 2e)`. -/
theorem endpoint_gain (A : Set ℝ) {ρ : ℝ} (hA : IsCompact A) (hsub : A ⊆ Icc 0 ρ)
    (h0 : (0 : ℝ) ∈ A) (hρ : ρ ∈ A) :
    (volume A).toReal + min ρ (2 * (volume A).toReal) ≤ (volume (A + A)).toReal := by
  have h := growth_iter A hA hsub h0 hρ 1
  rw [show ((1 : ℕ) + 1) • A = A + A from by rw [show (1 : ℕ) + 1 = 2 from rfl, two_nsmul]]
    at h
  simpa using h

end Leanify.ScalarR4
end
end

section
-- from `Leanify.ScalarR4.Source`
set_option autoImplicit false
noncomputable section
open MeasureTheory Set
open scoped BigOperators Pointwise

namespace Leanify.ScalarR4
open CoreJiaR7 Erdos361.W0Contract

/-- `F(d) = |M ∩ [0,d]|`. -/
def Fm (M : Unit → Set ℝ) (d : ℝ) : ℝ := intervalMass (M ()) d

/-- `T(d) = |J ∩ [0,d]|`, `J = M \ (1 - M)`. -/
def Tm (M : Unit → Set ℝ) (d : ℝ) : ℝ := intervalMass (safe M 0 ()) d

theorem prefixMass_unit (Ω : Unit → Set ℝ) (d : ℝ) : prefixMass Ω d = intervalMass (Ω ()) d := by
  simp [prefixMass]

theorem vol_inter_Icc_ne_top (A : Set ℝ) (d : ℝ) : volume (A ∩ Icc 0 d) ≠ ⊤ :=
  ne_top_of_le_ne_top (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top)
    (measure_mono Set.inter_subset_right)

theorem intervalMass_nonneg (A : Set ℝ) (d : ℝ) : 0 ≤ intervalMass A d := ENNReal.toReal_nonneg

theorem intervalMass_mono (A : Set ℝ) {d0 d : ℝ} (h : d0 ≤ d) :
    intervalMass A d0 ≤ intervalMass A d :=
  ENNReal.toReal_mono (vol_inter_Icc_ne_top A d)
    (measure_mono (Set.inter_subset_inter_right _ (Icc_subset_Icc le_rfl h)))

/-- 1-Lipschitz growth of `intervalMass` in the cut. -/
theorem intervalMass_lip (A : Set ℝ) {d0 d : ℝ} (h : d0 ≤ d) :
    intervalMass A d ≤ intervalMass A d0 + (d - d0) := by
  unfold intervalMass
  have hsub : A ∩ Icc 0 d ⊆ (A ∩ Icc 0 d0) ∪ Ioc d0 d := by
    rintro t ⟨ht, h1, h2⟩
    by_cases htd : t ≤ d0
    · exact Or.inl ⟨ht, h1, htd⟩
    · exact Or.inr ⟨lt_of_not_ge htd, h2⟩
  have hm := (measure_mono (μ := volume) hsub).trans (measure_union_le _ _)
  rw [Real.volume_Ioc] at hm
  have := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨vol_inter_Icc_ne_top A d0,
    ENNReal.ofReal_ne_top⟩) hm
  rwa [ENNReal.toReal_add (vol_inter_Icc_ne_top A d0) ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal (by linarith)] at this

/-- If no point of `A` lies in `(d0,d]`, the mass does not grow. -/
theorem exists_mem_of_lt (A : Set ℝ) {d0 d : ℝ} (h : intervalMass A d0 < intervalMass A d) :
    ∃ j ∈ A, d0 < j ∧ j ≤ d := by
  by_contra hne
  push Not at hne
  apply (lt_irrefl _ (lt_of_lt_of_le h _))
  apply ENNReal.toReal_mono (vol_inter_Icc_ne_top A d0) (measure_mono _)
  rintro t ⟨ht, h1, h2⟩
  exact ⟨ht, h1, by by_contra hc; exact absurd h2 (not_le.mpr (hne t ht (lt_of_not_ge hc)))⟩

theorem unit_add : ((() : Unit) + ()) = () := rfl

theorem vol_reflect_c (B : Set ℝ) (c : ℝ) : volume {t : ℝ | c - t ∈ B} = volume B := by
  have : {t : ℝ | c - t ∈ B} = (fun t => -t) ⁻¹' ((fun t => c + t) ⁻¹' B) := by
    ext t; simp [sub_eq_add_neg]
  rw [this, Measure.measure_preimage_neg, measure_preimage_add]

/-- **Exact conductor reflection at an actual non-member.** If `c ∉ M` then `2F(c) ≤ c`. -/
theorem two_F_le {M : Unit → Set ℝ} (hM : RelSource M) {c : ℝ} (hc0 : 0 ≤ c) (hc : c ∉ M ()) :
    2 * intervalMass (M ()) c ≤ c := by
  set S := M () ∩ Icc 0 c with hS
  set R := {t : ℝ | c - t ∈ S} with hR
  have hSm : MeasurableSet S := ((hM.closed ()).inter isClosed_Icc).measurableSet
  have hRm : MeasurableSet R :=
    hSm.preimage (measurable_const.sub measurable_id)
  have hdisj : Disjoint S R := by
    rw [Set.disjoint_left]
    rintro t ⟨ht, -⟩ ⟨ht', -⟩
    apply hc
    have := hM.additive () () t (c - t) ht ht'
    rwa [unit_add, add_sub_cancel] at this
  have hRsub : S ∪ R ⊆ Icc 0 c := by
    rintro t (⟨-, ht⟩ | ⟨-, h1, h2⟩)
    · exact ht
    · exact ⟨by linarith, by linarith⟩
  have hvol := measure_mono (μ := volume) hRsub
  rw [measure_union hdisj hRm, hR, vol_reflect_c, Real.volume_Icc, sub_zero] at hvol
  have hfin : volume S ≠ ⊤ := vol_inter_Icc_ne_top _ _
  have := ENNReal.toReal_mono ENNReal.ofReal_ne_top hvol
  rw [ENNReal.toReal_add hfin hfin, ENNReal.toReal_ofReal hc0] at this
  show 2 * (volume S).toReal ≤ c
  linarith

/-- **Birth bound.** An actual safe point `j ∈ [1/3,1/2]` has `F(j) ≤ (5j-1)/6`. -/
theorem birth_bound {M : Unit → Set ℝ} (hM : RelSource M) {j : ℝ} (hj : j ∈ safe M 0 ())
    (h1 : 1 / 3 ≤ j) (h2 : j ≤ 1 / 2) : Fm M j ≤ (5 * j - 1) / 6 := by
  set A := M () ∩ Icc 0 j with hA
  have hAc : IsCompact A := isCompact_Icc.inter_left (hM.closed ())
  have h0 : (0 : ℝ) ∈ A := ⟨hM.origin, le_rfl, by linarith⟩
  have hjA : j ∈ A := ⟨hj.1, by linarith, le_rfl⟩
  have hgain := endpoint_gain A hAc Set.inter_subset_right h0 hjA
  set c := 1 - j with hcdef
  have hcM : c ∉ M () := by
    intro h; apply hj.2; simpa using h
  have h2F := two_F_le hM (by linarith) hcM
  -- `A + A ⊆ (M ∩ [0,c]) ∪ (c, 2j]`
  have hsub : A + A ⊆ (M () ∩ Icc 0 c) ∪ Ioc c (2 * j) := by
    rintro _ ⟨s, ⟨hs, hs0, hs1⟩, t, ⟨ht, ht0, ht1⟩, rfl⟩
    have hst : s + t ∈ M () := by
      have := hM.additive () () s t hs ht; rwa [unit_add] at this
    by_cases hle : s + t ≤ c
    · exact Or.inl ⟨hst, by linarith, hle⟩
    · exact Or.inr ⟨lt_of_not_ge hle, by linarith⟩
  have hm := (measure_mono (μ := volume) hsub).trans (measure_union_le _ _)
  rw [Real.volume_Ioc] at hm
  have hfin := vol_inter_Icc_ne_top (M ()) c
  have hAA := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hfin, ENNReal.ofReal_ne_top⟩) hm
  rw [ENNReal.toReal_add hfin ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal (by linarith)]
    at hAA
  have hFc : (volume (M () ∩ Icc 0 c)).toReal = intervalMass (M ()) c := rfl
  have hFj : (volume A).toReal = Fm M j := rfl
  rw [hFj] at hgain
  rcases le_total j (2 * Fm M j) with hmin | hmin
  · rw [min_eq_left hmin] at hgain; linarith
  · rw [min_eq_right hmin] at hgain; linarith

end Leanify.ScalarR4
end
end
