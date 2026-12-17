module
public import Erdos361.Layered.Upper.Reflect

@[expose] public section


/-! # Two- and three-fold bounds (`lem:up-fullfibre`)

`Pi d b = (2d-1/2-b) + (d-2b)⁺ = max (2d-1/2-b) (3d-1/2-3b)`,
`Tr d b = (4d-1-b) + (d-2b)⁺ = max (4d-1-b) (5d-1-3b)`. -/

set_option autoImplicit false
noncomputable section
open Set MeasureTheory
open Erdos361.Final Erdos361.W0Contract
open CoreJia.RealFiniteGrowth (mass)
open CoreJiaR7 (RelSource)
open CoreJiaR7Counted (exists_point_of_pos)

namespace Shortcut.W8UP

variable {Q : Type*} [Fintype Q] [AddCommGroup Q]

def Pi (d b : ℝ) : ℝ := (2 * d - 1 / 2 - b) + max 0 (d - 2 * b)
def Tr (d b : ℝ) : ℝ := (4 * d - 1 - b) + max 0 (d - 2 * b)

theorem Pi_anti (d : ℝ) {b b' : ℝ} (h : b ≤ b') : Pi d b' ≤ Pi d b := by
  unfold Pi
  have := max_le_max (le_refl (0 : ℝ)) (show d - 2 * b' ≤ d - 2 * b by linarith)
  linarith

theorem Tr_anti (d : ℝ) {b b' : ℝ} (h : b ≤ b') : Tr d b' ≤ Tr d b := by
  unfold Tr
  have := max_le_max (le_refl (0 : ℝ)) (show d - 2 * b' ≤ d - 2 * b by linarith)
  linarith

theorem Pi_dense {d b : ℝ} (h : d / 2 ≤ b) : Pi d b = 2 * d - 1 / 2 - b := by
  unfold Pi; rw [max_eq_left (by linarith), add_zero]
theorem Pi_sparse {d b : ℝ} (h : b ≤ d / 2) : Pi d b = 3 * d - 1 / 2 - 3 * b := by
  unfold Pi; rw [max_eq_right (by linarith)]; ring
theorem Tr_dense {d b : ℝ} (h : d / 2 ≤ b) : Tr d b = 4 * d - 1 - b := by
  unfold Tr; rw [max_eq_left (by linarith), add_zero]
theorem Tr_sparse {d b : ℝ} (h : b ≤ d / 2) : Tr d b = 5 * d - 1 - 3 * b := by
  unfold Tr; rw [max_eq_right (by linarith)]; ring

/-! ## Restriction to the label subgroup -/

theorem restrict_mass' (K : AddSubgroup Q) [Fintype K] {X : Q → Set ℝ} {d : ℝ}
    (hs : ∀ g, (X g ∩ Icc 0 d).Nonempty → g ∈ K) :
    prefixMass (fun k : K => X k) d = (K.index : ℝ) * prefixMass X d := by
  rw [CoreJiaOrdinaryThird.restrict_mass K hs]
  have hn : (Fintype.card Q : ℝ) ≠ 0 := by
    have : Nonempty Q := ⟨0⟩
    exact_mod_cast Fintype.card_ne_zero
  have hc : (Fintype.card K : ℝ) * (K.index : ℝ) = (Fintype.card Q : ℝ) := by
    exact_mod_cast (by simpa [Nat.card_eq_fintype_card] using K.card_mul_index)
  field_simp
  rw [← hc]; ring

theorem restrict_rel {C : Q → Set ℝ} (hC : RelSource C) (K : AddSubgroup Q) :
    RelSource (fun k : K => C k) :=
  ⟨fun k t ht => hC.nonneg _ t ht, fun k => hC.closed _, hC.origin,
    fun _ _ _ _ hs ht => hC.additive _ _ _ _ hs ht⟩

theorem one_le_index (K : AddSubgroup Q) : (1 : ℝ) ≤ K.index := by
  exact_mod_cast Nat.one_le_iff_ne_zero.mpr K.index_ne_zero_of_finite

theorem label_outside {C : Q → Set ℝ} {d : ℝ} (hd : 0 ≤ d) {α : Q} {B : ℝ}
    (hJ : ∀ J : AddSubgroup Q, α ∉ J → d / J.index ≤ B) (hb : B < prefixMass C d) :
    α ∈ labels C d := by
  by_contra h
  have := CoreJiaOrdinaryThird.support_capacity (Ω := C) (labels C d) hd
    (fun g hg => AddSubgroup.subset_closure hg)
  linarith [hJ _ h]

/-- A hole at time `≥ h` forces `μ(C;h) ≤ h/2` (`lem:half-density-ray`). -/
theorem half_of_hole {C : Q → Set ℝ} (hC : RelSource C) {h t : ℝ} {g : Q} (h0 : 0 ≤ h)
    (ht : h ≤ t) (hn : t ∉ C g) : prefixMass C h ≤ h / 2 := by
  rcases h0.eq_or_lt with rfl | h0
  · have := CoreJiaR7Counted.prefixMass_le_self C (le_refl (0 : ℝ)); linarith
  by_contra hlt
  push Not at hlt
  exact hn (CoreJia.DenseConductor.ray_of_strict_half_density C hC.origin hC.closed hC.additive
    h0 hlt g (show 2 * (h - prefixMass C h) ≤ t by linarith))

/-- **Two-fold bound.** -/
theorem pair_le {C U W : Q → Set ℝ} (hC : RelSource C) {d : ℝ} (hd1 : 1 / 3 ≤ d) (hd2 : d ≤ 1 / 2)
    (h3 : d < 3 * prefixMass C d) {α : Q} (hα : α ∈ labels C d)
    (hUm : ∀ q, MeasurableSet (U q)) (hWm : ∀ q, MeasurableSet (W q))
    (hUC : ∀ q t, t ∈ U q → t ∈ Icc 0 d → t ∈ C q) (hWC : ∀ q t, t ∈ W q → t ∈ Icc 0 d → t ∈ C q)
    (hU : 0 < prefixMass U d) (hW : 0 < prefixMass W d)
    (hav : ∀ g h s t, s ∈ U g → t ∈ W h → s ∈ Icc 0 d → t ∈ Icc 0 d →
      1 - (s + t) ∉ C (α - (g + h))) :
    prefixMass U d + prefixMass W d ≤ Pi d (prefixMass C d) := by
  classical
  set K := labels C d with hK
  let _ : Fintype K := Fintype.ofFinite K
  have hsC : ∀ g, (C g ∩ Icc 0 d).Nonempty → g ∈ K := fun g ⟨t, ht, htd⟩ => labels_mem ht htd
  have hsU : ∀ g, (U g ∩ Icc 0 d).Nonempty → g ∈ K := fun g ⟨t, ht, htd⟩ =>
    labels_mem (hUC g t ht htd) htd
  have hsW : ∀ g, (W g ∩ Icc 0 d).Nonempty → g ∈ K := fun g ⟨t, ht, htd⟩ =>
    labels_mem (hWC g t ht htd) htd
  have eC := restrict_mass' K hsC
  have eU := restrict_mass' K hsU
  have eW := restrict_mass' K hsW
  have hi := one_le_index K
  set i : ℝ := (K.index : ℝ)
  set b := prefixMass C d
  have hC' := restrict_rel hC K
  have hgen : labels (fun k : K => C k) d = ⊤ := AddSubgroup.closure_preimage_eq_top _
  have hb0 : 0 < b := by linarith
  have hib : b ≤ i * b := by nlinarith
  have hv := vacancy hC' (by linarith) (by linarith) (by rw [eC]; linarith) hgen
  rw [eC] at hv
  have hU' : 0 < prefixMass (fun k : K => U k) d := by rw [eU]; positivity
  have hW' : 0 < prefixMass (fun k : K => W k) d := by rw [eW]; positivity
  have hav' : ∀ (g h : K) (s t : ℝ), s ∈ U g → t ∈ W h → s ∈ Icc 0 d → t ∈ Icc 0 d →
      1 - (s + t) ∉ C (((⟨α, hα⟩ : K) - (g + h) : K) : Q) := fun g h s t hs ht hsd htd => by
    simpa using hav g h s t hs ht hsd htd
  have h1 := two_miss (C := fun k : K => C k) (fun q => (hC'.closed q).measurableSet)
    (fun q => hUm _) (fun q => hWm _) (α := ⟨α, hα⟩) hU' hW'
    (fun g h s t hs ht hsd htd _ => hav' g h s t hs ht hsd htd)
  have h2 := miss_le (C := fun k : K => C k) (fun q => (hC'.closed q).measurableSet)
    (⟨α, hα⟩ : K) (τ := d + d) (by linarith) (by linarith)
  obtain ⟨g, s, hs, hsd⟩ := exists_point_of_pos hU'
  obtain ⟨h, t, ht, htd⟩ := exists_point_of_pos hW'
  have h5 := half_of_hole hC' (h := 1 - (d + d)) (by linarith)
    (by linarith [hsd.2, htd.2]) (hav' g h s t hs ht hsd htd)
  rw [eU, eW] at h1
  unfold Pi
  have key : i * (prefixMass U d + prefixMass W d) ≤
      (2 * d - 1 / 2 - i * b) + max 0 (d - 2 * (i * b)) := by linarith
  rcases max_cases 0 (d - 2 * (i * b)) with ⟨e, _⟩ | ⟨e, _⟩ <;> rw [e] at key
  · have : prefixMass U d + prefixMass W d ≤ 2 * d - 1 / 2 - b := by
      by_contra hn; push Not at hn
      nlinarith [mul_pos (lt_of_lt_of_le one_pos hi) (sub_pos.mpr hn),
        mul_nonneg (sub_nonneg.mpr hi) (by linarith : (0 : ℝ) ≤ 2 * d - 1 / 2)]
    linarith [le_max_left 0 (d - 2 * b)]
  · have : prefixMass U d + prefixMass W d ≤ 3 * d - 1 / 2 - 3 * b := by
      by_contra hn; push Not at hn
      nlinarith [mul_pos (lt_of_lt_of_le one_pos hi) (sub_pos.mpr hn),
        mul_nonneg (sub_nonneg.mpr hi) (by linarith : (0 : ℝ) ≤ 3 * d - 1 / 2)]
    linarith [le_max_right 0 (d - 2 * b)]

/-- **Three-fold bound.** -/
theorem triple_le {C U V W : Q → Set ℝ} (hC : RelSource C) {d : ℝ} (hd1 : 1 / 3 ≤ d)
    (hd2 : d ≤ 1 / 2) (h3 : d < 3 * prefixMass C d) {α : Q} (hα : α ∈ labels C d)
    (hUm : ∀ q, MeasurableSet (U q)) (hVc : ∀ q, IsClosed (V q)) (hWc : ∀ q, IsClosed (W q))
    (hUC : ∀ q t, t ∈ U q → t ∈ Icc 0 d → t ∈ C q) (hVC : ∀ q t, t ∈ V q → t ∈ Icc 0 d → t ∈ C q)
    (hWC : ∀ q t, t ∈ W q → t ∈ Icc 0 d → t ∈ C q)
    (hU : 0 < prefixMass U d) (hV : 0 < prefixMass V d) (hW : 0 < prefixMass W d)
    (hav : ∀ g h k s t r, s ∈ U g → t ∈ V h → r ∈ W k → s ∈ Icc 0 d → t ∈ Icc 0 d → r ∈ Icc 0 d →
      s + (t + r) ≤ 1 → 1 - (s + (t + r)) ∉ C (α - (g + (h + k)))) :
    prefixMass U d + (prefixMass V d + prefixMass W d) ≤ Tr d (prefixMass C d) := by
  classical
  set K := labels C d with hK
  let _ : Fintype K := Fintype.ofFinite K
  have hsC : ∀ g, (C g ∩ Icc 0 d).Nonempty → g ∈ K := fun g ⟨t, ht, htd⟩ => labels_mem ht htd
  have hsub : ∀ {X : Q → Set ℝ}, (∀ q t, t ∈ X q → t ∈ Icc 0 d → t ∈ C q) →
      ∀ g, (X g ∩ Icc 0 d).Nonempty → g ∈ K := fun hX g ⟨t, ht, htd⟩ =>
    labels_mem (hX g t ht htd) htd
  have eC := restrict_mass' K hsC
  have eU := restrict_mass' K (hsub hUC)
  have eV := restrict_mass' K (hsub hVC)
  have eW := restrict_mass' K (hsub hWC)
  have hi := one_le_index K
  set i : ℝ := (K.index : ℝ)
  set b := prefixMass C d
  have hC' := restrict_rel hC K
  have hgen : labels (fun k : K => C k) d = ⊤ := AddSubgroup.closure_preimage_eq_top _
  have hb0 : 0 < b := by linarith
  have hib : b ≤ i * b := by nlinarith
  have hv := vacancy hC' (by linarith) (by linarith) (by rw [eC]; linarith) hgen
  rw [eC] at hv
  have hU' : 0 < prefixMass (fun k : K => U k) d := by rw [eU]; positivity
  have hV' : 0 < prefixMass (fun k : K => V k) d := by rw [eV]; positivity
  have hW' : 0 < prefixMass (fun k : K => W k) d := by rw [eW]; positivity
  have h1 := three_miss (C := fun k : K => C k) (fun q => (hC'.closed q).measurableSet)
    (fun q => hUm _) (fun q => hVc _) (fun q => hWc _) (α := ⟨α, hα⟩) hU' hV' hW'
    (fun g h k s t r hs ht hr hsd htd hrd h1 => by
      simpa using hav g h k s t r hs ht hr hsd htd hrd h1)
  have h2 := miss_le_long (C := fun k : K => C k) (fun q => (hC'.closed q).measurableSet)
    (⟨α, hα⟩ : K) (τ := d + (d + d)) (by linarith)
  rw [eU, eV, eW] at h1
  unfold Tr
  set S := prefixMass U d + (prefixMass V d + prefixMass W d) with hS
  have key : i * S ≤ (4 * d - 1 - i * b) + max 0 (d - 2 * (i * b)) := by
    rw [hS]; linarith
  rcases max_cases 0 (d - 2 * (i * b)) with ⟨e, _⟩ | ⟨e, _⟩ <;> rw [e] at key
  · have : S ≤ 4 * d - 1 - b := by
      by_contra hn; push Not at hn
      nlinarith [mul_pos (lt_of_lt_of_le one_pos hi) (sub_pos.mpr hn),
        mul_nonneg (sub_nonneg.mpr hi) (by linarith : (0 : ℝ) ≤ 4 * d - 1)]
    linarith [le_max_left 0 (d - 2 * b)]
  · have : S ≤ 5 * d - 1 - 3 * b := by
      by_contra hn; push Not at hn
      nlinarith [mul_pos (lt_of_lt_of_le one_pos hi) (sub_pos.mpr hn),
        mul_nonneg (sub_nonneg.mpr hi) (by linarith : (0 : ℝ) ≤ 5 * d - 1)]
    linarith [le_max_right 0 (d - 2 * b)]

end Shortcut.W8UP
end

#print axioms Shortcut.W8UP.pair_le
#print axioms Shortcut.W8UP.triple_le
