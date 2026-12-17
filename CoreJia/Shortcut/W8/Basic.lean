module
public import CoreJia.Contract
public import UnitST

@[expose] public section


/-!
# W8RED basic tools (light; E361-side imports only)

* relabelling by additive equivalences (`admissible_relabel`, `prefixMass_relabel`, `ordinarySup_relabel`;
  same proofs as the private ones in `UnitST`);
* pullback along a surjection (Lemma 8.5(i)); copied from `CoreJiaR7Bridge` (`prefixMass_comp`,
  `ordinarySup_pullback`), which sits in the old CoreJia assembly closure;
* the grade lift (Lemma 8.3 / Prop 5.4 reverse construction), copied from `CoreJiaR7Bridge.gradeLift`;
  no coprimality is needed (W1, FIX-2);
* deletion of points near time zero (`trunc`), the elementary replacement of Lemma 3.7 used in Lemma 8.38:
  it works for every `d` (W1, FIX-2 remark).
-/

set_option autoImplicit false

noncomputable section

open Set MeasureTheory
open scoped BigOperators

namespace Shortcut.W8
open Erdos361.Final Erdos361.W0Contract

section Relabel

theorem admissible_relabel {A B : Type*} [AddCommGroup A] [AddCommGroup B]
    (E : A ≃+ B) {Ω : A → Set ℝ} {ν : A} (hΩ : TargetAdmissible Ω ν) :
    TargetAdmissible (Ω ∘ E.symm) (E ν) := by
  refine ⟨fun x t ht => hΩ.nonnegative _ t ht, fun x => hΩ.closed _, ?_, ?_, ?_⟩
  · simpa only [Function.comp_apply, map_zero] using hΩ.origin
  · intro x y s t hs ht
    simpa only [Function.comp_apply, map_add] using hΩ.additive (E.symm x) (E.symm y) s t hs ht
  · simpa only [Function.comp_apply, AddEquiv.symm_apply_apply] using hΩ.avoids

theorem prefixMass_relabel {A B : Type*} [Fintype A] [Fintype B]
    [AddCommGroup A] [AddCommGroup B] (E : A ≃+ B) (Ω : A → Set ℝ) (d : ℝ) :
    prefixMass (Ω ∘ E.symm) d = prefixMass Ω d := by
  have hs := E.symm.toEquiv.sum_comp (fun x => intervalMass (Ω x) d)
  unfold prefixMass
  exact congrArg₂ (· / ·) hs (congrArg (fun n : ℕ => (n : ℝ))
    (Fintype.card_congr E.symm.toEquiv))

theorem ordinarySup_relabel {A B : Type*} [Fintype A] [Fintype B]
    [AddCommGroup A] [AddCommGroup B] (E : A ≃+ B) (ν : A) {d : ℝ} (hd : 0 ≤ d) :
    ordinarySup (E ν) d ≤ ordinarySup ν d := by
  refine csSup_le (s := ordinaryValues (E ν) d) ⟨0, Or.inl rfl⟩ ?_
  rintro x (rfl | ⟨Ω, hΩ, rfl⟩)
  · exact le_csSup (ordinaryValues_bdd ν hd) (Or.inl rfl)
  · have hs := admissible_relabel E.symm hΩ
    rw [E.symm_apply_apply] at hs
    apply le_csSup (ordinaryValues_bdd ν hd)
    exact Or.inr ⟨_, hs, (prefixMass_relabel E.symm Ω d).symm⟩

theorem ordinarySup_relabel_eq {A B : Type*} [Fintype A] [Fintype B]
    [AddCommGroup A] [AddCommGroup B] (E : A ≃+ B) (ν : A) {d : ℝ} (hd : 0 ≤ d) :
    ordinarySup (E ν) d = ordinarySup ν d := by
  refine le_antisymm (ordinarySup_relabel E ν hd) ?_
  have h := ordinarySup_relabel E.symm (E ν) hd
  rwa [E.symm_apply_apply] at h

end Relabel

section Pullback

/-- Copied from `CoreJiaR7Bridge.prefixMass_comp`. -/
theorem prefixMass_comp {G H : Type*} [Fintype G] [AddCommGroup G] [Fintype H] [AddCommGroup H]
    (π : G →+ H) (hs : Function.Surjective π) (Ω : H → Set ℝ) (d : ℝ) :
    prefixMass (fun g => Ω (π g)) d = prefixMass Ω d := by
  classical
  unfold prefixMass
  set f : H → ℝ := fun h => intervalMass (Ω h) d with hf
  set c := (Finset.univ.filter (fun g : G => π g = 0)).card with hc
  have hfib : ∀ h : H, (Finset.univ.filter (fun g : G => π g = h)).card = c := by
    intro h
    obtain ⟨x, rfl⟩ := hs h
    exact AddMonoidHom.card_fiber_eq_of_mem_range π ⟨x, rfl⟩ ⟨0, map_zero π⟩
  have himg : (Finset.univ : Finset G).image π = Finset.univ :=
    Finset.image_univ_of_surjective hs
  have h1 : ∑ g : G, f (π g) = (c : ℝ) * ∑ h : H, f h := by
    rw [Finset.sum_comp f π, himg, Finset.mul_sum]
    refine Finset.sum_congr rfl fun h _ => ?_
    rw [hfib h, nsmul_eq_mul]
  have h2 : Fintype.card G = c * Fintype.card H := by
    have := Finset.card_eq_sum_card_fiberwise (f := π) (s := Finset.univ) (t := Finset.univ)
      (fun _ _ => Finset.mem_univ _)
    simp only [hfib, Finset.sum_const, smul_eq_mul, Finset.card_univ] at this
    rw [this, mul_comm]
  have hG : (Fintype.card G : ℝ) ≠ 0 := by
    have : Nonempty G := ⟨0⟩
    exact_mod_cast Fintype.card_ne_zero
  have hc0 : (c : ℝ) ≠ 0 := by
    intro h0
    apply hG
    rw [h2]
    push_cast
    rw [h0, zero_mul]
  have hH : (Fintype.card H : ℝ) ≠ 0 := by
    have : Nonempty H := ⟨0⟩
    exact_mod_cast Fintype.card_ne_zero
  change (∑ g : G, f (π g)) / _ = _
  rw [h1, h2]
  push_cast
  field_simp

/-- Lemma 8.5(i): `U_H ≤ U_G` along a surjection. Copied from `CoreJiaR7Bridge.ordinarySup_pullback`. -/
theorem ordinarySup_pullback {G H : Type*} [Fintype G] [AddCommGroup G] [Fintype H]
    [AddCommGroup H] (π : G →+ H) (hs : Function.Surjective π) (ν : G) {d : ℝ} (hd : 0 ≤ d) :
    ordinarySup (π ν) d ≤ ordinarySup ν d := by
  refine csSup_le ⟨0, Or.inl rfl⟩ ?_
  have h0 : (0 : ℝ) ≤ ordinarySup ν d := le_csSup (ordinaryValues_bdd ν hd) (Or.inl rfl)
  rintro x (rfl | ⟨Ω, hΩ, rfl⟩)
  · exact h0
  · rw [← prefixMass_comp π hs Ω d]
    refine le_csSup (ordinaryValues_bdd ν hd) (Or.inr ⟨fun g => Ω (π g), ?_, rfl⟩)
    exact ⟨fun g t h => hΩ.nonnegative _ t h, fun g => hΩ.closed _, by simpa using hΩ.origin,
      fun g h s t hs' ht' => by simpa using hΩ.additive _ _ _ _ hs' ht', hΩ.avoids⟩

theorem ordinarySup_nonneg {Q : Type*} [Fintype Q] [AddCommGroup Q] (ν : Q) {d : ℝ} (hd : 0 ≤ d) :
    0 ≤ ordinarySup ν d :=
  le_csSup (ordinaryValues_bdd ν hd) (Or.inl rfl)

theorem prefixMass_le_ordinarySup {Q : Type*} [Fintype Q] [AddCommGroup Q] {ν : Q}
    {Ω : Q → Set ℝ} (hΩ : TargetAdmissible Ω ν) {d : ℝ} (hd : 0 ≤ d) :
    prefixMass Ω d ≤ ordinarySup ν d :=
  le_csSup (ordinaryValues_bdd ν hd) (Or.inr ⟨Ω, hΩ, rfl⟩)

end Pullback

section GradeLift
variable {Q : Type*} [AddCommGroup Q]

/-- The grade lift of a layer family to `Q × C_{n+1}` (copied from `CoreJiaR7Bridge.gradeLift`). -/
def gradeLift (n : ℕ) (D : ℕ → Q → Set ℝ) : Q × ZMod (n + 1) → Set ℝ :=
  fun x => D x.2.val x.1

theorem val_le (n : ℕ) (i : ZMod (n + 1)) : i.val ≤ n := Nat.lt_succ_iff.mp (ZMod.val_lt i)

/-- Prop 5.4 reverse construction / Lemma 8.3; no coprimality between `|Q|` and `n+1` is used. -/
theorem gradeLift_admissible {n : ℕ} {η : Q} {D : ℕ → Q → Set ℝ} (hD : Layered n η D) :
    TargetAdmissible (gradeLift n D) (η, -1) where
  nonnegative := fun x t ht => hD.nonnegative _ (val_le n x.2) _ _ ht
  closed := fun x => hD.closed _ (val_le n x.2) _
  origin := by simpa [gradeLift] using hD.origin
  additive := by
    rintro ⟨g, i⟩ ⟨h, j⟩ s t hs ht
    have key := hD.additive _ _ (val_le n i) (val_le n j) _ _ _ _ hs ht
    simp only [gradeLift, Prod.mk_add_mk] at *
    rw [ZMod.val_add]
    by_cases hc : i.val + j.val ≤ n
    · rw [Nat.mod_eq_of_lt (Nat.lt_succ_of_le hc)]
      rwa [min_eq_left hc] at key
    · have hc' : n ≤ i.val + j.val := by omega
      rw [min_eq_right hc'] at key
      have hlt : (i.val + j.val) % (n + 1) ≤ n := Nat.lt_succ_iff.mp (Nat.mod_lt _ (by omega))
      exact hD.nested _ _ hlt le_rfl _ key
  avoids := by
    have := hD.avoids
    simpa [gradeLift, ZMod.val_neg_one] using this

theorem prefixMass_gradeLift [Fintype Q] (n : ℕ) (D : ℕ → Q → Set ℝ) (d : ℝ) :
    prefixMass (gradeLift n D) d = layerMass n D d := by
  unfold layerMass gradeLift
  simp only [prefixMass]
  rw [Fintype.sum_prod_type_right]
  have hsum : ∀ f : ℕ → ℝ, ∑ i : ZMod (n + 1), f i.val = ∑ i ∈ Finset.range (n + 1), f i := by
    intro f
    exact Fin.sum_univ_eq_sum_range f (n + 1)
  rw [hsum (fun i => ∑ g : Q, intervalMass (D i g) d)]
  have hq : (Fintype.card Q : ℝ) ≠ 0 := by
    have : Nonempty Q := ⟨0⟩
    exact_mod_cast Fintype.card_ne_zero
  have hl : ((n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  rw [Fintype.card_prod, ZMod.card, ← Finset.sum_div]
  push_cast
  field_simp

/-- Lemma 8.3: `Φ ≤ U_{Q × C_{n+1}, (η,-1)}`. -/
theorem layerMass_le_gradeSup [Fintype Q] {n : ℕ} {η : Q} {D : ℕ → Q → Set ℝ}
    (hD : Layered n η D) {d : ℝ} (hd : 0 ≤ d) :
    layerMass n D d ≤ ordinarySup ((η, -1) : Q × ZMod (n + 1)) d := by
  rw [← prefixMass_gradeLift]
  exact prefixMass_le_ordinarySup (gradeLift_admissible hD) hd

end GradeLift

section Trunc
variable {Q : Type*} [AddCommGroup Q]

/-- Delete all points of time `< ε`, then put the origin back at label `0`. -/
def trunc (ε : ℝ) (Ω : Q → Set ℝ) (g : Q) : Set ℝ :=
  (Ω g ∩ Ici ε) ∪ {t | g = 0 ∧ t = 0}

theorem trunc_admissible {ε : ℝ} (hε : 0 ≤ ε) {Ω : Q → Set ℝ} {ν : Q}
    (hΩ : TargetAdmissible Ω ν) : TargetAdmissible (trunc ε Ω) ν := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rintro g t (⟨ht, -⟩ | ⟨-, rfl⟩)
    · exact hΩ.nonnegative g t ht
    · exact le_rfl
  · intro g
    refine (IsClosed.inter (hΩ.closed g) isClosed_Ici).union ?_
    by_cases hg : g = 0
    · simp only [hg, true_and]
      exact isClosed_singleton
    · simp only [hg, false_and, setOf_false]
      exact isClosed_empty
  · exact Or.inr ⟨rfl, rfl⟩
  · rintro g h s t (⟨hs, hsε⟩ | ⟨rfl, rfl⟩) (⟨ht, htε⟩ | ⟨rfl, rfl⟩)
    · refine Or.inl ⟨hΩ.additive g h s t hs ht, ?_⟩
      have := hΩ.nonnegative g s hs
      simp only [mem_Ici] at *
      linarith
    · rw [add_zero, add_zero]; exact Or.inl ⟨hs, hsε⟩
    · rw [zero_add, zero_add]; exact Or.inl ⟨ht, htε⟩
    · exact Or.inr ⟨by simp, by simp⟩
  · rintro (⟨h1, -⟩ | ⟨-, h1⟩)
    · exact hΩ.avoids h1
    · exact one_ne_zero h1

theorem trunc_zero {ε : ℝ} (hε : 0 < ε) (Ω : Q → Set ℝ) (x : Q) (hx : (0 : ℝ) ∈ trunc ε Ω x) :
    x = 0 := by
  rcases hx with ⟨-, h⟩ | ⟨h, -⟩
  · exact absurd (mem_Ici.mp h) (not_le.mpr hε)
  · exact h

/-- Deleting `[0, ε)` costs at most `ε` in every fibre. -/
theorem intervalMass_le_inter_Ici_add (A : Set ℝ) {ε : ℝ} (hε : 0 ≤ ε) (d : ℝ) :
    intervalMass A d ≤ intervalMass (A ∩ Ici ε) d + ε := by
  unfold intervalMass
  have hsub : A ∩ Icc 0 d ⊆ (A ∩ Ici ε ∩ Icc 0 d) ∪ Ico 0 ε := by
    rintro t ⟨ht, h0, hd⟩
    by_cases h : ε ≤ t
    · exact Or.inl ⟨⟨ht, h⟩, h0, hd⟩
    · exact Or.inr ⟨h0, lt_of_not_ge h⟩
  have h1 : volume (A ∩ Icc 0 d) ≤ volume (A ∩ Ici ε ∩ Icc 0 d) + volume (Ico (0 : ℝ) ε) :=
    (measure_mono hsub).trans (measure_union_le _ _)
  have hfin1 : volume (A ∩ Ici ε ∩ Icc 0 d) ≠ ⊤ :=
    ne_top_of_le_ne_top (by simp [Real.volume_Icc]) (measure_mono inter_subset_right)
  have hfin2 : volume (Ico (0 : ℝ) ε) ≠ ⊤ := by simp [Real.volume_Ico]
  have h2 := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hfin1, hfin2⟩) h1
  rw [ENNReal.toReal_add hfin1 hfin2, Real.volume_Ico, sub_zero,
    ENNReal.toReal_ofReal hε] at h2
  exact h2

theorem prefixMass_le_trunc_add [Fintype Q] (Ω : Q → Set ℝ) {ε : ℝ} (hε : 0 ≤ ε) (d : ℝ) :
    prefixMass Ω d ≤ prefixMass (trunc ε Ω) d + ε := by
  have hc : (0 : ℝ) < Fintype.card Q := by
    have : Nonempty Q := ⟨0⟩
    exact_mod_cast Fintype.card_pos
  unfold prefixMass
  rw [div_add' _ _ _ hc.ne', div_le_div_iff_of_pos_right hc]
  calc
    ∑ g, intervalMass (Ω g) d ≤ ∑ g : Q, (intervalMass (trunc ε Ω g) d + ε) := by
      refine Finset.sum_le_sum fun g _ => ?_
      refine (intervalMass_le_inter_Ici_add (Ω g) hε d).trans ?_
      gcongr
      unfold intervalMass
      exact ENNReal.toReal_mono (by simp [ne_top_of_le_ne_top (b := volume (Icc (0 : ℝ) d))
        (by simp [Real.volume_Icc]) (measure_mono inter_subset_right)])
        (measure_mono (inter_subset_inter_left _ subset_union_left))
    _ = _ := by rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      mul_comm]

/-- To bound the ordinary supremum it suffices to bound families with time zero only at label `0`. -/
theorem ordinarySup_le_of_trivial_zero [Fintype Q] {ν : Q} {d B : ℝ} (hd : 0 ≤ d)
    (hB : 0 ≤ B)
    (h : ∀ Ω : Q → Set ℝ, TargetAdmissible Ω ν → (∀ x, (0 : ℝ) ∈ Ω x → x = 0) →
      prefixMass Ω d ≤ B) :
    ordinarySup ν d ≤ B := by
  refine csSup_le ⟨0, Or.inl rfl⟩ ?_
  rintro x (rfl | ⟨Ω, hΩ, rfl⟩)
  · exact hB
  · refine le_of_forall_pos_le_add fun ε hε => ?_
    have h1 := prefixMass_le_trunc_add Ω hε.le d
    have h2 := h _ (trunc_admissible hε.le hΩ) (trunc_zero hε Ω)
    linarith

end Trunc

end Shortcut.W8

#print axioms Shortcut.W8.ordinarySup_relabel_eq
#print axioms Shortcut.W8.ordinarySup_pullback
#print axioms Shortcut.W8.gradeLift_admissible
#print axioms Shortcut.W8.layerMass_le_gradeSup
#print axioms Shortcut.W8.ordinarySup_le_of_trivial_zero
