module
public import Shortcut.W8UP.SetU
public import CoreJiaR7Sparse
public import CoreJiaR7DenseRows
public import CoreJiaR7BridgeCyc
public import Leanify.Extension.SourceRows
public import Leanify.Extension.General_Mg0
public import Leanify.B5.Core
public import Leanify.ScalarR4.Reduction
public import Leanify.ScalarR4.A23
public import Leanify.ScalarR4.A59
public import Leanify.CoreJiaLiveBase_Mg4
public import Leanify.Cyclic3C.CyclicOrdinary
public import Shortcut.G44G45.GapMain
public import CoreJia.ScalarCandidates
public import W0Lean.Propagation

@[expose] public section


/-!
# W8UP: the two named inputs of `Shortcut.W8UP.Top`, discharged unconditionally

`Shortcut.W8UP.Paid.paid_of_upper` takes `UpperStab` and `ScalarRelM1S` as hypotheses because in
the live assembly they are discharged in `Leanify.CoreJiaLiveBase`, which sits *above*
`CoreJiaAssembly_Mg0` and `CoreJiaG1UpperLow`; those two still pay the upper window with
`CoreJiaFramework.g2_paid` / `CoreJiaCentralGeEleven.original`.

The dependency is a module-level artefact only: at constant level the proofs of the two inputs
need nothing from either assembly module.  This file re-establishes them from light modules, so
that `paid_of_upper'` is unconditional and can be used inside `CoreJiaAssembly_Mg0` and
`CoreJiaG1UpperLow` as well.

Copied verbatim (RULES: copy the lemma rather than import a module that drags an old assembly):

* `Leanify.Extension.value_le`, `prime_step`, `exists_kernel` (module `Leanify.Extension.General`),
* `Leanify.UpperTail.tail_le_ordinarySup` (module `Leanify.UpperTail.Reduction`),
* `Leanify.CyclicB5.M1SCyclicLow`, `CyclicB5Cap` (module `Leanify.CyclicB5.Main`),
* `Leanify.Extension.{ExtensionCyc, b5Cap_of_ext_cyc, extensionCyc_of_card, extensionCyc_of,
  relSup_le_B5_upper_cyc, cyclicB5Cap_two}` (module `Leanify.Extension.Cyclic`),
* `Leanify.Cyclic3C.m1sCyclicLow` (module `Leanify.CoreJiaLiveBase`).

Nothing else is copied: the three anchors, `Leanify.ScalarR4.scalarRelM1S` and
`Shortcut.G44G45.upperStab_short` are imported.
-/

set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section
open Erdos361.Final Erdos361.W0Contract MeasureTheory

namespace Shortcut.W8UP.Inputs
open CoreJiaR7Counted
open Leanify.Extension

/-! ## Copy from `Leanify.UpperTail.Reduction` -/

/-- The scalar lower bound on the tail: `d - 1/3 ≤ U_{G,β}(d)` for every finite group
and target (genuine closed scalar source, `Γ_1`). -/
theorem tail_le_ordinarySup {Q : Type*} [Fintype Q] [AddCommGroup Q] (β : Q) {d : ℝ}
    (h1 : 37 / 84 ≤ d) (h2 : d ≤ 1 / 2) : d - 1 / 3 ≤ ordinarySup β d := by
  have he := Erdos361.W0Propagation.lower_piece_43 d h1 h2
  have ho := CoreJia.Ordinary.envelope_le_ordinarySup β (d := d) (by linarith)
  linarith

/-! ## Copies from `Leanify.Extension.General`
(`Leanify.UpperTail.tail_le_ordinarySup` replaced by the copy above) -/

section PrimeStep
variable {G H : Type*} [AddCommGroup G] [Fintype G] [AddCommGroup H] [Fintype H]
variable {π : G →+ H} {M : G → Set ℝ} {η : G} {d : ℝ}

/-- One relative value along a prime kernel `p ≥ 5`. -/
theorem value_le (hπ : Function.Surjective π) (hM : CoreJiaR7.RelSource M)
    (hp : (Nat.card π.ker).Prime) (hp5 : 5 ≤ Nat.card π.ker) (B5c : B5Cap H)
    (hd3 : 1 / 3 ≤ d) (hd2 : d ≤ 1 / 2) (hj : 0 < prefixMass (CoreJiaR7.safe M η) d) :
    (prefixMass M d + prefixMass (CoreJiaR7.safe M η) d) / 2 ≤
      max (CoreJiaR7.relSup (π η) d) (CoreJiaR7.P5 d) := by
  have hd0 : 0 ≤ d := by linarith
  set Rc := CoreJiaR7.relSup (π η) d with hRc
  set Mx := max Rc (CoreJiaR7.P5 d) with hMx
  have hRM : Rc ≤ Mx := le_max_left _ _
  have hPM : CoreJiaR7.P5 d ≤ Mx := le_max_right _ _
  have hqt := qt (η := η) hπ hM hd0 (by linarith)
  by_cases hb : L π M d 0 ≤ 2 * Mx
  · have : max (2 * Rc) (L π M d 0) ≤ 2 * Mx := max_le (by linarith) hb
    linarith
  push Not at hb
  have hP5 : CoreJiaR7.P5 d = (2 * d - 1 / 4) / 5 := rfl
  have hL0 : 0 < L π M d 0 := by linarith
  obtain ⟨I, R, hI, _, L_zero, V_zero, hLI, hVR⟩ := top_indices hπ hM hL0 hj
  have hS := exact_S (η := η) (d := d) hπ hM
  have hpos : (0 : ℝ) < Nat.card π.ker := by exact_mod_cast hp.pos
  set p := Nat.card π.ker
  -- `S ≤ p T` gives `e + j ≤ T`
  have finish : ∀ T : ℝ, ∑ i ∈ Finset.range p, (L π M d i + V π M η d i) ≤ p * T →
      T ≤ 2 * Mx →
      (prefixMass M d + prefixMass (CoreJiaR7.safe M η) d) / 2 ≤ Mx := by
    intro T hST hTM
    rw [hS] at hST
    have := le_of_mul_le_mul_left hST hpos
    linarith
  by_cases hpiece : d ≤ 17 / 36
  · have rows : RowsA p d (L π M d) (V π M η d) I R :=
      extRows_actual hM hp B5c (lo := 1 / 3) (hi := 17 / 36) le_rfl (by norm_num) hd3 hpiece
        (by linarith) (by linarith) (Hgen_le_chord hd3 hd2) hI L_zero V_zero hLI hVR
    exact finish _ (extArithA_all p hp hp5 d _ _ I R rows) (by linarith)
  · push Not at hpiece
    have htail := tail_le_ordinarySup (π η) (d := d) (by linarith) hd2
    have hUR := CoreJiaR7.ordinarySup_le_relSup (π η) hd0
    have rows : RowsB p d (L π M d) (V π M η d) I R :=
      extRows_actual hM hp B5c (lo := 17 / 36) (hi := 1 / 2) (by norm_num) le_rfl hpiece.le hd2
        (by linarith) (by linarith) (Hgen_le_upper (by linarith)) hI L_zero V_zero hLI hVR
    exact finish _ (extArithB_all p hp hp5 d _ _ I R rows) (by linarith)

/-- **Prime step**: `R⁺_G(ν) ≤ max(R⁺_H(πν), P5)` on `[1/3, 1/2]`, kernel of prime order
`p ≥ 5`, relative to `B5Cap H` only. -/
theorem prime_step (hπ : Function.Surjective π) (hp : (Nat.card π.ker).Prime)
    (hp5 : 5 ≤ Nat.card π.ker) (B5c : B5Cap H) (ν : G) (hd3 : 1 / 3 ≤ d) (hd2 : d ≤ 1 / 2) :
    CoreJiaR7.relSup ν d ≤ max (CoreJiaR7.relSup (π ν) d) (CoreJiaR7.P5 d) := by
  have hd0 : 0 ≤ d := by linarith
  refine csSup_le ⟨0, Or.inl rfl⟩ ?_
  rintro x (rfl | ⟨M', hM', hj, rfl⟩)
  · exact le_max_of_le_left (le_csSup (CoreJiaR7.relValues_bdd _ hd0) (Or.inl rfl))
  · exact value_le hπ hM' hp hp5 B5c hd3 hd2 hj

end PrimeStep

/-- A kernel of prime order `p ∣ |G|` (copy of the private `CoreJiaR7.exists_kernel`). -/
theorem exists_kernel {G : Type} [AddCommGroup G] [Fintype G] {p : ℕ} (hp : p.Prime)
    (hd : p ∣ Fintype.card G) :
    ∃ (H : Type) (_ : AddCommGroup H) (_ : Fintype H) (π : G →+ H),
      Function.Surjective π ∧ Nat.card π.ker = p ∧ Fintype.card G = p * Fintype.card H := by
  classical
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨x, hx⟩ := exists_prime_addOrderOf_dvd_card p hd
  let K := AddSubgroup.zmultiples x
  let _ : Fintype (G ⧸ K) := Fintype.ofFinite _
  refine ⟨G ⧸ K, inferInstance, inferInstance, QuotientAddGroup.mk' K,
    QuotientAddGroup.mk'_surjective K, ?_, ?_⟩
  · rw [QuotientAddGroup.ker_mk']
    rw [Nat.card_zmultiples, hx]
  · have h := K.card_eq_card_quotient_mul_card_addSubgroup
    rw [Nat.card_zmultiples, hx] at h
    simpa [Nat.card_eq_fintype_card, mul_comm] using h

/-! ## Copies from `Leanify.CyclicB5.Main` (the two `Prop`s) -/

/-- Copy of `Leanify.CyclicB5.M1SCyclicLow`. -/
def M1SCyclicLow : Prop :=
  ∀ (G : Type) [AddCommGroup G] [Fintype G], IsAddCyclic G → Nat.Coprime (Fintype.card G) 6 →
    ∀ (ν : G) (d : ℝ), 0 < d → d ≤ 1 / 3 →
      ordinarySup ν d ≤ max (Leanify.B5.hM1S d) (Leanify.B5.avoidDensity ν * d)

/-- Copy of `Leanify.CyclicB5.CyclicB5Cap`. -/
def CyclicB5Cap : Prop :=
  ∀ (H : Type) [AddCommGroup H] [Fintype H], IsAddCyclic H → Nat.Coprime (Fintype.card H) 6 →
    B5Cap H

/-! ## Copies from `Leanify.Extension.Cyclic` -/

/-- Copy of `Leanify.Extension.ExtensionCyc`. -/
def ExtensionCyc : Prop :=
  ∀ (G : Type) [AddCommGroup G] [Fintype G], IsAddCyclic G → Nat.Coprime (Fintype.card G) 6 →
    ∀ (ν : G) (d : ℝ), 1 / 3 ≤ d → d ≤ 1 / 2 →
      CoreJiaR7.relSup ν d ≤ max (CoreJiaR7.relSup (0 : Unit) d) (CoreJiaR7.P5 d)


/-- `B5Cap H` for a cyclic `H` from `M1SCyclicLow` (low window, any target), the extension
bound on `H` and `ScalarRelM1S` (upper window). -/
theorem b5Cap_of_ext_cyc (hC : M1SCyclicLow) (hS : Leanify.B5.ScalarRelM1S)
    {H : Type} [AddCommGroup H] [Fintype H] (hc : IsAddCyclic H)
    (h6 : Nat.Coprime (Fintype.card H) 6)
    (hE : ∀ (β : H) (v : ℝ), 1 / 3 ≤ v → v ≤ 1 / 2 →
      CoreJiaR7.relSup β v ≤ max (CoreJiaR7.relSup (0 : Unit) v) (CoreJiaR7.P5 v)) :
    B5Cap H := by
  intro β v hv0 hv
  by_cases h3 : v ≤ 1 / 3
  · refine (hC H hc h6 β v hv0 h3).trans (max_le (Leanify.B5.hM1S_le_B5 hv0 h3) ?_)
    have h1 : Leanify.B5.avoidDensity β * v ≤ 1 / 5 * v :=
      mul_le_mul_of_nonneg_right (Leanify.B5.avoidDensity_le_fifth h6 β) hv0.le
    unfold B5
    exact le_max_of_le_left (by linarith)
  · push Not at h3
    exact (CoreJiaR7.ordinarySup_le_relSup β hv0.le).trans ((hE β v h3.le hv).trans
      (max_le ((hS v h3.le hv).trans (Leanify.B5.envelope_le_B5 hv0.le hv))
        (Leanify.B5.P5_le_B5 v)))

/-- **Induction on `|G|`, cyclic groups.** -/
theorem extensionCyc_of_card (hC : M1SCyclicLow)
    (hS : Leanify.B5.ScalarRelM1S) :
    ∀ (N : ℕ) (G : Type) [AddCommGroup G] [Fintype G], IsAddCyclic G → Fintype.card G = N →
      Nat.Coprime N 6 → ∀ (ν : G) (d : ℝ), 1 / 3 ≤ d → d ≤ 1 / 2 →
        CoreJiaR7.relSup ν d ≤ max (CoreJiaR7.relSup (0 : Unit) d) (CoreJiaR7.P5 d) := by
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
    intro G _ _ hc hN h6 ν d hd3 hd2
    have hd0 : 0 ≤ d := by linarith
    by_cases hN1 : N = 1
    · exact le_max_of_le_left (Leanify.B5.relSup_le_unit (hN.trans hN1) ν hd0)
    obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd hN1
    have hp5 : 5 ≤ p := by
      have h2 : p ≠ 2 := fun h => by
        subst h
        have : 2 ∣ Nat.gcd N 6 := Nat.dvd_gcd hpd (by norm_num)
        rw [h6] at this
        omega
      have h3 : p ≠ 3 := fun h => by
        subst h
        have : 3 ∣ Nat.gcd N 6 := Nat.dvd_gcd hpd (by norm_num)
        rw [h6] at this
        omega
      have h4 : p ≠ 4 := fun h => by subst h; norm_num at hp
      have := hp.two_le
      omega
    obtain ⟨H, _, _, π, hπ, hk, he⟩ := exists_kernel hp (hN ▸ hpd)
    have hcH : IsAddCyclic H := by
      have := hc
      exact CoreJiaR7.isAddCyclic_of_surj π hπ
    have hHpos : 0 < Fintype.card H := Fintype.card_pos
    have hlt : Fintype.card H < N := by
      rw [← hN, he]
      have := hp.two_le
      nlinarith
    have hH6 : Nat.Coprime (Fintype.card H) 6 :=
      Nat.Coprime.coprime_dvd_left ⟨p, by rw [← hN, he, mul_comm]⟩ h6
    have ihH := ih _ hlt H hcH rfl hH6
    have B5c : B5Cap H := b5Cap_of_ext_cyc hC hS hcH hH6 (fun β v h3 h2 => ihH β v h3 h2)
    have step := prime_step hπ (hk ▸ hp) (hk ▸ hp5) B5c ν hd3 hd2
    have hq := ihH (π ν) d hd3 hd2
    exact step.trans (max_le hq (le_max_right _ _))

/-- **Deliverable 2.** The extension bound on cyclic groups from `M1SCyclicLow` and
`ScalarRelM1S`. -/
theorem extensionCyc_of (hC : M1SCyclicLow) (hS : Leanify.B5.ScalarRelM1S) :
    ExtensionCyc :=
  fun G _ _ hc h6 ν d h3 h2 => extensionCyc_of_card hC hS _ G hc rfl h6 ν d h3 h2

/-- Cyclic form of `Leanify.B5.relSup_le_B5_upper`. -/
theorem relSup_le_B5_upper_cyc (hE : ExtensionCyc) (hS : Leanify.B5.ScalarRelM1S)
    {G : Type} [AddCommGroup G] [Fintype G] (hc : IsAddCyclic G)
    (h6 : Nat.Coprime (Fintype.card G) 6) (ν : G)
    {d : ℝ} (h3 : 1 / 3 ≤ d) (h2 : d ≤ 1 / 2) : CoreJiaR7.relSup ν d ≤ B5 d :=
  (hE G hc h6 ν d h3 h2).trans
    (max_le ((hS d h3 h2).trans (Leanify.B5.envelope_le_B5 (by linarith) h2))
      (Leanify.B5.P5_le_B5 d))

/-- **Deliverable 3.** Cyclic B5 from `M1SCyclicLow` and `ScalarRelM1S` alone
(`Leanify.CyclicB5.cyclicB5Cap_of` with `ExtensionCyc` in place of `ExtensionToTrivial`). -/
theorem cyclicB5Cap_two (hC : M1SCyclicLow) (hS : Leanify.B5.ScalarRelM1S) :
    CyclicB5Cap := by
  intro H _ _ hc h6 ν d hd0 hd2
  by_cases hd3 : d ≤ 1 / 3
  · refine (hC H hc h6 ν d hd0 hd3).trans (max_le (Leanify.B5.hM1S_le_B5 hd0 hd3) ?_)
    have h1 : Leanify.B5.avoidDensity ν * d ≤ 1 / 5 * d :=
      mul_le_mul_of_nonneg_right (Leanify.B5.avoidDensity_le_fifth h6 ν) hd0.le
    unfold B5
    exact le_max_of_le_left (by linarith)
  · exact (CoreJiaR7.ordinarySup_le_relSup ν hd0.le).trans
      (relSup_le_B5_upper_cyc (extensionCyc_of hC hS) hS hc h6 ν (by linarith) hd2)


/-! ## Copy from `Leanify.CoreJiaLiveBase` (`Leanify.Cyclic3C.m1sCyclicLow`) -/

open Leanify.Cyclic3C in
/-- Copy of `Leanify.Cyclic3C.m1sCyclicLow` (paper leaf 3(c), cyclic, low window). -/
theorem m1sCyclicLow : M1SCyclicLow := by
  intro G _ _ hG _ ν d hd _
  unfold ordinarySup
  refine csSup_le ⟨0, Or.inl rfl⟩ ?_
  rintro x (rfl | ⟨Ω, hΩ, rfl⟩)
  · apply le_max_of_le_right
    exact mul_nonneg (avoiding_density_nonneg ν) hd.le
  · change (∑ g, volume.real (Ω g ∩ Set.Icc 0 d)) / (Fintype.card G : ℝ) ≤ _
    exact cyclic_ordinary_upper hG Ω ν hΩ.origin hΩ.additive
      (hΩ.closed ν) hΩ.avoids d hd

/-! ## The two inputs, unconditionally -/

/-- Scalar M1-S, from the three anchors (all theorems). -/
theorem scalarRelM1S : Shortcut.W8UP.ScalarRelM1S :=
  Leanify.ScalarR4.scalarRelM1S
    ⟨Leanify.ScalarR4.anchor23_60_final, Leanify.ScalarR4.anchor59_140_final,
      Leanify.ScalarR4.anchor37_84_final⟩

/-- Cyclic B5, from `m1sCyclicLow` and `scalarRelM1S`. -/
theorem cyclicB5 : CyclicB5Cap := cyclicB5Cap_two m1sCyclicLow scalarRelM1S

/-- The cyclic extension bound. -/
theorem extensionCyc' : ExtensionCyc := extensionCyc_of m1sCyclicLow scalarRelM1S

/-- `UpperStab` (Theorem 8.53), from cyclic B5, the extension bound and scalar M1-S. -/
theorem upperStab : Shortcut.W8UP.UpperStab :=
  Shortcut.G44G45.upperStab_short cyclicB5 extensionCyc' scalarRelM1S

end Shortcut.W8UP.Inputs
end

#print axioms Shortcut.W8UP.Inputs.upperStab
#print axioms Shortcut.W8UP.Inputs.scalarRelM1S
