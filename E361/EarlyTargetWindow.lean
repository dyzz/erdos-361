module
public import PrefixGeometry
public import CheckAxioms
public import CoreJia.HalfRescale
public import CoreJia.HalfStabilizerQuotient

@[expose] public section


set_option autoImplicit false

noncomputable section
open MeasureTheory Set
open scoped Pointwise

namespace Erdos361.Final.EarlyTargetWindow
open Erdos361.W0Contract Erdos361.W0Foundations
open ReturnCarrier ReturnCompletion ReturnOrbit ReturnProjection

variable {Q : Type*} [Fintype Q] [AddCommGroup Q] {Ω : Q → Set ℝ} {ν : Q}

/-- A missing point stays missing in the projected prefix as long as its
first backwards translate cannot be needed to represent the point. -/
theorem missing_in_window (hΩ : ZeroFibre.TargetAdmissible Ω ν)
    {a L w : ℝ} {z g : Q} (ha : 0 < a) (hz : a ∈ Ω z)
    (hL : L ∉ completed Ω ν g) (hw : w < L + a) :
    project a z (L, g) ∉ projectedWindow Ω ν a z w := by
  rw [window_eq_prefix hΩ ha hz]
  rintro ⟨t, q, ht, htw, heq⟩
  obtain ⟨v, hv, hvsum⟩ := (QuotientAddGroup.mk'_eq_mk'
    (AddSubgroup.zmultiples (a, z))).mp heq
  obtain ⟨j, rfl⟩ := AddSubgroup.mem_zmultiples_iff.mp hv
  have htime : t + (j : ℝ) * a = L := by
    simpa [Prod.smul_mk, zsmul_eq_mul] using congrArg Prod.fst hvsum
  have hlabel : q + j • z = g := congrArg Prod.snd hvsum
  have hj : 0 ≤ j := by
    by_contra! h
    have hj' : (j : ℝ) ≤ -1 := by exact_mod_cast (show j ≤ -1 by omega)
    have hm := mul_le_mul_of_nonneg_right hj' ha.le
    linarith only [hm, htime, htw, hw]
  have hjint : (j.toNat : ℤ) = j := Int.toNat_of_nonneg hj
  have hjreal : (j.toNat : ℝ) = (j : ℝ) := by exact_mod_cast hjint
  have hjlabel : j.toNat • z = j • z := by rw [← natCast_zsmul z, hjint]
  have hp := completed_additive hΩ ht
    (completed_contains hΩ _ (ReturnWindows.multiple_mem hΩ hz j.toNat))
  rw [hjreal, hjlabel, htime, hlabel] at hp
  exact hL hp

open Erdos361.W0CompactKneser CoreJia.HalfPeriod CoreJia.HalfStabilizerQuotient in
private theorem circle_sum_with_index_loss [DecidableEq Q]
    (C D Y : Q → Set UnitAddCircle) (hC : ∀ q, MeasurableSet (C q))
    (hD : ∀ q, MeasurableSet (D q)) (hC₀ : 0 ∈ C 0) (hD₀ : 0 ∈ D 0)
    (hadd : ∀ g q u v, u ∈ C g → v ∈ D q → u + v ∈ Y (g + q))
    {ξ : UnitAddCircle} (hmiss : ξ ∉ Y ν) {m : ℕ} (hm : 0 < m)
    (hindex : ∀ H : AddSubgroup Q, (∀ g ∈ support C + support D, ν-g ∉ H) →
      m ≤ H.index) :
    mass C + mass D ≤ mass Y + (Fintype.card Q : ℝ) / m := by
  have hsub (q : Q) : sumset C D q ⊆ Y q := by
    intro t ht
    obtain ⟨g, hg⟩ := Set.mem_iUnion.mp ht
    obtain ⟨u, hu, v, hv, rfl⟩ := hg
    have heq : g + (q - g) = q := by abel
    simpa only [heq] using hadd g (q - g) u v hu hv
  have hmass := mass_mono hsub
  by_cases hle : mass C + mass D ≤ mass (sumset C D)
  · exact (hle.trans hmass).trans (le_add_of_nonneg_right (by positivity))
  have hdef := lt_of_not_ge hle
  let S := support C + support D
  have h₀ : 0 ∈ S := by
    simpa only [add_zero] using Finset.add_mem_add
      ((mem_support C 0).mpr ⟨0, hC₀⟩) ((mem_support D 0).mpr ⟨0, hD₀⟩)
  have hne : S.Nonempty := ⟨0, h₀⟩
  have hν : ν ∉ S := by
    intro hν
    apply hmiss
    apply hsub ν
    rw [sumset_eq_of_deficit C D hC hD hdef, if_pos hν]
    exact Set.mem_univ _
  have hperiod (g : Q) (hg : g ∈ S) : ν-g ∉ periodSubgroup S := by
    intro h
    have hh := (mem_periodSubgroup_iff S hne (ν-g)).mp h
    exact hν (by simpa only [add_sub_cancel,Finset.add_addStab] using Finset.add_mem_add hg hh)
  have hmH := hindex (periodSubgroup S) hperiod
  rw [AddSubgroup.index_eq_card, Nat.card_eq_fintype_card] at hmH
  have hcard := quotient_card_mul_period_card S hne
  have hbound : m * S.addStab.card ≤ Fintype.card Q :=
    hcard ▸ Nat.mul_le_mul_right S.addStab.card hmH
  have hbound' : (S.addStab.card : ℝ) ≤ (Fintype.card Q : ℝ) / m := by
    apply (le_div_iff₀ (by exact_mod_cast hm)).mpr
    rw [mul_comm]
    exact_mod_cast hbound
  have hk : (support C).card + (support D).card ≤ S.card + S.addStab.card :=
    (add_le_add (Finset.card_le_card_add_right (s := support C) hne.addStab)
      (Finset.card_le_card_add_right (s := support D) hne.addStab)).trans
      (Finset.add_kneser (support C) (support D))
  have hk' : ((support C).card : ℝ) + (support D).card ≤ (S.card : ℝ) + S.addStab.card := by
    exact_mod_cast hk
  have hs : mass (sumset C D) = (S.card : ℝ) := mass_sumset_of_deficit C D hC hD hdef
  linarith only [mass_le_support C, mass_le_support D, hmass, hk', hs, hbound']

/-- A lawful root-window row loses at most one period's mass. The occupied
cosets from actual source sums must also omit the target. -/
theorem window_sum_with_index_loss_of_sources (hΩ : ZeroFibre.TargetAdmissible Ω ν)
    {a x y : ℝ} {z : Q} {m : ℕ} (hm : 0 < m)
    (hindex : ∀ H : AddSubgroup Q,
      (∀ (g j : Q) (t u : ℝ), t ∈ Ω g → t ≤ x → u ∈ Ω j → u ≤ y →
        ν-(g+j) ∉ H) → m ≤ H.index)
    (ha : 0 < a) (hz : a ∈ Ω z) (hx : 0 ≤ x) (hy : 0 ≤ y) (hxy : x + y ≤ 1) :
    (prefixMass (completed Ω ν) x - prefixMass (completed Ω ν) (x-a)) +
      (prefixMass (completed Ω ν) y - prefixMass (completed Ω ν) (y-a)) ≤
      prefixMass (completed Ω ν) (x+y) - prefixMass (completed Ω ν) (x+y-a) + a/m := by
  classical
  let n := Fintype.card Q
  have hn : 0 < n := Fintype.card_pos
  have hnr : (0 : ℝ) < n := by exact_mod_cast hn
  have hnz : n • z = 0 := card_nsmul_eq_zero
  let T : ℝ := n*a
  let : Fact (0 < T) := ⟨mul_pos hnr ha⟩
  let C := windowCarrier T Ω ν a z n x
  let D := windowCarrier T Ω ν a z n y
  let Y := windowCarrier T Ω ν a z n (x+y)
  have hmeas (t : ℝ) (q : Q) : MeasurableSet (windowCarrier T Ω ν a z n t q) :=
    windowCarrier_measurable hΩ ha z n rfl t q
  have hC : (0 : AddCircle T) ∈ C 0 := carrier_zero hn rfl hnz hΩ ha hz hx
  have hD : (0 : AddCircle T) ∈ D 0 := carrier_zero hn rfl hnz hΩ ha hz hy
  have hmiss : ((1 : ℝ) : AddCircle T) ∉ Y ν := by
    change _ ∉ windowCarrier T Ω ν a z n (x+y) ν
    rw [carrier_iff z hn rfl hnz, carrierMap_coe]
    exact missing_in_window hΩ ha hz (completed_avoids hΩ) (by linarith only [ha, hxy])
  open CoreJia.HalfRescale in
  have hsum (g q : Q) (u v : UnitAddCircle)
      (hu : u ∈ toUnit C g) (hv : v ∈ toUnit D q) : u + v ∈ toUnit Y (g+q) := by
    obtain ⟨u', hu', rfl⟩ := hu
    obtain ⟨v', hv', rfl⟩ := hv
    exact ⟨u'+v', carrier_add hn rfl hnz hΩ ha hz hu' hv', map_add scaleEquiv _ _⟩
  have hsource (v t : ℝ) (g : Q) (ht : t ∈ Ω g) (htv : t ≤ v) :
      (t : AddCircle T) ∈ windowCarrier T Ω ν a z n v g := by
    rw [carrier_iff z hn rfl hnz, carrierMap_coe, window_eq_prefix hΩ ha hz]
    exact ⟨t,g,completed_contains hΩ g ht,htv,rfl⟩
  open CoreJia.HalfRescale Erdos361.W0CompactKneser CoreJia.HalfPeriod CoreJia.HalfStabilizerQuotient in
  have hk := circle_sum_with_index_loss (toUnit C) (toUnit D) (toUnit Y)
    (toUnit_measurable C (hmeas x)) (toUnit_measurable D (hmeas y))
    (by simpa only [map_zero] using (mem_toUnit_iff C 0 0).mpr hC)
    (by simpa only [map_zero] using (mem_toUnit_iff D 0 0).mpr hD) hsum
    (fun H => hmiss ((mem_toUnit_iff Y ν _).mp H)) hm (fun H hmissCoset => by
      apply hindex H
      intro g j t u ht htx hu huy
      exact hmissCoset (g+j) (Finset.add_mem_add
        ((mem_support _ _).mpr
          ⟨_,(mem_toUnit_iff C g _).mpr (hsource x t g ht htx)⟩)
        ((mem_support _ _).mpr
          ⟨_,(mem_toUnit_iff D j _).mpr (hsource y u j hu huy)⟩)))
  have hscaled := mul_le_mul_of_nonneg_left hk (Fact.out : 0 < T).le
  rw [mul_add, mul_add, ← CoreJia.HalfRescale.family_mass_rescale,
    ← CoreJia.HalfRescale.family_mass_rescale, ← CoreJia.HalfRescale.family_mass_rescale] at hscaled
  dsimp only [C, D, Y] at hscaled
  rw [windowCarrier_mass hΩ ha z n rfl x, windowCarrier_mass hΩ ha z n rfl y,
    windowCarrier_mass hΩ ha z n rfl (x+y), ← mul_add] at hscaled
  have hfee : T * ((Fintype.card Q : ℝ) / m) = (n * (Fintype.card Q : ℝ)) * (a/m) := by
    dsimp only [T]
    ring
  rw [hfee, ← mul_add] at hscaled
  exact (mul_le_mul_iff_right₀ (mul_pos hnr (card_pos' (Q := Q)))).mp hscaled

/-- The least index of any subgroup omitting the target gives the usual
window price when no additional actual sources are used. -/
theorem window_sum_with_index_loss (hΩ : ZeroFibre.TargetAdmissible Ω ν)
    {a x y : ℝ} {z : Q} {m : ℕ} (hm : 0 < m)
    (hindex : ∀ H : AddSubgroup Q, ν ∉ H → m ≤ H.index)
    (ha : 0 < a) (hz : a ∈ Ω z) (hx : 0 ≤ x) (hy : 0 ≤ y) (hxy : x + y ≤ 1) :
    (prefixMass (completed Ω ν) x - prefixMass (completed Ω ν) (x-a)) +
      (prefixMass (completed Ω ν) y - prefixMass (completed Ω ν) (y-a)) ≤
      prefixMass (completed Ω ν) (x+y) - prefixMass (completed Ω ν) (x+y-a) + a/m :=
  window_sum_with_index_loss_of_sources hΩ hm (fun H h =>
    hindex H (by simpa using h 0 0 0 0 hΩ.origin hx hΩ.origin hy)) ha hz hx hy hxy

/-- Translate one summand and the receiver by the same actual witness,
leaving their circle measures unchanged. -/
private theorem borel_missing_at_witness {T : ℝ} [Fact (0 < T)]
    (C D Y : Q → Set (AddCircle T))
    (hCm : ∀ g, MeasurableSet (C g)) (hDm : ∀ g, MeasurableSet (D g))
    (hD : 0 ∈ D 0)
    (hsum : ∀ g h u v, u ∈ C g → v ∈ D h → u + v ∈ Y (g + h))
    {u ξ : AddCircle T} {g : Q} (hu : u ∈ C g) (hmiss : ξ ∉ Y g) :
    (∑ q, (volume (C q)).toReal) + (∑ q, (volume (D q)).toReal) ≤
      ∑ q, (volume (Y q)).toReal := by
  let shifted (A : Q → Set (AddCircle T)) (q : Q) := (fun v => v + u) ⁻¹' A (q + g)
  have hshift (A : Q → Set (AddCircle T)) :
        (∑ q, (volume (shifted A q)).toReal) = ∑ q, (volume (A q)).toReal := by
    have hv (q : Q) : volume (shifted A q) = volume (A (q + g)) := by
      exact measure_preimage_add_right volume u (A (q + g))
    simp only [hv]
    exact Equiv.sum_comp (Equiv.addRight g) (fun q => (volume (A q)).toReal)
  have hsum' (q h : Q) (a b : AddCircle T) (ha : a ∈ shifted C q) (hb : b ∈ D h) :
      a + b ∈ shifted Y (q + h) := by
    change (a + b) + u ∈ Y ((q + h) + g)
    have hm := hsum (q + g) h (a + u) b ha hb
    simpa only [add_right_comm a u b, add_right_comm q g h] using hm
  have hξ : ξ - u ∉ shifted Y 0 := by
    change ¬(ξ - u + u ∈ Y (0 + g))
    simpa only [sub_add_cancel, zero_add] using hmiss
  have hk := Erdos361.W0PeriodKneser.borel_missing_axis (shifted C) D (shifted Y)
    (fun q => (hCm _).preimage (measurable_add_const u)) hDm
    (show 0 ∈ shifted C 0 by simpa [shifted] using hu) hD hsum' (ξ - u) hξ
  rwa [hshift C, hshift Y] at hk

/-- An actual early target in the first input lets a real root use the
entire strictly lawful horizon, without a generator condition. -/
theorem window_sum_with_target_input (hΩ : ZeroFibre.TargetAdmissible Ω ν)
    {a b x y : ℝ} {z : Q} (ha : 0 < a) (hz : a ∈ Ω z)
    (hb : b ∈ Ω ν) (hbx : b ≤ x) (hy : 0 ≤ y)
    (hxy : x + y < 1 + a) :
    (prefixMass (completed Ω ν) x - prefixMass (completed Ω ν) (x-a)) +
      (prefixMass (completed Ω ν) y - prefixMass (completed Ω ν) (y-a)) ≤
      prefixMass (completed Ω ν) (x+y) - prefixMass (completed Ω ν) (x+y-a) := by
  let n := Fintype.card Q
  have hn : 0 < n := Fintype.card_pos
  have hnr : (0 : ℝ) < n := by exact_mod_cast hn
  have hnz : n • z = 0 := card_nsmul_eq_zero
  let T : ℝ := n*a
  let : Fact (0 < T) := ⟨mul_pos hnr ha⟩
  let C := windowCarrier T Ω ν a z n x
  let D := windowCarrier T Ω ν a z n y
  let Y := windowCarrier T Ω ν a z n (x+y)
  have hm (t : ℝ) (q : Q) : MeasurableSet (windowCarrier T Ω ν a z n t q) :=
    windowCarrier_measurable hΩ ha z n rfl t q
  have hD : (0 : AddCircle T) ∈ D 0 := carrier_zero hn rfl hnz hΩ ha hz hy
  have hadd (g q : Q) (u v : AddCircle T) (hu : u ∈ C g) (hv : v ∈ D q) :
      u+v ∈ Y (g+q) := carrier_add hn rfl hnz hΩ ha hz hu hv
  have hC : (b : AddCircle T) ∈ C ν := by
    change _ ∈ windowCarrier T Ω ν a z n x ν
    rw [carrier_iff z hn rfl hnz, carrierMap_coe, window_eq_prefix hΩ ha hz]
    exact ⟨b, ν, completed_contains hΩ _ hb, hbx, rfl⟩
  have hmiss : ((1 : ℝ) : AddCircle T) ∉ Y ν := by
    change _ ∉ windowCarrier T Ω ν a z n (x+y) ν
    rw [carrier_iff z hn rfl hnz, carrierMap_coe]
    exact missing_in_window hΩ ha hz (completed_avoids hΩ) hxy
  have hk := borel_missing_at_witness C D Y (hm x) (hm y) hD hadd hC hmiss
  dsimp only [C, D, Y] at hk
  rw [windowCarrier_mass hΩ ha z n rfl x, windowCarrier_mass hΩ ha z n rfl y,
    windowCarrier_mass hΩ ha z n rfl (x+y), ← mul_add] at hk
  exact (mul_le_mul_iff_right₀ (mul_pos hnr (card_pos' (Q := Q)))).mp hk

/-- At a closed budget, shorten the other input, so the actual target
witness remains in the first input throughout the limit. -/
theorem window_sum_with_target_input_closed (hΩ : ZeroFibre.TargetAdmissible Ω ν)
    {a b x y : ℝ} {z : Q} (ha : 0 < a) (hz : a ∈ Ω z)
    (hb : b ∈ Ω ν) (hbx : b ≤ x) (hy : 0 ≤ y) (hxy : x + y ≤ 1 + a) :
    (prefixMass (completed Ω ν) x - prefixMass (completed Ω ν) (x-a)) +
      (prefixMass (completed Ω ν) y - prefixMass (completed Ω ν) (y-a)) ≤
      prefixMass (completed Ω ν) (x+y) - prefixMass (completed Ω ν) (x+y-a) := by
  rcases hy.eq_or_lt with hy | hy
  · have hz₁ := ReturnWindows.mass_nonpos (Ω := Ω) (nu := ν) (t := y) hy.ge
    have hz₂ := ReturnWindows.mass_nonpos (Ω := Ω) (nu := ν) (t := y-a) (by linarith)
    rw [hz₁, hz₂, ← hy, add_zero, sub_self, add_zero]
  apply le_of_forall_pos_le_add
  intro ε hε
  let u := max 0 (y-ε)
  have hu₀ : 0 ≤ u := le_max_left _ _
  have huy : u < y := max_lt hy (by linarith only [hε])
  have hεu : y - ε ≤ u := le_max_right _ _
  have hk := window_sum_with_target_input hΩ ha hz hb hbx hu₀ (by linarith only [hxy, huy])
  have hm := ReturnWindows.window_monotone hΩ hz
    (show x+u ≤ x+y by linarith only [huy])
  have hp := prefixMass_lipschitz (completed Ω ν) huy.le
  have hq := prefixMass_mono (completed Ω ν) (show u-a ≤ y-a by linarith only [huy])
  linarith only [hk, hm, hp, hq, hεu]

private theorem window_sum_with_target_complement (hΩ : ZeroFibre.TargetAdmissible Ω ν)
    {a b x y : ℝ} {z : Q} (ha : 0 < a) (hz : a ∈ Ω z)
    (hb : b ∈ Ω ν) (hx : 0 ≤ x) (hy : 0 ≤ y) (hfit : x+y < 1-b+a) :
    (prefixMass (completed Ω ν) x-prefixMass (completed Ω ν) (x-a)) +
      (prefixMass (completed Ω ν) y-prefixMass (completed Ω ν) (y-a)) ≤
      prefixMass (completed Ω ν) (x+y)-prefixMass (completed Ω ν) (x+y-a) := by
  let n := Fintype.card Q
  have hn : 0 < n := Fintype.card_pos
  have hnr : (0 : ℝ) < n := by exact_mod_cast hn
  have hnz : n • z = 0 := card_nsmul_eq_zero
  let T : ℝ := n*a
  let : Fact (0 < T) := ⟨mul_pos hnr ha⟩
  let C := windowCarrier T Ω ν a z n x
  let D := windowCarrier T Ω ν a z n y
  let Y := windowCarrier T Ω ν a z n (x+y)
  have hm (t : ℝ) (q : Q) : MeasurableSet (windowCarrier T Ω ν a z n t q) :=
    windowCarrier_measurable hΩ ha z n rfl t q
  have hC : (0 : AddCircle T) ∈ C 0 := carrier_zero hn rfl hnz hΩ ha hz hx
  have hD : (0 : AddCircle T) ∈ D 0 := carrier_zero hn rfl hnz hΩ ha hz hy
  have hadd (g q : Q) (u v : AddCircle T) (hu : u ∈ C g) (hv : v ∈ D q) :
      u+v ∈ Y (g+q) := carrier_add hn rfl hnz hΩ ha hz hu hv
  have hmissing : 1-b ∉ completed Ω ν 0 := by
    intro hL
    have h := completed_additive hΩ hL (completed_contains hΩ _ hb)
    rw [zero_add, sub_add_cancel] at h
    exact completed_avoids hΩ h
  have hmiss : ((1-b : ℝ) : AddCircle T) ∉ Y 0 := by
    change _ ∉ windowCarrier T Ω ν a z n (x+y) 0
    rw [carrier_iff z hn rfl hnz, carrierMap_coe]
    exact missing_in_window hΩ ha hz hmissing
      hfit
  have hk := Erdos361.W0PeriodKneser.borel_missing_axis C D Y (hm x) (hm y) hC hD hadd _ hmiss
  dsimp only [C, D, Y] at hk
  rw [windowCarrier_mass hΩ ha z n rfl x, windowCarrier_mass hΩ ha z n rfl y,
    windowCarrier_mass hΩ ha z n rfl (x+y), ← mul_add] at hk
  exact (mul_le_mul_iff_right₀ (mul_pos hnr (card_pos' (Q := Q)))).mp hk


/-- An actual target licenses this one row by belonging to either input,
or by leaving its reflected point beyond the summed cutoff. -/
theorem window_sum_of_target_license (hΩ : ZeroFibre.TargetAdmissible Ω ν)
    {a b x y : ℝ} {z : Q} (ha : 0 < a) (hz : a ∈ Ω z)
    (hb : b ∈ Ω ν) (hx : 0 ≤ x) (hy : 0 ≤ y) (hxy : x+y ≤ 1)
    (hlicense : b ≤ x ∨ b ≤ y ∨ b+x+y ≤ 1+a) :
    (prefixMass (completed Ω ν) x-prefixMass (completed Ω ν) (x-a)) +
      (prefixMass (completed Ω ν) y-prefixMass (completed Ω ν) (y-a)) ≤
      prefixMass (completed Ω ν) (x+y)-prefixMass (completed Ω ν) (x+y-a) := by
  rcases hlicense with hbx | hby | hsum
  · exact window_sum_with_target_input hΩ ha hz hb hbx hy (by linarith only [ha,hxy])
  · simpa only [add_comm x y,add_comm (prefixMass (completed Ω ν) y -
      prefixMass (completed Ω ν) (y-a))] using
        window_sum_with_target_input hΩ ha hz hb hby hx (by linarith only [ha,hxy])
  rcases eq_or_lt_of_le hy with hzero | hy'
  · have h₁ := ReturnWindows.mass_nonpos (Ω := Ω) (nu := ν) (t := y) hzero.ge
    have h₂ := ReturnWindows.mass_nonpos (Ω := Ω) (nu := ν) (t := y-a) (by linarith only [hzero,ha])
    rw [h₁,h₂,← hzero,add_zero,sub_self,add_zero]
  apply le_of_forall_pos_le_add
  intro ε hε
  let u := max 0 (y-ε)
  have hu₀ : 0 ≤ u := le_max_left _ _
  have huy : u < y := max_lt hy' (by linarith only [hε])
  have hεu : y-ε ≤ u := le_max_right _ _
  have hk := window_sum_with_target_complement hΩ ha hz hb hx hu₀ (by linarith only [hsum,huy])
  have hm := ReturnWindows.window_monotone hΩ hz (show x+u ≤ x+y by linarith only [huy])
  have hp := prefixMass_lipschitz (completed Ω ν) huy.le
  have hq := prefixMass_mono (completed Ω ν) (show u-a ≤ y-a by linarith only [huy])
  linarith only [hk,hm,hp,hq,hεu]

/-- Pay the exact cost of shortening one input to fit the reflection
license of the same actual target. The receiver stays on the same CDF. -/
theorem window_sum_with_source_shortening (hΩ : ZeroFibre.TargetAdmissible Ω ν)
    {a b x y δ : ℝ} {z : Q} (ha : 0 < a) (hz : a ∈ Ω z)
    (hb : b ∈ Ω ν) (hδ : 0 ≤ δ) (hδx : δ ≤ x) (hy : 0 ≤ y) (hxy : x+y ≤ 1)
    (hlicense : b+x+y ≤ 1+a+δ) :
    let G := prefixMass (completed Ω ν)
    (G x-G (x-a))+(G y-G (y-a)) ≤ G (x+y)-G (x+y-a)+δ := by
  let G := prefixMass (completed Ω ν)
  have hk := window_sum_of_target_license hΩ ha hz hb (sub_nonneg.mpr hδx) hy
    (by linarith only [hxy,hδ])
    (Or.inr (Or.inr (by linarith only [hlicense])))
  have h₁ : G x ≤ G (x-δ)+δ := by
    have h := prefixMass_lipschitz (completed Ω ν) (sub_le_self x hδ)
    dsimp only [G]
    linarith only [h]
  have h₂ : G (x-δ-a) ≤ G (x-a) :=
    prefixMass_mono _ (sub_le_sub_right (sub_le_self x hδ) a)
  have h₃ := ReturnWindows.window_monotone hΩ hz
    (show x-δ+y ≤ x+y by linarith only [hδ])
  dsimp only [G] at *
  linarith only [hk,h₁,h₂,h₃]

/-- Short actual target return supplies the same missing point for every
root window. The qualified-root condition is absent. -/
theorem window_sum (hΩ : ZeroFibre.TargetAdmissible Ω ν)
    {a b x y : ℝ} {z : Q} (ha : 0 < a) (hz : a ∈ Ω z)
    (hb : b ∈ Ω ν) (hshort : 3*b ≤ 1+a)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hxy : x + y ≤ 1) :
    (prefixMass (completed Ω ν) x - prefixMass (completed Ω ν) (x-a)) +
      (prefixMass (completed Ω ν) y - prefixMass (completed Ω ν) (y-a)) ≤
      prefixMass (completed Ω ν) (x+y) - prefixMass (completed Ω ν) (x+y-a) := by
  by_cases hbx : b ≤ x
  · exact window_sum_with_target_input hΩ ha hz hb hbx hy
      (by linarith only [ha, hxy])
  by_cases hby : b ≤ y
  · simpa only [add_comm x y, add_comm (prefixMass (completed Ω ν) y -
      prefixMass (completed Ω ν) (y-a))] using
      window_sum_with_target_input hΩ ha hz hb hby hx
        (by linarith only [ha, hxy])
  exact window_sum_with_target_complement hΩ ha hz hb hx hy
    (by linarith only [hshort,lt_of_not_ge hbx,lt_of_not_ge hby])

end Erdos361.Final.EarlyTargetWindow

run_cmd Erdos361.Final.requireStandardAxioms ``Erdos361.Final.EarlyTargetWindow.window_sum
run_cmd Erdos361.Final.requireStandardAxioms ``Erdos361.Final.EarlyTargetWindow.window_sum_of_target_license
run_cmd Erdos361.Final.requireStandardAxioms ``Erdos361.Final.EarlyTargetWindow.window_sum_with_source_shortening
run_cmd Erdos361.Final.requireStandardAxioms ``Erdos361.Final.EarlyTargetWindow.window_sum_with_index_loss
run_cmd Erdos361.Final.requireStandardAxioms ``Erdos361.Final.EarlyTargetWindow.window_sum_with_index_loss_of_sources
