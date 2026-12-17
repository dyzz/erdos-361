module
public import Erdos361Final.BetaReturnWindowSum
public import Erdos361Final.BetaReturnMass

@[expose] public section


noncomputable section
open MeasureTheory Set
namespace Erdos361.Final.ReturnCosetWindows
open Erdos361.W0Contract Erdos361.W0Foundations Erdos361.ZeroFibre
open Erdos361.Final.ReturnCompletion Erdos361.Final.ReturnOrbit
open Erdos361.Final.ReturnProjection Erdos361.Final.ReturnCarrier Erdos361.Final.ReturnMass
variable {Q : Type*} [Fintype Q] [AddCommGroup Q] {Ω : Q → Set ℝ} {nu : Q}

theorem carrier_coset {T a : ℝ} (H : AddSubgroup Q) [Fintype H]
    (σ : H) (n : ℕ) (c : Q) (t : ℝ) (h : H) :
    windowCarrier T Ω nu a σ n t (h+c)=
      circleOrbit T (fun g:H=>completed Ω nu (g+c)∩Ioc (t-a) t) a σ n h := by
  have he (j:ℕ) : (h:Q)+c-j • (σ:Q)=((h-j • σ:H):Q)+c := by
    simp only [AddSubgroup.coe_sub,AddSubgroup.coe_nsmul]
    abel
  simp only [windowCarrier,circleOrbit,realOrbit,windowFibers,he]

theorem coset_carrier_mass {T a : ℝ} [Fact (0<T)]
    (hΩ : TargetAdmissible Ω nu) (H : AddSubgroup Q) [Fintype H]
    (σ : H) (n : ℕ) (hnT : n*a=T) (ha : 0<a) (c : Q) (t : ℝ) :
    (∑h:H,(volume (windowCarrier T Ω nu a σ n t (h+c))).toReal)=
      (n:ℝ)*(Fintype.card H:ℝ)*
      (prefixMass (coset (completed Ω nu) H c) t-
        prefixMass (coset (completed Ω nu) H c) (t-a)) := by
  simp_rw [carrier_coset H σ n c t]
  rw [circleOrbit_mass ha
    (fun g:H=>(completed_measurable hΩ (g+c)).inter measurableSet_Ioc)
    (fun _=>Set.inter_subset_right) σ n hnT]
  have hs := strip_sum (X := coset (completed Ω nu) H c)
    (fun g=>completed_measurable hΩ (g+c))
    (fun g t ht=>completed_nonnegative hΩ ht) ha.le t
  dsimp [coset] at hs
  rw [hs]
  ring

/-- Two odd windows are bounded by the even window, for a common actual root.
The nonempty case is rooted by translation of an actual odd carrier point. -/
theorem odd_square (hΩ : TargetAdmissible Ω nu)
    (H : AddSubgroup Q) [Fintype H] (c : Q) (hc2 : c+c∈H)
    {a : ℝ} (σ : H) (ha : 0<a) (hroot : a∈Ω σ)
    (hgen : ∀g:Q,g∈H→g∈AddSubgroup.zmultiples (σ:Q))
    (hnu : nu∈H) {t : ℝ} (ht : 0≤t) (ht2 : 2*t≤1) :
    2*(prefixMass (coset (completed Ω nu) H c) t-
      prefixMass (coset (completed Ω nu) H c) (t-a))≤
      prefixMass (coset (completed Ω nu) H 0) (2*t)-
      prefixMass (coset (completed Ω nu) H 0) (2*t-a) := by
  let n := Fintype.card Q
  have hn : 0<n := Fintype.card_pos
  have hnr : (0:ℝ)<n := by exact_mod_cast hn
  have hnσ : n • (σ:Q)=0 := card_nsmul_eq_zero
  let T : ℝ := n*a
  letI : Fact (0<T) := ⟨mul_pos hnr ha⟩
  let C := fun h:H=>windowCarrier T Ω nu a σ n t (h+c)
  let Y := fun h:H=>windowCarrier T Ω nu a σ n (2*t) h
  have massC := coset_carrier_mass hΩ H σ n rfl ha c t
  have massY := coset_carrier_mass hΩ H σ n rfl ha 0 (2*t)
  have hfactor : 0<(n:ℝ)*(Fintype.card H:ℝ) := mul_pos hnr card_pos'
  by_cases hex : ∃h:H,∃z:AddCircle T,z∈C h
  · obtain ⟨h0,z0,hz0⟩ := hex
    let q0 : Q := h0+c
    have hq2 : q0+q0∈H := by
      have hmem := H.add_mem (H.add_mem h0.property h0.property) hc2
      simpa [q0,add_assoc,add_left_comm,add_comm] using hmem
    let q2 : H := ⟨q0+q0,hq2⟩
    let C' := fun h:H=> {z:AddCircle T | z+z0∈C (h+h0)}
    let Y' := fun h:H=> {z:AddCircle T | z+(z0+z0)∈Y (h+q2)}
    have hmC (h:H) : MeasurableSet (C' h) :=
      (windowCarrier_measurable hΩ ha (σ:Q) n rfl t ((h+h0:H)+c)).preimage
        (measurable_id.add_const z0)
    have hrC : (0:AddCircle T)∈C' 0 := by simpa [C',C] using hz0
    have hadd (g h:H) (z w:AddCircle T) (hz:z∈C' g) (hw:w∈C' h) : z+w∈Y' (g+h) := by
      have hh := carrier_add hn rfl hnσ hΩ ha hroot hz hw
      have hlabel : ((g+h+q2:H):Q)=((g+h0:H):Q)+c+(((h+h0:H):Q)+c) := by
        change (g:Q)+(h:Q)+((h0:Q)+c+((h0:Q)+c))=
          ((g:Q)+(h0:Q))+c+(((h:Q)+(h0:Q))+c)
        abel
      change z+w+(z0+z0)∈windowCarrier T Ω nu a σ n (2*t) ((g+h+q2:H):Q)
      rw [hlabel]
      simpa [add_assoc,add_left_comm,add_comm,two_mul] using hh
    have htarget : nu-(q0+q0)∈AddSubgroup.zmultiples (σ:Q) := hgen _ (H.sub_mem hnu hq2)
    obtain ⟨k,hk⟩ := AddSubgroup.mem_zmultiples_iff.mp htarget
    let ξ : AddCircle T := ((1-(k:ℝ)*a:ℝ):AddCircle T)-(z0+z0)
    have hp : project a (σ:Q) (1-(k:ℝ)*a,q0+q0)=project a (σ:Q) (1,nu) := by
      have hrep : project a (σ:Q) (k • (a,(σ:Q)))=0 := by rw [map_zsmul,project_root,smul_zero]
      have he : (1-(k:ℝ)*a,q0+q0)+k • (a,(σ:Q))=(1,nu) := by
        ext
        · simp [Prod.smul_mk,zsmul_eq_mul]
        · change q0+q0+k • (σ:Q)=nu
          rw [hk]; abel
      rw [← he,map_add,hrep,add_zero]
    have hmiss : ξ∉Y' 0 := by
      intro hh
      change ξ+(z0+z0)∈windowCarrier T Ω nu a σ n (2*t) ((0+q2:H):Q) at hh
      simp only [ξ,sub_add_cancel,zero_add] at hh
      have hp' := (carrier_iff (σ:Q) hn rfl hnσ Ω nu (2*t) _ _).mp hh
      rw [carrierMap_coe,hp] at hp'
      exact window_target_not_mem hΩ ha hroot ht2 hp'
    have hK := Erdos361.W0PeriodKneser.borel_missing_axis C' C' Y' hmC hmC hrC hrC hadd ξ hmiss
    have hvol (A:AddCircle T→Prop) : volume {z | A (z+z0)}=volume {z | A z} := by
      exact measure_preimage_add_right volume z0 {z | A z}
    have hsumC : (∑h:H,(volume (C' h)).toReal)=∑h:H,(volume (C h)).toReal := by
      change (∑h:H,(volume ((fun z:AddCircle T=>z+z0) ⁻¹' C (h+h0))).toReal)=_
      simp_rw [measure_preimage_add_right volume z0]
      exact Equiv.sum_comp (Equiv.addRight h0) (fun h:H=>(volume (C h)).toReal)
    have hsumY : (∑h:H,(volume (Y' h)).toReal)=∑h:H,(volume (Y h)).toReal := by
      change (∑h:H,(volume ((fun z:AddCircle T=>z+(z0+z0)) ⁻¹' Y (h+q2))).toReal)=_
      simp_rw [measure_preimage_add_right volume (z0+z0)]
      exact Equiv.sum_comp (Equiv.addRight q2) (fun h:H=>(volume (Y h)).toReal)
    rw [hsumC,hsumY] at hK
    dsimp [C,Y] at hK
    rw [massC] at hK
    simp only [add_zero] at massY
    rw [massY] at hK
    nlinarith
  · have he : ∀h:H,C h=∅ := by
      intro h
      apply eq_empty_iff_forall_notMem.mpr
      intro z hz
      exact hex ⟨h,z,hz⟩
    have hz : (∑h:H,(volume (C h)).toReal)=0 := by simp [he]
    dsimp [C] at hz
    rw [massC] at hz
    have hmono := prefixMass_mono (coset (completed Ω nu) H 0) (show 2*t-a≤2*t by linarith)
    nlinarith
end Erdos361.Final.ReturnCosetWindows
