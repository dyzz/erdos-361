module
public import BearingGap.TimeDirection

@[expose] public section


/-! The actual twisted anchor quotient and its prefix/window sets.
This file proves the set-theoretic interface, including the forbidden target
at cutoff 1. It does not assert a Haar-measure or Kneser theorem. -/
noncomputable section
open MeasureTheory Set
open scoped Pointwise
namespace Erdos361.BearingAnchorProjection
open Erdos361.W0Contract Erdos361.BearingCompletion Erdos361.BearingTimeDirection Erdos361.ZeroFibre
open Erdos361.BearingRootWindows Erdos361.BearingReflectionMass
variable {Q : Type*} [Fintype Q] [AddCommGroup Q]
variable {Ω : Q → Set ℝ} {nu : Q}

abbrev AnchorQuotient (s : ℝ) (σ : Q) :=
  (ℝ × Q) ⧸ AddSubgroup.zmultiples (s,σ)

def project (s : ℝ) (σ : Q) : (ℝ × Q) →+ AnchorQuotient s σ :=
  QuotientAddGroup.mk' (AddSubgroup.zmultiples (s,σ))

def projectedPrefix (Ω : Q → Set ℝ) (nu : Q) (s : ℝ) (σ : Q) (t : ℝ) :
    Set (AnchorQuotient s σ) :=
  {z | ∃ x g, x∈completed Ω nu g ∧ x≤t ∧ project s σ (x,g)=z}

def projectedWindow (Ω : Q → Set ℝ) (nu : Q) (s : ℝ) (σ : Q) (t : ℝ) :
    Set (AnchorQuotient s σ) :=
  {z | ∃ x g, x∈completed Ω nu g ∧ t-s<x ∧ x≤t ∧ project s σ (x,g)=z}

theorem project_root (s : ℝ) (σ : Q) : project s σ (s,σ)=0 := by
  exact (QuotientAddGroup.eq_zero_iff (s,σ)).mpr (AddSubgroup.mem_zmultiples (s,σ))

theorem project_multiple (s : ℝ) (σ : Q) (n : ℕ) :
    project s σ (n*s,n • σ)=0 := by
  have hh := (project s σ).map_nsmul n (s,σ)
  simpa [Prod.smul_mk,nsmul_eq_mul,project_root] using hh

theorem prefix_zero (hΩ : TargetAdmissible Ω nu) (s : ℝ) (σ : Q) {t : ℝ} (ht : 0≤t) :
    0∈projectedPrefix Ω nu s σ t := by
  refine ⟨0,0,completed_origin hΩ,ht,?_⟩
  exact (project s σ).map_zero


theorem prefix_add (hΩ : TargetAdmissible Ω nu)
    (hz : ∀ g : Q, (0:ℝ)∈Ω g → g=0) (s : ℝ) (σ : Q) (x y : ℝ) :
    projectedPrefix Ω nu s σ x + projectedPrefix Ω nu s σ y ⊆
      projectedPrefix Ω nu s σ (x+y) := by
  rintro z ⟨u,⟨a,g,ha,hax,hau⟩,v,⟨b,h,hb,hby,hbv⟩,huv⟩
  refine ⟨a+b,g+h,completed_additive hΩ hz ha hb,add_le_add hax hby,?_⟩
  change project s σ ((a,g)+(b,h))=z
  rw [map_add,hau,hbv]
  exact huv

/-- Missing the forbidden target includes the endpoint cutoff t=1. -/
theorem target_not_mem (hΩ : TargetAdmissible Ω nu)
    (hz : ∀ g : Q, (0:ℝ)∈Ω g → g=0) {s : ℝ} {σ : Q}
    (hs0 : 0<s) (hs : s∈Ω σ) {t : ℝ} (ht : t≤1) :
    project s σ (1,nu) ∉ projectedPrefix Ω nu s σ t := by
  rintro ⟨x,g,hx,hxt,hproj⟩
  obtain ⟨v,hv,hvsum⟩ := (QuotientAddGroup.mk'_eq_mk' (AddSubgroup.zmultiples (s,σ))).mp hproj
  obtain ⟨k,rfl⟩ := AddSubgroup.mem_zmultiples_iff.mp hv
  have htime : x+(k:ℝ)*s=1 := by
    have hh := congrArg Prod.fst hvsum
    simpa [Prod.smul_mk,zsmul_eq_mul] using hh
  have hlabel : g+k • σ=nu := congrArg Prod.snd hvsum
  have hkreal : (0:ℝ)≤k := by
    by_contra hh
    have hkneg : (k:ℝ)<0 := lt_of_not_ge hh
    have hp : (k:ℝ)*s<0 := mul_neg_of_neg_of_pos hkneg hs0
    linarith
  have hk : 0≤k := by exact_mod_cast hkreal
  have hn : (k.toNat : ℤ)=k := Int.toNat_of_nonneg hk
  have hnreal : (k.toNat : ℝ)=(k:ℝ) := by exact_mod_cast hn
  have hnlabel : k.toNat • σ = k • σ := by
    calc k.toNat • σ = (k.toNat : ℤ) • σ := (natCast_zsmul σ k.toNat).symm
      _ = k • σ := congrArg (fun j : ℤ => j • σ) hn
  have hm := completed_additive hΩ hz hx
    (completed_contains hΩ _ (Erdos361.BearingRootWindows.multiple_mem hΩ hs k.toNat))
  rw [hnreal,hnlabel,htime,hlabel] at hm
  exact completed_avoids hm

/-- Every prefix representative can be shifted forward by an actual root
multiple into the terminal half-open strip, preserving its quotient image. -/
theorem window_eq_prefix (hΩ : TargetAdmissible Ω nu)
    (hz : ∀ g : Q, (0:ℝ)∈Ω g → g=0) {s : ℝ} {σ : Q}
    (hs0 : 0<s) (hs : s∈Ω σ) (t : ℝ) :
    projectedWindow Ω nu s σ t = projectedPrefix Ω nu s σ t := by
  ext z
  constructor
  · rintro ⟨x,g,hx,_,hxt,hp⟩
    exact ⟨x,g,hx,hxt,hp⟩
  · rintro ⟨x,g,hx,hxt,hp⟩
    let n : ℕ := ⌊(t-x)/s⌋₊
    have hnle : (n:ℝ)≤(t-x)/s := Nat.floor_le (div_nonneg (sub_nonneg.mpr hxt) hs0.le)
    have hnlt : (t-x)/s<(n:ℝ)+1 := Nat.lt_floor_add_one _
    have htimele : (n:ℝ)*s≤t-x := (le_div_iff₀ hs0).mp hnle
    have htimelt : t-x<((n:ℝ)+1)*s := (div_lt_iff₀ hs0).mp hnlt
    have hm := completed_additive hΩ hz hx
      (completed_contains hΩ _ (Erdos361.BearingRootWindows.multiple_mem hΩ hs n))
    refine ⟨x+n*s,g+n • σ,hm,by nlinarith,by linarith,?_⟩
    change project s σ ((x,g)+(n*s,n • σ))=z
    rw [map_add,project_multiple,add_zero,hp]

theorem window_zero (hΩ : TargetAdmissible Ω nu)
    (hz : ∀ g : Q, (0:ℝ)∈Ω g → g=0) {s : ℝ} {σ : Q}
    (hs0 : 0<s) (hs : s∈Ω σ) {t : ℝ} (ht : 0≤t) :
    0∈projectedWindow Ω nu s σ t := by
  rw [window_eq_prefix hΩ hz hs0 hs]
  exact prefix_zero hΩ s σ ht

theorem window_add (hΩ : TargetAdmissible Ω nu)
    (hz : ∀ g : Q, (0:ℝ)∈Ω g → g=0) {s : ℝ} {σ : Q}
    (hs0 : 0<s) (hs : s∈Ω σ) (x y : ℝ) :
    projectedWindow Ω nu s σ x + projectedWindow Ω nu s σ y ⊆
      projectedWindow Ω nu s σ (x+y) := by
  simp only [window_eq_prefix hΩ hz hs0 hs]
  exact prefix_add hΩ hz s σ x y

theorem window_target_not_mem (hΩ : TargetAdmissible Ω nu)
    (hz : ∀ g : Q, (0:ℝ)∈Ω g → g=0) {s : ℝ} {σ : Q}
    (hs0 : 0<s) (hs : s∈Ω σ) {t : ℝ} (ht : t≤1) :
    project s σ (1,nu) ∉ projectedWindow Ω nu s σ t := by
  rw [window_eq_prefix hΩ hz hs0 hs]
  exact target_not_mem hΩ hz hs0 hs ht



/-- Physical measure of the actual terminal strip, before passing to quotient
Haar measure. The endpoints use the same half-open convention as the window. -/
def stripMass (Ω : Q → Set ℝ) (nu : Q) (s t : ℝ) : ℝ :=
  (∑ g : Q, (volume (completed Ω nu g ∩ Ioc (t-s) t)).toReal) / (Fintype.card Q : ℝ)

theorem strip_mass_eq (hΩ : TargetAdmissible Ω nu) {s : ℝ} (hs : 0≤s) (t : ℝ) :
    stripMass Ω nu s t = prefixMass (completed Ω nu) t - prefixMass (completed Ω nu) (t-s) := by
  rw [slice_integral hΩ]
  unfold stripMass density
  rw [intervalIntegral.integral_div,
    intervalIntegral.integral_finsetSum (fun g _ => occupancy_integrable hΩ g (t-s) t)]
  congr 1
  apply Finset.sum_congr rfl
  intro g _
  rw [intervalIntegral.integral_of_le (by linarith : t-s≤t)]
  unfold occupancy
  rw [setIntegral_indicator (completed_measurable hΩ g),setIntegral_const]
  simp [Measure.real,Set.inter_comm]

end Erdos361.BearingAnchorProjection
