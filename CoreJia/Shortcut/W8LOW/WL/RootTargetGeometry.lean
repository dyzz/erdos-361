module
public import Shortcut.W8LOW.WL.RootTargetCompletion
public import W0Lean.AnchorProjection

@[expose] public section

-- cj_merge: transitive imports that the original version of a replaced module brought
@[expose] public section
noncomputable section
open Set
open scoped Pointwise
namespace Shortcut.W8LOW.WL.CoreJiaRootGeometry
open Erdos361.W0AnchorProjection
variable {Q : Type*} [Fintype Q] [AddCommGroup Q]

/-- An actual additive source; Borel completion need not be closed. -/
structure Source (M : Q → Set ℝ) (ν : Q) : Prop where
  origin : (0:ℝ) ∈ M 0
  additive : ∀ g h s t, s ∈ M g → t ∈ M h → s+t ∈ M (g+h)
  avoids : (1:ℝ) ∉ M ν

variable {M : Q → Set ℝ} {ν : Q}

theorem completed_source {Ω : Q → Set ℝ}
    (hΩ : Erdos361.Final.TargetAdmissible Ω ν)
    (hz : ∀ g, (0:ℝ) ∈ Ω g → g=0) :
    Source (CoreJiaRootCompletion.completed Ω ν) ν :=
  ⟨CoreJiaRootCompletion.completed_origin hΩ,
   fun _ _ _ _ => CoreJiaRootCompletion.completed_additive hΩ hz,
   CoreJiaRootCompletion.completed_avoids⟩

theorem multiple_mem (hM : Source M ν) {a : ℝ} {σ : Q}
    (hr : a ∈ M σ) (n : ℕ) : (n:ℝ)*a ∈ M (n • σ) := by
  induction n with
  | zero => simpa using hM.origin
  | succ n ih =>
    simpa [Nat.cast_add, Nat.cast_one, add_mul, add_nsmul] using
      hM.additive (n • σ) σ ((n:ℝ)*a) a ih hr

def rootPrefix (M : Q → Set ℝ) (a : ℝ) (σ : Q) (t : ℝ) : Set (AnchorQuotient a σ) :=
  {z | ∃ x g, x ∈ M g ∧ x ≤ t ∧ project a σ (x,g)=z}

def window (M : Q → Set ℝ) (a : ℝ) (σ : Q) (t : ℝ) : Set (AnchorQuotient a σ) :=
  {z | ∃ x g, x ∈ M g ∧ t-a < x ∧ x ≤ t ∧ project a σ (x,g)=z}

theorem window_eq_prefix (hM : Source M ν) {a : ℝ} {σ : Q}
    (ha : 0<a) (hr : a∈M σ) (t : ℝ) : window M a σ t = rootPrefix M a σ t := by
  ext z
  constructor
  · rintro ⟨x,g,hx,_,hxt,hp⟩
    exact ⟨x,g,hx,hxt,hp⟩
  · rintro ⟨x,g,hx,hxt,hp⟩
    let n : ℕ := ⌊(t-x)/a⌋₊
    have hnle : (n:ℝ)≤(t-x)/a := Nat.floor_le (div_nonneg (sub_nonneg.mpr hxt) ha.le)
    have hnlt : (t-x)/a<(n:ℝ)+1 := Nat.lt_floor_add_one _
    have hle : (n:ℝ)*a≤t-x := (le_div_iff₀ ha).mp hnle
    have hlt : t-x<((n:ℝ)+1)*a := (div_lt_iff₀ ha).mp hnlt
    refine ⟨x+n*a,g+n • σ,hM.additive _ _ _ _ hx (multiple_mem hM hr n),
      by nlinarith,by linarith,?_⟩
    change project a σ ((x,g)+(n*a,n • σ))=z
    rw [map_add,project_multiple,add_zero,hp]

/-- Strict extended cutoff is essential: integer aliases can only add roots forward. -/
theorem target_missing_extended (hM : Source M ν) {a : ℝ} {σ : Q}
    (ha : 0<a) (hr : a∈M σ) {t : ℝ} (ht : t<1+a) :
    project a σ (1,ν) ∉ rootPrefix M a σ t := by
  rintro ⟨x,g,hx,hxt,hproj⟩
  obtain ⟨v,hv,hvsum⟩ :=
    (QuotientAddGroup.mk'_eq_mk' (AddSubgroup.zmultiples (a,σ))).mp hproj
  obtain ⟨k,rfl⟩ := AddSubgroup.mem_zmultiples_iff.mp hv
  have htime : x+(k:ℝ)*a=1 := by
    simpa [Prod.smul_mk,zsmul_eq_mul] using congrArg Prod.fst hvsum
  have hlabel : g+k • σ=ν := congrArg Prod.snd hvsum
  have hkreal : (-1:ℝ)<k := by nlinarith
  have hkint : (-1:ℤ)<k := by exact_mod_cast hkreal
  have hk : 0≤k := by omega
  have hn : (k.toNat : ℤ)=k := Int.toNat_of_nonneg hk
  have hnreal : (k.toNat : ℝ)=(k:ℝ) := by exact_mod_cast hn
  have hnlabel : k.toNat • σ = k • σ := by
    rw [← natCast_zsmul, hn]
  have hm := hM.additive _ _ _ _ hx (multiple_mem hM hr k.toNat)
  rw [hnreal,hnlabel,htime,hlabel] at hm
  exact hM.avoids hm

theorem window_add (hM : Source M ν) {a : ℝ} {σ : Q}
    (ha : 0<a) (hr : a∈M σ) (x y : ℝ) :
    window M a σ x + window M a σ y ⊆ window M a σ (x+y) := by
  simp only [window_eq_prefix hM ha hr]
  rintro z ⟨u,⟨s,g,hs,hsx,hsu⟩,v,⟨t,h,ht,hty,htv⟩,huv⟩
  refine ⟨s+t,g+h,hM.additive _ _ _ _ hs ht,add_le_add hsx hty,?_⟩
  change project a σ ((s,g)+(t,h))=z
  rw [map_add,hsu,htv]
  exact huv


end Shortcut.W8LOW.WL.CoreJiaRootGeometry
