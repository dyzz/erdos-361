module
public import Erdos361.W0.CarrierAlgebra
public import Erdos361.W0.PeriodKneser

@[expose] public section


/-! Stronger cutoff exclusion used by the single-band argument.
The strict cutoff 1+s is essential: equality is not asserted. -/
noncomputable section
open MeasureTheory Set
namespace Erdos361.W0ExtendedWindow
open Erdos361.W0RootOrbit Erdos361.W0CarrierAlgebra Erdos361.W0AnchorProjection
open Erdos361.W0Contract Erdos361.W0Completion Erdos361.W0Foundations
open Erdos361.W0RootWindows
variable {Q : Type*} [Fintype Q] [AddCommGroup Q] {Ω : Q → Set ℝ}

theorem prefix_target_not_mem_extended (hΩ : Admissible Ω)
    (hz : ∀ g : Q, (0:ℝ)∈Ω g → g=0) {s : ℝ} {σ : Q}
    (hs0 : 0<s) (hs : s∈Ω σ) {t : ℝ} (ht : t<1+s) :
    project s σ (1,0) ∉ projectedPrefix Ω s σ t := by
  rintro ⟨x,g,hx,hxt,hproj⟩
  obtain ⟨v,hv,hvsum⟩ := (QuotientAddGroup.mk'_eq_mk' (AddSubgroup.zmultiples (s,σ))).mp hproj
  obtain ⟨k,rfl⟩ := AddSubgroup.mem_zmultiples_iff.mp hv
  have htime : x+(k:ℝ)*s=1 := by
    have hh := congrArg Prod.fst hvsum
    simpa [Prod.smul_mk,zsmul_eq_mul] using hh
  have hlabel : g+k • σ=0 := congrArg Prod.snd hvsum
  have hkreal : (-1:ℝ)<k := by nlinarith
  have hkint : (-1:ℤ)<k := by exact_mod_cast hkreal
  have hk : 0≤k := by omega
  have hn : (k.toNat : ℤ)=k := Int.toNat_of_nonneg hk
  have hnreal : (k.toNat : ℝ)=(k:ℝ) := by exact_mod_cast hn
  have hnlabel : k.toNat • σ = k • σ := by
    calc k.toNat • σ = (k.toNat : ℤ) • σ := (natCast_zsmul σ k.toNat).symm
      _ = k • σ := congrArg (fun j : ℤ => j • σ) hn
  have hm := completed_additive hΩ hz hx
    (completed_contains hΩ _ (Erdos361.W0Model.multiple_mem hΩ hs k.toNat))
  rw [hnreal,hnlabel,htime,hlabel] at hm
  exact completed_avoids hm

theorem carrier_target_not_mem_extended {T s : ℝ} {σ : Q} {n : ℕ} (hn : 0<n)
    (hnT : n*s=T) (hnσ : n • σ=0) {Ω : Q → Set ℝ} (hΩ : Admissible Ω)
    (hz : ∀ g : Q, (0:ℝ)∈Ω g → g=0) (hs0 : 0<s) (hs : s∈Ω σ)
    {t : ℝ} (ht : t<1+s) : ((↑(1:ℝ)):AddCircle T)∉windowCarrier T Ω s σ n t 0 := by
  rw [carrier_iff σ hn hnT hnσ,carrierMap_coe,window_eq_prefix hΩ hz hs0 hs]
  exact prefix_target_not_mem_extended hΩ hz hs0 hs ht

theorem window_sum_extended (hΩ : Admissible Ω)
    (hz : ∀ g : Q, (0:ℝ)∈Ω g → g=0) {s : ℝ} {σ : Q}
    (hs0 : 0<s) (hs : s∈Ω σ) {x y : ℝ} (hx : 0≤x) (hy : 0≤y) (hxy : x+y<1+s) :
    (prefixMass (completed Ω) x-prefixMass (completed Ω) (x-s))+
      (prefixMass (completed Ω) y-prefixMass (completed Ω) (y-s)) ≤
      prefixMass (completed Ω) (x+y)-prefixMass (completed Ω) (x+y-s) := by
  let n := Fintype.card Q
  have hn : 0<n := Fintype.card_pos
  have hnr : (0:ℝ)<n := by exact_mod_cast hn
  have hnσ : n • σ=0 := card_nsmul_eq_zero
  let T : ℝ := n*s
  have hT : 0<T := mul_pos hnr hs0
  letI : Fact (0<T) := ⟨hT⟩
  let C := windowCarrier T Ω s σ n x
  let D := windowCarrier T Ω s σ n y
  let Y := windowCarrier T Ω s σ n (x+y)
  have hm (t : ℝ) (q : Q) : MeasurableSet (windowCarrier T Ω s σ n t q) :=
    windowCarrier_measurable hΩ hs0 σ n rfl t q
  have hC : (0:AddCircle T)∈C 0 := carrier_zero hn rfl hnσ hΩ hz hs0 hs hx
  have hD : (0:AddCircle T)∈D 0 := carrier_zero hn rfl hnσ hΩ hz hs0 hs hy
  have hadd (g q : Q) (z w : AddCircle T) (hzc : z∈C g) (hwd : w∈D q) :
      z+w∈Y (g+q) := carrier_add hn rfl hnσ hΩ hz hs0 hs hzc hwd
  have hmiss : ((↑(1:ℝ)):AddCircle T)∉Y 0 :=
    carrier_target_not_mem_extended hn rfl hnσ hΩ hz hs0 hs hxy
  have hk := Erdos361.W0PeriodKneser.borel_missing_axis C D Y (hm x) (hm y)
    hC hD hadd ((↑(1:ℝ)):AddCircle T) hmiss
  dsimp only [C,D,Y] at hk
  rw [windowCarrier_mass hΩ hs0 σ n rfl x,
    windowCarrier_mass hΩ hs0 σ n rfl y,
    windowCarrier_mass hΩ hs0 σ n rfl (x+y),← mul_add] at hk
  exact (mul_le_mul_iff_right₀ (mul_pos hnr (card_pos' (Q := Q)))).mp hk

end Erdos361.W0ExtendedWindow
