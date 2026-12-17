module
public import BearingGap.CarrierAlgebra
public import W0Lean.PeriodKneser

@[expose] public section


/-! The actual joint-window inequality from the original admissible model.
No assumption that the root label generates the finite abelian group is used. -/
noncomputable section
open MeasureTheory Set
namespace Erdos361.BearingWindowSum
open Erdos361.BearingRootOrbit Erdos361.BearingCarrierAlgebra
open Erdos361.W0Contract Erdos361.BearingCompletion Erdos361.W0Foundations Erdos361.ZeroFibre Erdos361.BearingAnchorProjection
variable {Q : Type*} [Fintype Q] [AddCommGroup Q] {Ω : Q → Set ℝ} {nu : Q}

/-- Joint-window superadditivity, including the endpoint x+y=1. -/
theorem window_sum (hΩ : TargetAdmissible Ω nu)
    (hz : ∀ g : Q, (0:ℝ)∈Ω g → g=0) {s : ℝ} {σ : Q}
    (hs0 : 0<s) (hs : s∈Ω σ) (hnu : nu∈AddSubgroup.zmultiples σ) {x y : ℝ} (hx : 0≤x) (hy : 0≤y) (hxy : x+y≤1) :
    (prefixMass (completed Ω nu) x-prefixMass (completed Ω nu) (x-s))+
      (prefixMass (completed Ω nu) y-prefixMass (completed Ω nu) (y-s)) ≤
      prefixMass (completed Ω nu) (x+y)-prefixMass (completed Ω nu) (x+y-s) := by
  let n := Fintype.card Q
  have hn : 0<n := Fintype.card_pos
  have hnr : (0:ℝ)<n := by exact_mod_cast hn
  have hnσ : n • σ=0 := card_nsmul_eq_zero
  let T : ℝ := n*s
  have hT : 0<T := mul_pos hnr hs0
  letI : Fact (0<T) := ⟨hT⟩
  let C := windowCarrier T Ω nu s σ n x
  let D := windowCarrier T Ω nu s σ n y
  let Y := windowCarrier T Ω nu s σ n (x+y)
  have hm (t : ℝ) (q : Q) : MeasurableSet (windowCarrier T Ω nu s σ n t q) :=
    windowCarrier_measurable hΩ hs0 σ n rfl t q
  have hC : (0:AddCircle T)∈C 0 := carrier_zero hn rfl hnσ hΩ hz hs0 hs hx
  have hD : (0:AddCircle T)∈D 0 := carrier_zero hn rfl hnσ hΩ hz hs0 hs hy
  have hadd (g q : Q) (z w : AddCircle T) (hzc : z∈C g) (hwd : w∈D q) :
      z+w∈Y (g+q) := carrier_add hn rfl hnσ hΩ hz hs0 hs hzc hwd
  obtain ⟨k,hk⟩ := AddSubgroup.mem_zmultiples_iff.mp hnu
  let ξ : AddCircle T := ((1-(k:ℝ)*s:ℝ):AddCircle T)
  have hp : project s σ (1-(k:ℝ)*s,0)=project s σ (1,nu) := by
    have hr : project s σ (k • (s,σ))=0 := by
      rw [map_zsmul,project_root,smul_zero]
    have he : (1-(k:ℝ)*s,0)+k • (s,σ)=(1,nu) := by
      ext
      · simp [Prod.smul_mk,zsmul_eq_mul]
      · simpa [Prod.smul_mk] using hk
    rw [← he,map_add,hr,add_zero]
  have hmiss : ξ∉Y 0 := by
    intro hin
    have hproj := (carrier_iff σ hn rfl hnσ Ω nu (x+y) ξ 0).mp hin
    rw [carrierMap_coe,hp] at hproj
    exact window_target_not_mem hΩ hz hs0 hs hxy hproj
  have hk := Erdos361.W0PeriodKneser.borel_missing_axis C D Y (hm x) (hm y)
    hC hD hadd ξ hmiss
  dsimp only [C,D,Y] at hk
  rw [windowCarrier_mass hΩ hs0 σ n rfl x,
    windowCarrier_mass hΩ hs0 σ n rfl y,
    windowCarrier_mass hΩ hs0 σ n rfl (x+y),← mul_add] at hk
  exact (mul_le_mul_iff_right₀ (mul_pos hnr (card_pos' (Q := Q)))).mp hk


end Erdos361.BearingWindowSum
