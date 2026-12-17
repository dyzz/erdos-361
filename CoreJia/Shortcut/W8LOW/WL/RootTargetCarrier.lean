module
public import Shortcut.W8LOW.WL.RootTargetTimeDirection
public import W0Lean.CarrierAlgebra
public import W0Lean.PeriodKneser
public import Shortcut.W8LOW.WL.RootSelectorAudit

@[expose] public section

-- cj_merge: transitive imports that the original version of a replaced module brought
@[expose] public section
noncomputable section
open Set MeasureTheory
open scoped Pointwise
namespace Shortcut.W8LOW.WL.CoreJiaRootCarrier
open Erdos361.W0RootOrbit Erdos361.W0AnchorProjection Erdos361.W0CarrierAlgebra
open Erdos361.W0Contract Erdos361.W0Foundations Erdos361.Final CoreJiaRootCompletion
variable {Q : Type*} [Fintype Q] [AddCommGroup Q]
def windowFibers (Ω : Q → Set ℝ) (ν : Q) (s t : ℝ) (q : Q) : Set ℝ :=
  completed Ω ν q ∩ Ioc (t-s) t

def windowCarrier (T : ℝ) (Ω : Q → Set ℝ) (ν : Q) (s : ℝ) (σ : Q) (n : ℕ) (t : ℝ)
    (q : Q) : Set (AddCircle T) := circleOrbit T (windowFibers Ω ν s t) s σ n q

theorem windowCarrier_measurable {T : ℝ} [Fact (0<T)] {Ω : Q → Set ℝ} {ν : Q}
    (hΩ : TargetAdmissible Ω ν) {s : ℝ} (hs : 0<s) (σ : Q) (n : ℕ) (hnT : n*s=T)
    (t : ℝ) (q : Q) : MeasurableSet (windowCarrier T Ω ν s σ n t q) := by
  exact circleOrbit_measurable hs
    (fun q => (completed_measurable hΩ q).inter measurableSet_Ioc)
    (fun _ => Set.inter_subset_right) σ n hnT q

/-- Exact mass of the lifted actual window, with the finite-label and orbit
multiplicities explicit. This is the measure equality needed to cancel factors
when applying circle Kneser to three windows of the same root. -/
theorem windowCarrier_mass {T : ℝ} [Fact (0<T)] {Ω : Q → Set ℝ} {ν : Q}
    (hΩ : TargetAdmissible Ω ν) {s : ℝ} (hs : 0<s) (σ : Q) (n : ℕ) (hnT : n*s=T) (t : ℝ) :
    (∑ q : Q,(volume (windowCarrier T Ω ν s σ n t q)).toReal) =
      (n:ℝ)*(Fintype.card Q:ℝ)*
        (prefixMass (completed Ω ν) t-prefixMass (completed Ω ν) (t-s)) := by
  have hm := circleOrbit_mass (T := T) (A := windowFibers Ω ν s t) (t := t) hs
    (fun q => (completed_measurable hΩ q).inter measurableSet_Ioc)
    (fun _ => Set.inter_subset_right) σ n hnT
  have hw : (∑ g : Q, (volume (completed Ω ν g ∩ Ioc (t-s) t)).toReal) /
      (Fintype.card Q:ℝ) = prefixMass (completed Ω ν) t-prefixMass (completed Ω ν) (t-s) := by
    rw [CoreJiaRootWindows.slice_integral hΩ]
    unfold CoreJiaRootReflection.density
    rw [intervalIntegral.integral_div,
      intervalIntegral.integral_finsetSum (fun g _ => CoreJiaRootReflection.occupancy_integrable hΩ g (t-s) t)]
    congr 1
    apply Finset.sum_congr rfl
    intro g _
    rw [intervalIntegral.integral_of_le (by linarith : t-s≤t)]
    unfold CoreJiaRootReflection.occupancy
    rw [setIntegral_indicator (completed_measurable hΩ g),setIntegral_const]
    simp [Measure.real,Set.inter_comm]
  have hq := (div_eq_iff (ne_of_gt (card_pos' (Q := Q)))).mp hw
  change (∑ q : Q,(volume (circleOrbit T (windowFibers Ω ν s t) s σ n q)).toReal) = _
  rw [hm]
  change (n:ℝ)*(∑ q : Q,(volume (completed Ω ν q ∩ Ioc (t-s) t)).toReal) = _
  rw [hq]
  ring

theorem carrier_iff {T s : ℝ} (σ : Q) {n : ℕ} (hn : 0<n)
    (hnT : n*s=T) (hnσ : n • σ=0) (Ω : Q → Set ℝ) (ν : Q) (t : ℝ)
    (z : AddCircle T) (q : Q) :
    z∈windowCarrier T Ω ν s σ n t q ↔
      carrierMap σ n hnT hnσ (z,q)∈CoreJiaRootGeometry.window (completed Ω ν) s σ t := by
  constructor
  · rintro ⟨v,hv,rfl⟩
    obtain ⟨j,hv⟩ := Set.mem_iUnion.mp hv
    obtain ⟨hj,x,hx,rfl⟩ := Set.mem_iUnion.mp hv
    refine ⟨x,q-j • σ,hx.1,hx.2.1,hx.2.2,?_⟩
    rw [carrierMap_coe]
    have he : (x+j*s,q)=(x,q-j • σ)+(j*s,j • σ) := by ext <;> simp
    rw [he,map_add,project_multiple,add_zero]
  · induction z using QuotientAddGroup.induction_on with
    | H x =>
      rw [carrierMap_coe]
      rintro ⟨y,g,hy,hlo,hhi,hp⟩
      obtain ⟨j,hj,he⟩ := project_eq_finite_shift σ hn hnT hnσ hp.symm
      have htime := congrArg Prod.fst he
      have hlabel := congrArg Prod.snd he
      dsimp only at htime hlabel
      have hq : q-j • σ=g := by rw [hlabel]; simp
      refine ⟨y+j*s,?_,htime.symm⟩
      apply Set.mem_iUnion.mpr
      refine ⟨j,Set.mem_iUnion.mpr ⟨Finset.mem_range.mpr hj,?_⟩⟩
      refine ⟨y,?_,rfl⟩
      rw [hq]
      exact ⟨hy,hlo,hhi⟩


variable {Ω : Q → Set ℝ} {ν : Q}


end Shortcut.W8LOW.WL.CoreJiaRootCarrier
