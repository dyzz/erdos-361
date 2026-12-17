module
public import Erdos361.W0.RootOrbit

@[expose] public section


/-! The finite orbit carrier is the full inverse image of the actual anchor
window. This transfers the already proved algebraic properties of windows. -/
noncomputable section
open Set
open scoped Pointwise
namespace Erdos361.W0CarrierAlgebra
open Erdos361.W0RootOrbit Erdos361.W0AnchorProjection Erdos361.W0CircleProjection
open Erdos361.W0Contract Erdos361.W0Completion
variable {Q : Type*} [Fintype Q] [AddCommGroup Q]

/-- Forget a full period of the lifted circle and pass to the anchor quotient. -/
def carrierMap {T s : ℝ} (σ : Q) (n : ℕ) (hnT : n*s=T) (hnσ : n • σ=0) :
    AddCircle T × Q →+ AnchorQuotient s σ :=
  (QuotientAddGroup.lift (AddSubgroup.zmultiples T)
    ((project s σ).comp (AddMonoidHom.inl ℝ Q)) (by
      apply AddSubgroup.zmultiples_le.mpr
      change project s σ (T,0)=0
      rw [← hnT,← hnσ]
      exact project_multiple s σ n)).coprod
    ((project s σ).comp (AddMonoidHom.inr ℝ Q))

@[simp] theorem carrierMap_coe {T s : ℝ} (σ : Q) (n : ℕ)
    (hnT : n*s=T) (hnσ : n • σ=0) (x : ℝ) (q : Q) :
    carrierMap σ n hnT hnσ ((x:AddCircle T),q)=project s σ (x,q) := by
  change project s σ (x,0)+project s σ (0,q)=project s σ (x,q)
  rw [← map_add]
  simp

/-- Integer shifts by the root reduce to one of n nonnegative shifts. -/
theorem reduce_root_shift {G : Type*} [AddCommGroup G] (r : G) {n : ℕ}
    (hn : 0<n) (hr : n • r=0) (k : ℤ) :
    ∃ j : ℕ, j<n ∧ k • r=j • r := by
  have hnz : (0:ℤ)<n := by exact_mod_cast hn
  let j := (k % (n:ℤ)).toNat
  have hjz : (j:ℤ)=k%(n:ℤ) := Int.toNat_of_nonneg (Int.emod_nonneg _ (ne_of_gt hnz))
  refine ⟨j,?_,?_⟩
  · have hh := Int.emod_lt_of_pos k hnz
    rw [← hjz] at hh
    exact_mod_cast hh
  · have hrz : (n:ℤ) • r=0 := by simpa using hr
    have he := Int.emod_add_mul_ediv k (n:ℤ)
    calc k • r = (k%(n:ℤ)+(n:ℤ)*(k/(n:ℤ))) • r := by rw [he]
      _ = (k%(n:ℤ)) • r := by rw [add_zsmul,mul_comm (n:ℤ),mul_zsmul,hrz,smul_zero,add_zero]
      _ = j • r := by rw [← hjz,natCast_zsmul]

/-- Equal anchor projections differ by a finite root translate on the lifted circle. -/
theorem project_eq_finite_shift {T s : ℝ} (σ : Q) {n : ℕ} (hn : 0<n)
    (hnT : n*s=T) (hnσ : n • σ=0) {x y : ℝ} {g q : Q}
    (hp : project s σ (x,g)=project s σ (y,q)) :
    ∃ j : ℕ, j<n ∧ ((x:AddCircle T),g)=((↑(y+j*s):AddCircle T),q+j • σ) := by
  obtain ⟨v,hv,hvsum⟩ := (QuotientAddGroup.mk'_eq_mk' (AddSubgroup.zmultiples (s,σ))).mp hp
  obtain ⟨k,rfl⟩ := AddSubgroup.mem_zmultiples_iff.mp hv
  let f : (ℝ × Q) →+ (AddCircle T × Q) :=
    ((QuotientAddGroup.mk' (AddSubgroup.zmultiples T)).comp (AddMonoidHom.fst ℝ Q)).prod
      (AddMonoidHom.snd ℝ Q)
  have hf (a : ℝ) (b : Q) : f (a,b)=((a:AddCircle T),b) := rfl
  have hr : n • f (s,σ)=0 := by
    ext
    · change n • (s:AddCircle T)=0
      rw [← AddCircle.coe_nsmul,nsmul_eq_mul,hnT,AddCircle.coe_period]
    · exact hnσ
  obtain ⟨j,hj,he⟩ := reduce_root_shift (f (s,σ)) hn hr (-k)
  refine ⟨j,hj,?_⟩
  have hv' : (x,g)=(y,q)+(-k) • (s,σ) := by rw [← hvsum]; simp
  have hh := congrArg f hv'
  simp only [map_add,map_zsmul,he] at hh
  simpa only [hf,Prod.smul_mk,Prod.mk_add_mk,← AddCircle.coe_nsmul,nsmul_eq_mul,
    ← AddCircle.coe_add] using hh

/-- The carrier contains every lift of a window point, not just selected lifts. -/
theorem carrier_iff {T s : ℝ} (σ : Q) {n : ℕ} (hn : 0<n)
    (hnT : n*s=T) (hnσ : n • σ=0) (Ω : Q → Set ℝ) (t : ℝ)
    (z : AddCircle T) (q : Q) :
    z∈windowCarrier T Ω s σ n t q ↔
      carrierMap σ n hnT hnσ (z,q)∈projectedWindow Ω s σ t := by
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

theorem carrier_zero {T s : ℝ} {σ : Q} {n : ℕ} (hn : 0<n)
    (hnT : n*s=T) (hnσ : n • σ=0) {Ω : Q → Set ℝ} (hΩ : Admissible Ω)
    (hz : ∀ g : Q, (0:ℝ)∈Ω g → g=0) (hs0 : 0<s) (hs : s∈Ω σ)
    {t : ℝ} (ht : 0≤t) : (0:AddCircle T)∈windowCarrier T Ω s σ n t 0 := by
  rw [carrier_iff σ hn hnT hnσ]
  change carrierMap σ n hnT hnσ 0∈_
  rw [map_zero]
  exact window_zero hΩ hz hs0 hs ht

theorem carrier_add {T s : ℝ} {σ : Q} {n : ℕ} (hn : 0<n)
    (hnT : n*s=T) (hnσ : n • σ=0) {Ω : Q → Set ℝ} (hΩ : Admissible Ω)
    (hz : ∀ g : Q, (0:ℝ)∈Ω g → g=0) (hs0 : 0<s) (hs : s∈Ω σ)
    {x y : ℝ} {z w : AddCircle T} {g q : Q}
    (hzx : z∈windowCarrier T Ω s σ n x g)
    (hwy : w∈windowCarrier T Ω s σ n y q) :
    z+w∈windowCarrier T Ω s σ n (x+y) (g+q) := by
  rw [carrier_iff σ hn hnT hnσ] at *
  change carrierMap σ n hnT hnσ ((z,g)+(w,q))∈_
  rw [map_add]
  exact window_add hΩ hz hs0 hs x y (Set.add_mem_add hzx hwy)

theorem carrier_target_not_mem {T s : ℝ} {σ : Q} {n : ℕ} (hn : 0<n)
    (hnT : n*s=T) (hnσ : n • σ=0) {Ω : Q → Set ℝ} (hΩ : Admissible Ω)
    (hz : ∀ g : Q, (0:ℝ)∈Ω g → g=0) (hs0 : 0<s) (hs : s∈Ω σ)
    {t : ℝ} (ht : t≤1) : ((↑(1:ℝ)):AddCircle T)∉windowCarrier T Ω s σ n t 0 := by
  rw [carrier_iff σ hn hnT hnσ,carrierMap_coe]
  exact window_target_not_mem hΩ hz hs0 hs ht

end Erdos361.W0CarrierAlgebra
