module

public import CoreJia.MixedEndpointLift
public import CoreJia.HalfCosetReflection

@[expose] public section





/-! Physical coset accounting for L3 mixed growth. Every mass uses the
explicit subgroup denominator; no quotient atom is discarded. -/
noncomputable section
open Set MeasureTheory
open scoped Pointwise BigOperators
namespace CoreJia.MixedCosetGrowth
open HalfCosetReflection HalfActualBridge MixedEndpointLift RealFiniteGrowth
open Erdos361.W0RootOrbit
variable {Q : Type*} [AddCommGroup Q]

/-- The mass of a physical coset is independent of its chosen representative. -/
theorem cosetMass_eq_slice (H : AddSubgroup Q) [Fintype H]
    (A : Q → Set ℝ) {s : Q ⧸ H} {a : Q} (ha : (a : Q ⧸ H)=s) :
    cosetMass H A s=mass (slice H A a) := by
  have hk : a-s.out∈H := QuotientAddGroup.eq_iff_sub_mem.mp
    (ha.trans (Quotient.out_eq' s).symm)
  let k : H := ⟨a-s.out,hk⟩
  have he (j : H) : s.out+((k+j:H):Q)=a+(j:Q) := by
    dsimp only [k]
    simp only [AddSubgroup.coe_add]
    abel
  have hs : (∑ j : H,(volume (A (s.out+((k+j:H):Q)))).toReal)=
      ∑ j : H,(volume (A (s.out+(j:Q)))).toReal :=
    Equiv.sum_comp (Equiv.addLeft k) (fun j : H => (volume (A (s.out+(j:Q)))).toReal)
  simp_rw [he] at hs
  exact congrArg (fun x : ℝ => x/(Fintype.card H:ℝ)) hs.symm

/-- Actual occupied cosets have an actual source in their canonical slice. -/
theorem occupied_slice_nonempty (H : AddSubgroup Q) [Fintype (Q ⧸ H)]
    (A : Q → Set ℝ) {s : Q ⧸ H} (hs : s∈occupied H A) :
    ∃ k : H,(slice H A s.out k).Nonempty := by
  classical
  obtain ⟨g,t,hg,ht⟩ := (Finset.mem_filter.mp hs).2
  have hk : g-s.out∈H := QuotientAddGroup.eq_iff_sub_mem.mp
    (hg.trans (Quotient.out_eq' s).symm)
  refine ⟨⟨g-s.out,hk⟩,t,?_⟩
  have he : s.out+(g-s.out)=g := by abel
  simpa only [slice,he] using ht

/-- Slicing by a subgroup containing the root label commutes with the actual
finite circle cover, at every original point. -/
theorem circleOrbit_slice (H : AddSubgroup Q) (A : Q → Set ℝ) (a : Q)
    (T L : ℝ) {σ : Q} (hσ : σ∈H) (n : ℕ) (k : H) :
    circleOrbit T (slice H A a) L (⟨σ,hσ⟩ : H) n k=
      circleOrbit T A L σ n (a+(k:Q)) := by
  simp only [circleOrbit,realOrbit,slice,AddSubgroup.coe_sub,
    AddSubgroup.coe_nsmul,add_sub_assoc]

/-- The endpoint baseline in one genuinely full output coset. -/
theorem coset_receiver_gain_of_full [Fintype Q]
    (H : AddSubgroup Q) [Fintype H] {T L : ℝ} [Fact (0<T)]
    {σ : Q} (hσ : σ∈H) {n : ℕ} (hn : 0<n) (hnT : (n:ℝ)*L=T)
    (hnσ : n•σ=0) (hL : 0<L) (S A : Q → Set ℝ)
    (hSm : ∀ q,MeasurableSet (S q)) (hS : ∀ q,S q⊆Icc 0 (2*L))
    (hA : ∀ q,A q⊆Icc 0 L) (hbase : ∀ q,A q⊆S q)
    (hshift : ∀ q x,x∈A q → x+L∈S (q+σ)) (s : Q ⧸ H)
    (hfull : ∀ k : H,circleOrbit T S L σ n (s.out+(k:Q))=univ) :
    L+cosetMass H A s≤cosetMass H S s := by
  have hnH : n•(⟨σ,hσ⟩ : H)=0 := Subtype.ext (by simpa using hnσ)
  apply receiver_gain_of_full (⟨σ,hσ⟩ : H) hn hnT hnH hL
    (slice H S s.out) (slice H A s.out)
  · intro k
    exact hSm _
  · intro k
    exact hS _
  · intro k
    exact hA _
  · intro k x hx
    exact hbase _ hx
  · intro k x hx
    have hh := hshift (s.out+(k:Q)) x hx
    simpa only [slice,AddSubgroup.coe_add,add_assoc] using hh
  · intro k
    rw [circleOrbit_slice]
    exact hfull k

/-- Actual real-axis growth inside two occupied input cosets gives a lower
bound in their single original output coset. -/
theorem coset_sum_growth [Fintype Q] (H : AddSubgroup Q) [Fintype H]
    [Fintype (Q ⧸ H)] (E A : Q → Set ℝ) {L : ℝ}
    (hEc : ∀ q,IsCompact (E q)) (hAc : ∀ q,IsCompact (A q))
    (hE : ∀ q,E q⊆Icc 0 L) (hA : ∀ q,A q⊆Icc 0 L)
    {u v : Q ⧸ H} (hu : u∈occupied H E) (hv : v∈occupied H A) :
    cosetMass H E u+cosetMass H A v≤cosetMass H (sumset E A) (u+v) := by
  have hout : ((u.out+v.out : Q) : Q ⧸ H)=u+v := by
    change QuotientAddGroup.mk' H (u.out+v.out)=u+v
    rw [map_add]
    exact congrArg₂ (·+·) (Quotient.out_eq' u) (Quotient.out_eq' v)
  rw [cosetMass_eq_slice H (sumset E A) hout]
  obtain ⟨g,x,hx⟩ := occupied_slice_nonempty H E hu
  obtain ⟨h,y,hy⟩ := occupied_slice_nonempty H A hv
  apply bounded_growth (slice H E u.out) (slice H A v.out)
    (slice H (sumset E A) (u.out+v.out))
    (fun k => (hEc _).isClosed.measurableSet)
    (fun k => (hAc _).isClosed.measurableSet)
  · intro k
    exact (isCompact_iUnion (fun j => (hEc j).add (hAc (_-j)))).isClosed.measurableSet
  · intro k
    exact hE _
  · intro k
    exact hA _
  · intro k t ht
    obtain ⟨j,p,hp,q,hq,rfl⟩ := Set.mem_iUnion.mp ht
    have hb := hE _ hp
    have hc := hA _ hq
    constructor <;> linarith [hb.1,hb.2,hc.1,hc.2]
  · exact hx
  · exact hy
  · intro i j z w hz hw
    refine Set.mem_iUnion.mpr ⟨u.out+(i:Q),z,hz,w,?_,rfl⟩
    have he : u.out+v.out+((i+j:H):Q)-(u.out+(i:Q))=v.out+(j:Q) := by
      simp only [AddSubgroup.coe_add]
      abel
    simpa only [he,slice] using hw

/-- Every occupied input coset loses at most the same total physical hole
budget. This counts each source's missing mass only once. -/
theorem cosetMass_ge_total_holes (H : AddSubgroup Q) [Fintype H] [Fintype (Q ⧸ H)]
    (E : Q → Set ℝ) {L : ℝ} (hL : 0≤L) (hE : ∀ q,E q⊆Icc 0 L)
    {u : Q ⧸ H} (hu : u∈occupied H E) :
    L-holeSum H E L≤cosetMass H E u := by
  have hh : hole H E L u≤holeSum H E L :=
    Finset.single_le_sum (fun s _ => sub_nonneg.mpr (cosetMass_le H E hL hE s)) hu
  change L-cosetMass H E u≤holeSum H E L at hh
  linarith

end CoreJia.MixedCosetGrowth

#print axioms CoreJia.MixedCosetGrowth.cosetMass_eq_slice
#print axioms CoreJia.MixedCosetGrowth.occupied_slice_nonempty
#print axioms CoreJia.MixedCosetGrowth.circleOrbit_slice
#print axioms CoreJia.MixedCosetGrowth.coset_receiver_gain_of_full
#print axioms CoreJia.MixedCosetGrowth.coset_sum_growth
#print axioms CoreJia.MixedCosetGrowth.cosetMass_ge_total_holes
