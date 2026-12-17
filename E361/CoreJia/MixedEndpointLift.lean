module

public import CoreJia.HalfCarrier

@[expose] public section





/-! Actual endpoint gain for a general mixed sum. This is the two-strip
measure accounting step of L3 §3, with no multiplicity-integral hypothesis. -/
noncomputable section
open Set MeasureTheory
open scoped Pointwise BigOperators
namespace CoreJia.MixedEndpointLift
open HalfEndpointLift HalfActualBridge HalfEndpointSums RealFiniteGrowth
open Erdos361.W0RootOrbit Erdos361.W0AnchorProjection
variable {Q : Type*} [Fintype Q] [AddCommGroup Q]

omit [Fintype Q] in
private theorem tile_measurable (S : Q → Set ℝ) {L : ℝ} (σ : Q) (i : ℕ)
    (hSm : ∀ q,MeasurableSet (S q)) (q : Q) : MeasurableSet (tile S L σ i q) :=
  ((hSm _).preimage (measurable_id.add_const _)).inter measurableSet_Ioc

omit [Fintype Q] in
private theorem tile_subset (S : Q → Set ℝ) (L : ℝ) (σ : Q) (i : ℕ) (q : Q) :
    tile S L σ i q ⊆ Icc 0 L := fun _ hx => ⟨hx.2.1.le,hx.2.2⟩

private theorem two_tiles_mass (S : Q → Set ℝ) (hSm : ∀ q,MeasurableSet (S q))
    {L : ℝ} (hL : 0≤L) (σ : Q) (hS : ∀ q,S q⊆Icc 0 (2*L)) :
    rawMass S=rawMass (tile S L σ 0)+rawMass (tile S L σ 1) := by
  rw [rawMass_positive_cut S hS,cut_rawMass_add S hSm hL (by linarith)]
  rw [tile_rawMass,tile_rawMass]
  norm_num

/-- A receiver containing both actual endpoint translates of a source has
one full source copy in addition to its quotient mass. -/
theorem receiver_gain {T L : ℝ} [Fact (0<T)] (σ : Q) {n : ℕ}
    (hn : 0<n) (hnT : (n:ℝ)*L=T) (hnσ : n•σ=0) (hL : 0<L)
    (S A : Q → Set ℝ) (hSm : ∀ q,MeasurableSet (S q))
    (hS : ∀ q,S q⊆Icc 0 (2*L)) (hA : ∀ q,A q⊆Icc 0 L)
    (hbase : ∀ q,A q⊆S q) (hshift : ∀ q x,x∈A q → x+L∈S (q+σ)) :
    quotientMass T S L σ n+mass A ≤ mass S := by
  let B : Q → Set ℝ := fun q => tile S L σ 0 q ∪ tile S L σ 1 q
  have hBm : ∀ q,MeasurableSet (B q) := fun q =>
    (tile_measurable S σ 0 hSm q).union (tile_measurable S σ 1 hSm q)
  have hB : ∀ q,B q⊆Icc 0 L := fun q =>
    Set.union_subset (tile_subset S L σ 0 q) (tile_subset S L σ 1 q)
  have hcore0 (q : Q) : A q∩Ioc 0 L ⊆ tile S L σ 0 q := by
    intro x hx
    exact ⟨by simpa only [Set.mem_preimage,Nat.cast_zero,zero_mul,zero_nsmul,add_zero]
      using hbase q hx.1,hx.2⟩
  have hcore1 (q : Q) : A q∩Ioc 0 L ⊆ tile S L σ 1 q := by
    intro x hx
    exact ⟨by simpa only [Set.mem_preimage,Nat.cast_one,one_mul,one_nsmul]
      using hshift q x hx.1,hx.2⟩
  have hb := common_core_union (tile S L σ 0) (tile S L σ 1)
    (fun q => A q∩Ioc 0 L) (tile_measurable S σ 1 hSm)
    (tile_subset S L σ 0) (tile_subset S L σ 1) hcore0 hcore1
  rw [← rawMass_positive_cut A hA,← two_tiles_mass S hSm hL.le σ hS] at hb
  have hbn : mass B+mass A≤mass S := by
    unfold mass
    rw [← add_div]
    exact div_le_div_of_nonneg_right hb (Nat.cast_nonneg _)
  have hcover : ∀ q x,x∈S q → 0<x →
      ∃ y r,y∈B r ∧ project L σ (y,r)=project L σ (x,q) := by
    intro q x hx hx0
    by_cases hxl : x≤L
    · refine ⟨x,q,Or.inl ?_,rfl⟩
      simpa [tile] using (show x∈S q∩Ioc 0 L from ⟨hx,hx0,hxl⟩)
    · refine ⟨x-L,q-σ,Or.inr ?_,?_⟩
      · refine ⟨?_,?_,?_⟩
        · simpa only [Set.mem_preimage,Nat.cast_one,one_mul,one_nsmul,sub_add_cancel] using hx
        · linarith
        · linarith [(hS q hx).2]
      · simpa using projection_shift_back L σ x q 1
  have hq := carrier_mass_le_fold σ hn hnT hnσ hL S B
    (fun q x hx => (hS q hx).1) hBm hB hcover
  have hq' : quotientMass T S L σ n≤mass B := by
    have hnR : (0:ℝ)<n := Nat.cast_pos.mpr hn
    have hb' : (∑ q : Q,(volume (circleOrbit T S L σ n q)).toReal)/(n:ℝ)≤rawMass B :=
      (div_le_iff₀ hnR).mpr (by simpa only [mul_comm] using hq)
    exact div_le_div_of_nonneg_right hb' (Nat.cast_nonneg (Fintype.card Q))
  linarith

/-- A full actual quotient receiver yields the full-window endpoint gain. -/
theorem receiver_gain_of_full {T L : ℝ} [Fact (0<T)] (σ : Q) {n : ℕ}
    (hn : 0<n) (hnT : (n:ℝ)*L=T) (hnσ : n•σ=0) (hL : 0<L)
    (S A : Q → Set ℝ) (hSm : ∀ q,MeasurableSet (S q))
    (hS : ∀ q,S q⊆Icc 0 (2*L)) (hA : ∀ q,A q⊆Icc 0 L)
    (hbase : ∀ q,A q⊆S q) (hshift : ∀ q x,x∈A q → x+L∈S (q+σ))
    (hfull : ∀ q,circleOrbit T S L σ n q=univ) :
    L+mass A≤mass S := by
  have hh := receiver_gain σ hn hnT hnσ hL S A hSm hS hA hbase hshift
  rw [quotientMass_of_full σ hn hnT S hfull] at hh
  exact hh

/-- The exact physical mixed sum satisfies the endpoint baseline `x+b`.
Both endpoints are actual points of E; A is allowed arbitrary compact fibres. -/
theorem mixed_gain {T L : ℝ} [Fact (0<T)] (σ : Q) {n : ℕ}
    (hn : 0<n) (hnT : (n:ℝ)*L=T) (hnσ : n•σ=0) (hL : 0<L)
    (E A : Q → Set ℝ) (hEc : ∀ q,IsCompact (E q)) (hAc : ∀ q,IsCompact (A q))
    (hE : ∀ q,E q⊆Icc 0 L) (hA : ∀ q,A q⊆Icc 0 L)
    (hzero : (0:ℝ)∈E 0) (hend : L∈E σ) :
    quotientMass T (sumset E A) L σ n+mass A≤mass (sumset E A) := by
  apply receiver_gain σ hn hnT hnσ hL (sumset E A) A
  · intro q
    exact (isCompact_iUnion (fun g => (hEc g).add (hAc (q-g)))).isClosed.measurableSet
  · intro q z hz
    obtain ⟨g,x,hx,y,hy,rfl⟩ := Set.mem_iUnion.mp hz
    have hb := hE _ hx
    have hc := hA _ hy
    constructor <;> linarith [hb.1,hb.2,hc.1,hc.2]
  · exact hA
  · intro q x hx
    exact Set.mem_iUnion.mpr ⟨0,0,hzero,x,by simpa using hx,zero_add _⟩
  · intro q x hx
    exact Set.mem_iUnion.mpr ⟨σ,L,hend,x,by simpa using hx,add_comm _ _⟩

end CoreJia.MixedEndpointLift

#print axioms CoreJia.MixedEndpointLift.receiver_gain
#print axioms CoreJia.MixedEndpointLift.receiver_gain_of_full
#print axioms CoreJia.MixedEndpointLift.mixed_gain
