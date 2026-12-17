module

public import Erdos361.Layered.Interface.HalfCarrier

@[expose] public section





/-! Endpoint gain for arbitrary finite physical width. Adjacent tiles share
the corresponding actual source tile. A finite union calculation counts
each source copy while retaining one copy of the folded receiver. No wide
sum is incorrectly treated as a one-strip input; zero-time atoms are removed
only in the already proved measure identity, never from the actual sets. -/
noncomputable section
open Set MeasureTheory
open scoped Pointwise BigOperators
namespace CoreJia.GeneralEndpointLift
open HalfEndpointLift HalfActualBridge HalfEndpointSums RealFiniteGrowth
open Erdos361.W0RootOrbit Erdos361.W0AnchorProjection
variable {Q : Type*} [Fintype Q] [AddCommGroup Q]

def foldTiles (P : Q → Set ℝ) (L : ℝ) (σ : Q) : ℕ → Q → Set ℝ
  | 0 => fun _ => ∅
  | n+1 => fun q => foldTiles P L σ n q ∪ tile P L σ n q

omit [Fintype Q] in
theorem mem_foldTiles (P : Q → Set ℝ) (L : ℝ) (σ : Q) (n : ℕ)
    (q : Q) (x : ℝ) :
    x ∈ foldTiles P L σ n q ↔ ∃ i < n, x ∈ tile P L σ i q := by
  induction n with
  | zero => simp [foldTiles]
  | succ n ih =>
    simp only [foldTiles,mem_union,ih]
    constructor
    · rintro (⟨i,hi,hx⟩ | hx)
      · exact ⟨i,Nat.lt_succ_of_lt hi,hx⟩
      · exact ⟨n,Nat.lt_succ_self _,hx⟩
    · rintro ⟨i,hi,hx⟩
      rcases (show i<n ∨ i=n by omega) with hi | rfl
      · exact Or.inl ⟨i,hi,hx⟩
      · exact Or.inr hx

omit [Fintype Q] in
theorem tile_measurable (P : Q → Set ℝ) (L : ℝ) (σ : Q) (i : ℕ)
    (hPm : ∀ q, MeasurableSet (P q)) (q : Q) :
    MeasurableSet (tile P L σ i q) :=
  ((hPm _).preimage (measurable_id.add_const _)).inter measurableSet_Ioc

omit [Fintype Q] in
theorem fold_measurable (P : Q → Set ℝ) (L : ℝ) (σ : Q)
    (hPm : ∀ q, MeasurableSet (P q)) (n : ℕ) (q : Q) :
    MeasurableSet (foldTiles P L σ n q) := by
  induction n with
  | zero => exact MeasurableSet.empty
  | succ n ih => exact ih.union (tile_measurable P L σ n hPm q)

omit [Fintype Q] in
theorem fold_subset (P : Q → Set ℝ) (L : ℝ) (σ : Q) (n : ℕ) (q : Q) :
    foldTiles P L σ n q ⊆ Icc 0 L := by
  intro x hx
  obtain ⟨i,hi,hxi⟩ := (mem_foldTiles P L σ n q x).mp hx
  exact ⟨hxi.2.1.le,hxi.2.2⟩

/-- Physical tile masses telescope for every finite width. -/
theorem sum_tile_rawMass (P : Q → Set ℝ) (L : ℝ) (σ : Q)
    (hPm : ∀ q, MeasurableSet (P q)) (hL : 0 ≤ L) (n : ℕ) :
    (∑ i ∈ Finset.range n, rawMass (tile P L σ i)) =
      rawMass (fun q => P q ∩ Ioc 0 ((n : ℝ)*L)) := by
  induction n with
  | zero => simp [rawMass]
  | succ n ih =>
    rw [Finset.sum_range_succ,ih,tile_rawMass]
    have hn0 : (0 : ℝ) ≤ (n : ℝ)*L := mul_nonneg (Nat.cast_nonneg _) hL
    have hnn : (n : ℝ)*L ≤ ((n : ℝ)+1)*L := by linarith
    have h := cut_rawMass_add P hPm hn0 hnn
    simpa only [Nat.cast_add,Nat.cast_one] using h.symm

theorem sum_tile_rawMass_eq (P : Q → Set ℝ) (L : ℝ) (σ : Q)
    (hPm : ∀ q, MeasurableSet (P q)) (hL : 0 ≤ L) (n : ℕ)
    (hP : ∀ q, P q ⊆ Icc 0 ((n : ℝ)*L)) :
    (∑ i ∈ Finset.range n, rawMass (tile P L σ i)) = rawMass P := by
  rw [sum_tile_rawMass P L σ hPm hL n,← rawMass_positive_cut P hP]

/-- One source tile lies in each of two successive receiver tiles. -/
theorem adjacent_core_bound (P S : Q → Set ℝ) (L : ℝ) (σ : Q)
    (hPm : ∀ q, MeasurableSet (P q))
    (hbase : ∀ q, S q ⊆ P q)
    (hshift : ∀ q x, x ∈ S q → x+L ∈ P (q+σ)) (n : ℕ) :
    rawMass (foldTiles P L σ (n+1))+
        (∑ i ∈ Finset.range n, rawMass (tile S L σ i)) ≤
      ∑ i ∈ Finset.range (n+1), rawMass (tile P L σ i) := by
  induction n with
  | zero => simp [foldTiles]
  | succ n ih =>
    have hcore₀ (q : Q) : tile S L σ n q ⊆ foldTiles P L σ (n+1) q := by
      intro x hx
      apply (mem_foldTiles P L σ (n+1) q x).mpr
      exact ⟨n,Nat.lt_succ_self _,hbase _ hx.1,hx.2⟩
    have hcore₁ (q : Q) : tile S L σ n q ⊆ tile P L σ (n+1) q := by
      intro x hx
      refine ⟨?_,hx.2⟩
      have h := hshift _ _ hx.1
      simpa only [Set.mem_preimage,Nat.cast_add,Nat.cast_one,add_mul,one_mul,add_nsmul,one_nsmul,
        add_assoc] using h
    have hh := common_core_union (foldTiles P L σ (n+1)) (tile P L σ (n+1))
      (tile S L σ n) (tile_measurable P L σ (n+1) hPm)
      (fold_subset P L σ (n+1)) (fun _ _ hx => ⟨hx.2.1.le,hx.2.2⟩) hcore₀ hcore₁
    change rawMass (foldTiles P L σ (n+1+1))+rawMass (tile S L σ n) ≤
      rawMass (foldTiles P L σ (n+1))+rawMass (tile P L σ (n+1)) at hh
    rw [Finset.sum_range_succ,Finset.sum_range_succ]
    linarith

private theorem exists_tile_index (L : ℝ) (n : ℕ) {x : ℝ}
    (hx : 0 < x) (hxn : x ≤ (n : ℝ)*L) :
    ∃ i < n, (i : ℝ)*L < x ∧ x ≤ ((i : ℝ)+1)*L := by
  induction n with
  | zero => norm_num at hxn; linarith
  | succ n ih =>
    by_cases h : x ≤ (n : ℝ)*L
    · obtain ⟨i,hi,hlo,hhi⟩ := ih h
      exact ⟨i,Nat.lt_succ_of_lt hi,hlo,hhi⟩
    · refine ⟨n,Nat.lt_succ_self _,lt_of_not_ge h,?_⟩
      simpa only [Nat.cast_add,Nat.cast_one] using hxn

/-- General-width endpoint lift. n is the genuine finite root order cover;
N is the independent physical width and may be larger than n. -/
theorem receiver_gain {T L : ℝ} [Fact (0 < T)] (σ : Q) {n : ℕ}
    (hn : 0 < n) (hnT : (n : ℝ)*L=T) (hnσ : n • σ=0) (hL : 0 < L)
    (P S : Q → Set ℝ) (hPm : ∀ q, MeasurableSet (P q))
    (hSm : ∀ q, MeasurableSet (S q)) (N : ℕ)
    (hP : ∀ q, P q ⊆ Icc 0 (((N+1 : ℕ) : ℝ)*L))
    (hS : ∀ q, S q ⊆ Icc 0 ((N : ℝ)*L))
    (hbase : ∀ q, S q ⊆ P q)
    (hshift : ∀ q x, x ∈ S q → x+L ∈ P (q+σ)) :
    quotientMass T P L σ n+mass S ≤ mass P := by
  let B : Q → Set ℝ := foldTiles P L σ (N+1)
  have hb := adjacent_core_bound P S L σ hPm hbase hshift N
  rw [sum_tile_rawMass_eq S L σ hSm hL.le N hS,
    sum_tile_rawMass_eq P L σ hPm hL.le (N+1) hP] at hb
  have hbn : mass B+mass S ≤ mass P := by
    unfold mass
    rw [← add_div]
    exact div_le_div_of_nonneg_right hb (Nat.cast_nonneg _)
  have hcover : ∀ q x, x ∈ P q → 0 < x →
      ∃ y r, y ∈ B r ∧ project L σ (y,r)=project L σ (x,q) := by
    intro q x hx hx0
    obtain ⟨i,hi,hlo,hhi⟩ := exists_tile_index L (N+1) hx0 (hP q hx).2
    refine ⟨x-(i : ℝ)*L,q-i • σ,?_,projection_shift_back L σ x q i⟩
    apply (mem_foldTiles P L σ (N+1) _ _).mpr
    refine ⟨i,hi,?_,by linarith,by linarith⟩
    simpa only [Set.mem_preimage,sub_add_cancel] using hx
  have hq := carrier_mass_le_fold σ hn hnT hnσ hL P B
    (fun q x hx => (hP q hx).1) (fold_measurable P L σ hPm (N+1))
    (fold_subset P L σ (N+1)) hcover
  have hq' : quotientMass T P L σ n ≤ mass B := by
    have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have hh : (∑ q : Q, (volume (circleOrbit T P L σ n q)).toReal)/(n : ℝ) ≤ rawMass B :=
      (div_le_iff₀ hnR).mpr (by simpa only [mul_comm] using hq)
    exact div_le_div_of_nonneg_right hh (Nat.cast_nonneg (Fintype.card Q))
  linarith

theorem receiver_gain_of_full {T L : ℝ} [Fact (0 < T)] (σ : Q) {n : ℕ}
    (hn : 0 < n) (hnT : (n : ℝ)*L=T) (hnσ : n • σ=0) (hL : 0 < L)
    (P S : Q → Set ℝ) (hPm : ∀ q, MeasurableSet (P q))
    (hSm : ∀ q, MeasurableSet (S q)) (N : ℕ)
    (hP : ∀ q, P q ⊆ Icc 0 (((N+1 : ℕ) : ℝ)*L))
    (hS : ∀ q, S q ⊆ Icc 0 ((N : ℝ)*L))
    (hbase : ∀ q, S q ⊆ P q)
    (hshift : ∀ q x, x ∈ S q → x+L ∈ P (q+σ))
    (hfull : ∀ q, circleOrbit T P L σ n q=univ) :
    L+mass S ≤ mass P := by
  have h := receiver_gain σ hn hnT hnσ hL P S hPm hSm N hP hS hbase hshift
  rw [quotientMass_of_full σ hn hnT P hfull] at h
  exact h

end CoreJia.GeneralEndpointLift

#print axioms CoreJia.GeneralEndpointLift.sum_tile_rawMass
#print axioms CoreJia.GeneralEndpointLift.adjacent_core_bound
#print axioms CoreJia.GeneralEndpointLift.receiver_gain
#print axioms CoreJia.GeneralEndpointLift.receiver_gain_of_full
