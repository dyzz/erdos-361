module

public import Erdos361.Layered.Interface.HalfCarrier
public import Erdos361.Layered.Interface.MixedCosetGrowth

@[expose] public section





/-! Actual finite sums for the continuous multi-source increment. Every
source remains a family of actual sets. The aggregate width is the list
length times the common input width; no aggregate is treated as narrow.
The carrier transport is deliberately stated for nonempty lists, since
the carrier of the real origin is the finite root kernel. -/
noncomputable section
open Set MeasureTheory
open scoped Pointwise BigOperators
namespace CoreJia.MultiSourceAlgebra
open HalfCarrier HalfPeriod HalfCircleSaturation HalfCosetReflection MixedCosetGrowth

variable {Q : Type*} [AddCommGroup Q] [DecidableEq Q]

def familyAdd {α : Type*} [AddCommGroup α] (A B : Q → Set α) : Q → Set α :=
  fun q => ⋃ g, A g+B (q-g)

def sumFamilies {α : Type*} [AddCommGroup α] : List (Q → Set α) → Q → Set α
  | [] => fun q => if q=0 then {0} else ∅
  | A::As => familyAdd A (sumFamilies As)

omit [DecidableEq Q] in
theorem familyAdd_comm {α : Type*} [AddCommGroup α] (A B : Q → Set α) :
    familyAdd A B=familyAdd B A := by
  ext q x
  constructor <;> intro hx
  · obtain ⟨g,a,ha,b,hb,rfl⟩ := Set.mem_iUnion.mp hx
    refine Set.mem_iUnion.mpr ⟨q-g,b,hb,a,?_,add_comm _ _⟩
    simpa only [sub_sub_cancel] using ha
  · obtain ⟨g,a,ha,b,hb,rfl⟩ := Set.mem_iUnion.mp hx
    refine Set.mem_iUnion.mpr ⟨q-g,b,hb,a,?_,add_comm _ _⟩
    simpa only [sub_sub_cancel] using ha

theorem sumFamilies_singleton {α : Type*} [AddCommGroup α] (A : Q → Set α) :
    sumFamilies [A]=A := by
  ext q x
  constructor
  · intro hx
    obtain ⟨g,a,ha,b,hb,hx⟩ := Set.mem_iUnion.mp hx
    have hg : q-g=0 := by
      by_contra hn
      simp only [sumFamilies,hn,ite_false,Set.mem_empty_iff_false] at hb
    have hb0 : b=0 := by simpa only [sumFamilies,hg,ite_true,Set.mem_singleton_iff] using hb
    have hgq : g=q := (sub_eq_zero.mp hg).symm
    have hax : a=x := by simpa only [hb0,add_zero] using hx
    rw [← hax]
    simpa only [hgq] using ha
  · intro hx
    refine Set.mem_iUnion.mpr ⟨q,x,hx,0,?_,add_zero _⟩
    simp only [sumFamilies,sub_self,ite_true,Set.mem_singleton_iff]

theorem sumFamilies_nonempty {α : Type*} [AddCommGroup α]
    (As : List (Q → Set α)) (hne : ∀ A∈As, ∃ q,(A q).Nonempty) :
    ∃ q,(sumFamilies As q).Nonempty := by
  induction As with
  | nil => exact ⟨0,0,by simp only [sumFamilies,ite_true,Set.mem_singleton_iff]⟩
  | cons A As ih =>
    obtain ⟨g,a,ha⟩ := hne A (by simp)
    obtain ⟨h,b,hb⟩ := ih (fun B hB => hne B (by simp [hB]))
    refine ⟨g+h,a+b,Set.mem_iUnion.mpr ⟨g,a,ha,b,?_,rfl⟩⟩
    simpa only [add_sub_cancel_left] using hb

theorem sumFamilies_compact [Fintype Q] {α : Type*} [AddCommGroup α]
    [TopologicalSpace α] [ContinuousAdd α] (As : List (Q → Set α))
    (hAc : ∀ A∈As, ∀ q,IsCompact (A q)) :
    ∀ q,IsCompact (sumFamilies As q) := by
  induction As with
  | nil =>
    intro q
    dsimp only [sumFamilies]
    split <;> first | exact isCompact_singleton | exact isCompact_empty
  | cons A As ih =>
    have hA := hAc A (by simp)
    have hAs := ih (fun B hB => hAc B (by simp [hB]))
    intro q
    exact isCompact_iUnion (fun g => (hA g).add (hAs (q-g)))

theorem sumFamilies_bound (As : List (Q → Set ℝ)) {L : ℝ}
    (hA : ∀ A∈As, ∀ q,A q⊆Icc 0 L) :
    ∀ q,sumFamilies As q⊆Icc 0 ((As.length:ℝ)*L) := by
  induction As with
  | nil =>
    intro q x hx
    by_cases hq : q=0
    · have hx0 : x=0 := by simpa only [sumFamilies,hq,ite_true,Set.mem_singleton_iff] using hx
      simp only [hx0,List.length_nil,Nat.cast_zero,zero_mul,Set.mem_Icc,le_refl,and_self]
    · simp only [sumFamilies,hq,ite_false,Set.mem_empty_iff_false] at hx
  | cons A As ih =>
    have hb := ih (fun B hB => hA B (by simp [hB]))
    intro q x hx
    obtain ⟨g,a,ha,b,hb',rfl⟩ := Set.mem_iUnion.mp hx
    have h₁ := hA A (by simp) g ha
    have h₂ := hb (q-g) hb'
    simp only [List.length_cons,Nat.cast_add,Nat.cast_one]
    constructor <;> linarith [h₁.1,h₁.2,h₂.1,h₂.2]

theorem carrier_sumFamilies [Fintype Q] {T L : ℝ} [Fact (0<T)]
    (σ : Q) {n : ℕ} (hn : 0<n) (hnT : (n:ℝ)*L=T) (hnσ : n•σ=0)
    (As : List (Q → Set ℝ)) (hAs : As≠[]) :
    carrier (T:=T) (sumFamilies As) L σ n=
      sumFamilies (As.map (fun A => carrier (T:=T) A L σ n)) := by
  induction As with
  | nil => exact False.elim (hAs rfl)
  | cons A As ih =>
    cases As with
    | nil => simp only [List.map_cons,List.map_nil,sumFamilies_singleton]
    | cons B Bs =>
      change carrier (T:=T) (RealFiniteGrowth.sumset A (sumFamilies (B::Bs))) L σ n=
        Erdos361.W0CompactKneser.sumset (carrier (T:=T) A L σ n)
          (sumFamilies ((B::Bs).map (fun A => carrier (T:=T) A L σ n)))
      rw [carrier_sum A (sumFamilies (B::Bs)) σ hn hnT hnσ,ih (by simp)]

omit [DecidableEq Q] in
theorem carrier_list_mass_identity [Fintype Q] {T L : ℝ} [Fact (0<T)]
    (σ : Q) {n : ℕ} (hn : 0<n) (hnT : (n:ℝ)*L=T) (hL : 0<L)
    (As : List (Q → Set ℝ)) (hAc : ∀ A∈As, ∀ q,IsCompact (A q))
    (hA : ∀ A∈As, ∀ q,A q⊆Icc 0 L) :
    L*(As.map (fun A => Erdos361.W0CompactKneser.mass (carrier (T:=T) A L σ n))).sum=
      (Fintype.card Q:ℝ)*(As.map RealFiniteGrowth.mass).sum := by
  induction As with
  | nil => simp
  | cons A As ih =>
    have h₀ := source_mass_identity (T:=T) A σ hn hnT hL
      (fun q => (hAc A (by simp) q).isClosed.measurableSet) (hA A (by simp))
    have h₁ := ih (fun B hB => hAc B (by simp [hB])) (fun B hB => hA B (by simp [hB]))
    simp only [List.map_cons,List.sum_cons]
    nlinarith

theorem support_sumFamilies [Fintype Q] (Cs : List (Q → Set UnitAddCircle)) :
    support (sumFamilies Cs)=(Cs.map support).foldr (·+·) {0} := by
  induction Cs with
  | nil =>
    ext q
    simp only [List.map_nil,List.foldr_nil,Finset.mem_singleton,mem_support]
    by_cases hq : q=0 <;> simp [sumFamilies,hq]
  | cons C Cs ih =>
    change support (Erdos361.W0CompactKneser.sumset C (sumFamilies Cs))=
      support C+(Cs.map support).foldr (·+·) {0}
    rw [support_sum,ih]

/-- A strict deficit against all original sources forces every entire
output fibre to be full or empty. Saturation already reached at an earlier
partial sum persists through the remaining actual additions. -/
theorem circle_deficit_saturated [Fintype Q] (Cs : List (Q → Set UnitAddCircle))
    (hCc : ∀ C∈Cs, ∀ q,IsCompact (C q))
    (hdef : Erdos361.W0CompactKneser.mass (sumFamilies Cs)<
      (Cs.map Erdos361.W0CompactKneser.mass).sum) :
    ∀ q,sumFamilies Cs q=univ ∨ sumFamilies Cs q=∅ := by
  induction Cs with
  | nil =>
    have hnonneg : 0≤Erdos361.W0CompactKneser.mass (sumFamilies ([] : List (Q → Set UnitAddCircle))) :=
      Finset.sum_nonneg (fun _ _ => ENNReal.toReal_nonneg)
    simp only [List.map_nil,List.sum_nil] at hdef
    exact False.elim (not_lt_of_ge hnonneg hdef)
  | cons C Cs ih =>
    have hC := hCc C (by simp)
    have hCs : ∀ D∈Cs, ∀ q,IsCompact (D q) := fun D hD => hCc D (by simp [hD])
    by_cases ht : Erdos361.W0CompactKneser.mass (sumFamilies Cs)<
        (Cs.map Erdos361.W0CompactKneser.mass).sum
    · have hsat := ih hCs ht
      intro q
      change familyAdd C (sumFamilies Cs) q=univ ∨ familyAdd C (sumFamilies Cs) q=∅
      rw [familyAdd_comm]
      change Erdos361.W0CompactKneser.sumset (sumFamilies Cs) C q=univ ∨
        Erdos361.W0CompactKneser.sumset (sumFamilies Cs) C q=∅
      rw [sumset_eq_of_saturated (sumFamilies Cs) C hsat]
      split <;> simp
    · have hbinary : Erdos361.W0CompactKneser.mass
          (Erdos361.W0CompactKneser.sumset C (sumFamilies Cs))<
          Erdos361.W0CompactKneser.mass C+Erdos361.W0CompactKneser.mass (sumFamilies Cs) := by
        change Erdos361.W0CompactKneser.mass
          (Erdos361.W0CompactKneser.sumset C (sumFamilies Cs))<
          Erdos361.W0CompactKneser.mass C+(Cs.map Erdos361.W0CompactKneser.mass).sum at hdef
        linarith [le_of_not_gt ht]
      intro q
      change Erdos361.W0CompactKneser.sumset C (sumFamilies Cs) q=univ ∨
        Erdos361.W0CompactKneser.sumset C (sumFamilies Cs) q=∅
      rw [sumset_eq_of_deficit C (sumFamilies Cs)
        (fun q => (hC q).isClosed.measurableSet)
        (fun q => (sumFamilies_compact Cs hCs q).isClosed.measurableSet) hbinary]
      split <;> simp

theorem saturated_eq_support [Fintype Q] (C : Q → Set UnitAddCircle)
    (hsat : ∀ q,C q=univ ∨ C q=∅) (q : Q) :
    C q=if q∈support C then univ else ∅ := by
  split_ifs with hq
  · rcases hsat q with hfull | hempty
    · exact hfull
    · exact False.elim (((mem_support C q).mp hq).ne_empty hempty)
  · exact Set.not_nonempty_iff_eq_empty.mp (fun h => hq ((mem_support C q).mpr h))


omit [DecidableEq Q] in
theorem mem_occupied (H : AddSubgroup Q) [Fintype (Q ⧸ H)] (A : Q → Set ℝ) (s : Q ⧸ H) :
    s∈occupied H A ↔ ∃ (g : Q) (t : ℝ), (g : Q ⧸ H)=s ∧ t∈A g := by
  classical
  simp only [occupied,Finset.mem_filter,Finset.mem_univ,true_and]

omit [DecidableEq Q] in
theorem occupied_sum [Fintype Q] (H : AddSubgroup Q) [Fintype (Q ⧸ H)] [DecidableEq (Q ⧸ H)]
    (A B : Q → Set ℝ) :
    occupied H (RealFiniteGrowth.sumset A B)=occupied H A+occupied H B := by
  classical
  ext s
  constructor
  · intro hs
    obtain ⟨g,x,hg,hx⟩ := (mem_occupied H _ _).mp hs
    obtain ⟨i,a,ha,b,hb,rfl⟩ := Set.mem_iUnion.mp hx
    refine Finset.mem_add.mpr ⟨(i : Q ⧸ H),?_,(g-i : Q ⧸ H),?_,?_⟩
    · exact (mem_occupied H _ _).mpr ⟨i,a,rfl,ha⟩
    · exact (mem_occupied H _ _).mpr ⟨g-i,b,rfl,hb⟩
    · change QuotientAddGroup.mk' H i+QuotientAddGroup.mk' H (g-i)=s
      rw [← map_add,add_sub_cancel]
      exact hg
  · intro hs
    obtain ⟨u,hu,v,hv,rfl⟩ := Finset.mem_add.mp hs
    obtain ⟨g,a,hg,ha⟩ := (mem_occupied H _ _).mp hu
    obtain ⟨h,b,hh,hb⟩ := (mem_occupied H _ _).mp hv
    refine (mem_occupied H _ _).mpr ⟨g+h,a+b,?_,?_⟩
    · change QuotientAddGroup.mk' H (g+h)=u+v
      change QuotientAddGroup.mk' H g=u at hg
      change QuotientAddGroup.mk' H h=v at hh
      rw [map_add,hg,hh]
    · exact Set.mem_iUnion.mpr ⟨g,a,ha,b,by simpa only [add_sub_cancel_left] using hb,rfl⟩

/-- Real noncompact growth inside the original occupied cosets, iterated
over the actual sources. Their individual hole budgets retain width L;
only the NC container grows with the list length. -/
theorem coset_sum_lower [Fintype Q] (H : AddSubgroup Q) [Fintype H]
    [Fintype (Q ⧸ H)] (As : List (Q → Set ℝ)) {L : ℝ} (hL : 0≤L)
    (hAc : ∀ A∈As, ∀ q,IsCompact (A q))
    (hA : ∀ A∈As, ∀ q,A q⊆Icc 0 L)
    {s : Q ⧸ H} (hs : s∈occupied H (sumFamilies As)) :
    (As.map (fun A => L-holeSum H A L)).sum≤cosetMass H (sumFamilies As) s := by
  classical
  induction As generalizing s with
  | nil =>
    simp only [List.map_nil,List.sum_nil]
    exact div_nonneg (Finset.sum_nonneg (fun _ _ => ENNReal.toReal_nonneg)) (Nat.cast_nonneg _)
  | cons A As ih =>
    have hAc₀ := hAc A (by simp)
    have hAc₁ : ∀ B∈As, ∀ q,IsCompact (B q) := fun B hB => hAc B (by simp [hB])
    have hA₀ := hA A (by simp)
    have hA₁ : ∀ B∈As, ∀ q,B q⊆Icc 0 L := fun B hB => hA B (by simp [hB])
    change s∈occupied H (RealFiniteGrowth.sumset A (sumFamilies As)) at hs
    rw [occupied_sum] at hs
    obtain ⟨u,hu,v,hv,rfl⟩ := Finset.mem_add.mp hs
    have hi := ih hAc₁ hA₁ hv
    have hfirst := cosetMass_ge_total_holes H A hL hA₀ hu
    have hb := sumFamilies_bound As hA₁
    have hnL : 0≤(As.length:ℝ)*L := mul_nonneg (Nat.cast_nonneg _) hL
    have hleft : ∀ q,A q⊆Icc 0 (L+(As.length:ℝ)*L) := by
      intro q x hx
      exact ⟨(hA₀ q hx).1,by linarith [(hA₀ q hx).2]⟩
    have hright : ∀ q,sumFamilies As q⊆Icc 0 (L+(As.length:ℝ)*L) := by
      intro q x hx
      exact ⟨(hb q hx).1,by linarith [(hb q hx).2]⟩
    have hNC := coset_sum_growth H A (sumFamilies As) hAc₀
      (sumFamilies_compact As hAc₁) hleft hright hu hv
    change L-holeSum H A L+(As.map (fun A => L-holeSum H A L)).sum≤
      cosetMass H (RealFiniteGrowth.sumset A (sumFamilies As)) (u+v)
    linarith

omit [DecidableEq Q] in
theorem holes_list_identity [Fintype Q] (H : AddSubgroup Q) [Fintype H]
    [Fintype (Q ⧸ H)] (As : List (Q → Set ℝ)) (L : ℝ) :
    (As.map (fun A => L-holeSum H A L)).sum=
      (As.length:ℝ)*L-(As.map (fun A => ((occupied H A).card:ℝ))).sum*L+
        (Fintype.card (Q ⧸ H):ℝ)*(As.map RealFiniteGrowth.mass).sum := by
  induction As with
  | nil => simp
  | cons A As ih =>
    have h := total_holes H A L
    change holeSum H A L=_ at h
    simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.cast_add,Nat.cast_one]
    rw [h,ih]
    ring

end CoreJia.MultiSourceAlgebra

#print axioms CoreJia.MultiSourceAlgebra.sumFamilies_nonempty
#print axioms CoreJia.MultiSourceAlgebra.sumFamilies_compact
#print axioms CoreJia.MultiSourceAlgebra.sumFamilies_bound
#print axioms CoreJia.MultiSourceAlgebra.carrier_sumFamilies
#print axioms CoreJia.MultiSourceAlgebra.carrier_list_mass_identity
#print axioms CoreJia.MultiSourceAlgebra.support_sumFamilies
#print axioms CoreJia.MultiSourceAlgebra.circle_deficit_saturated
#print axioms CoreJia.MultiSourceAlgebra.occupied_sum
#print axioms CoreJia.MultiSourceAlgebra.coset_sum_lower
#print axioms CoreJia.MultiSourceAlgebra.holes_list_identity
