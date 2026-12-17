module

public import Erdos361.Layered.Interface.RealReflection
public import Erdos361.Layered.Interface.HalfActualBridge
public import Erdos361.Layered.Interface.HalfPeriod
public import Mathlib.GroupTheory.QuotientGroup.Finite
public import Mathlib.GroupTheory.Coset.Card

@[expose] public section





/-! Actual finite-coset reflection with the original physical labels.
Coset masses use the subgroup denominator explicitly; their sum is related
exactly to the mass in the ambient group. -/
noncomputable section
open Set MeasureTheory
open scoped Pointwise BigOperators
namespace CoreJia.HalfCosetReflection
open CoreJia.RealFiniteGrowth CoreJia.RealReflection
open Erdos361.W0RootOrbit
variable {Q : Type*} [AddCommGroup Q]

/-- An actual coset family, indexed by every element of the subgroup. -/
def slice (H : AddSubgroup Q) (E : Q → Set ℝ) (a : Q) : H → Set ℝ :=
  fun k => E (a+(k:Q))

/-- Physical mass in one actual coset, normalized by the subgroup size. -/
def cosetMass (H : AddSubgroup Q) [Fintype H] (E : Q → Set ℝ) (s : Q ⧸ H) : ℝ :=
  mass (slice H E s.out)

/-- Hole in one physical coset window. -/
def hole (H : AddSubgroup Q) [Fintype H] (E : Q → Set ℝ) (h : ℝ) (s : Q ⧸ H) : ℝ :=
  h-cosetMass H E s

/-- Actual occupied cosets include zero-measure fibres and isolated points. -/
def occupied (H : AddSubgroup Q) [Fintype (Q ⧸ H)] (E : Q → Set ℝ) : Finset (Q ⧸ H) := by
  classical
  exact Finset.univ.filter (fun s => ∃ (g : Q) (t : ℝ), (g : Q ⧸ H) = s ∧ t ∈ E g)

/-- Total hole budget over all actual occupied cosets. -/
def holeSum (H : AddSubgroup Q) [Fintype H] [Fintype (Q ⧸ H)]
    (E : Q → Set ℝ) (h : ℝ) : ℝ :=
  ∑ s ∈ occupied H E, hole H E h s





/-- Translation coordinates for the quotient: every physical label occurs
exactly once as an actual representative plus a subgroup element. -/
def coordinates (H : AddSubgroup Q) : (Q ⧸ H) × H ≃ Q := by
  classical
  let f : (Q ⧸ H) × H → Q := fun z => z.1.out+(z.2:Q)
  have hp (s : Q ⧸ H) (k : H) : QuotientAddGroup.mk' H (f (s,k)) = s := by
    change QuotientAddGroup.mk' H (s.out+(k:Q)) = s
    have hk : QuotientAddGroup.mk' H (k:Q) = 0 := (QuotientAddGroup.eq_zero_iff _).mpr k.property
    rw [map_add, hk, add_zero]
    exact Quotient.out_eq' s
  apply Equiv.ofBijective f
  constructor
  · rintro ⟨s,k⟩ ⟨t,l⟩ he
    have hst : s=t := by
      rw [← hp s k, ← hp t l, he]
    subst t
    have hkl : k=l := Subtype.ext (add_left_cancel he)
    exact Prod.ext rfl hkl
  · intro g
    have hm : g-(g : Q ⧸ H).out ∈ H :=
      QuotientAddGroup.eq_iff_sub_mem.mp (Quotient.out_eq' (g : Q ⧸ H)).symm
    refine ⟨((g : Q ⧸ H),⟨g-(g : Q ⧸ H).out,hm⟩),?_⟩
    dsimp [f]
    abel

private theorem coordinates_apply (H : AddSubgroup Q) (z : (Q ⧸ H) × H) :
    coordinates H z = z.1.out+(z.2:Q) := by
  rfl

/-- The ambient denominator is exactly quotient size times subgroup size. -/
theorem card_decomposition [Fintype Q] (H : AddSubgroup Q) [Fintype H] [Fintype (Q ⧸ H)] :
    Fintype.card Q = Fintype.card (Q ⧸ H) * Fintype.card H := by
  rw [← Fintype.card_prod]
  exact Fintype.card_congr (coordinates H).symm

/-- Sum of the physical coset masses in the ORIGINAL normalization. -/
theorem sum_cosetMass [Fintype Q] (H : AddSubgroup Q) [Fintype H] [Fintype (Q ⧸ H)]
    (E : Q → Set ℝ) :
    (∑ s : Q ⧸ H, cosetMass H E s) = (Fintype.card (Q ⧸ H):ℝ) * mass E := by
  have hsum : (∑ s : Q ⧸ H, ∑ k : H, (volume (E (s.out+(k:Q)))).toReal) =
      ∑ g : Q, (volume (E g)).toReal := by
    calc
      _ = ∑ z : (Q ⧸ H) × H, (volume (E (z.1.out+(z.2:Q)))).toReal :=
        (Fintype.sum_prod_type _).symm
      _ = _ := by
        simpa only [coordinates_apply] using
          (Equiv.sum_comp (coordinates H) (fun g => (volume (E g)).toReal))
  have hH : (Fintype.card H:ℝ) ≠ 0 := ne_of_gt (Nat.cast_pos.mpr Fintype.card_pos)
  have hQH : (Fintype.card (Q ⧸ H):ℝ) ≠ 0 := ne_of_gt (Nat.cast_pos.mpr Fintype.card_pos)
  unfold cosetMass mass slice
  rw [← Finset.sum_div, hsum, card_decomposition H, Nat.cast_mul]
  field_simp

/-- A missing ACTUAL coset contributes zero physical mass. -/
theorem cosetMass_zero_of_not_occupied (H : AddSubgroup Q) [Fintype H] [Fintype (Q ⧸ H)]
    (E : Q → Set ℝ) {s : Q ⧸ H} (hs : s ∉ occupied H E) : cosetMass H E s = 0 := by
  classical
  have he (k : H) : E (s.out+(k:Q)) = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro t ht
    apply hs
    simp only [occupied, Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨s.out+(k:Q),t,?_,ht⟩
    change QuotientAddGroup.mk' H (s.out+(k:Q)) = s
    rw [map_add]
    have hk : QuotientAddGroup.mk' H (k:Q) = 0 := (QuotientAddGroup.eq_zero_iff _).mpr k.property
    rw [hk, add_zero]
    exact Quotient.out_eq' s
  unfold cosetMass mass slice
  simp_rw [he]
  simp

/-- Every individual physical coset has at most one full time-window mass. -/
theorem cosetMass_le (H : AddSubgroup Q) [Fintype H] (E : Q → Set ℝ) {h : ℝ}
    (hh : 0 ≤ h) (hE : ∀ q, E q ⊆ Icc 0 h) (s : Q ⧸ H) : cosetMass H E s ≤ h := by
  have hm (k : H) : (volume (E (s.out+(k:Q)))).toReal ≤ h := by
    calc
      _ ≤ (volume (Icc (0:ℝ) h)).toReal :=
        ENNReal.toReal_mono (by simp [Real.volume_Icc]) (measure_mono (hE _))
      _ = h := by simp [Real.volume_Icc, ENNReal.toReal_ofReal hh]
  unfold cosetMass mass slice
  apply (div_le_iff₀ (Nat.cast_pos.mpr (Fintype.card_pos : 0 < Fintype.card H))).mpr
  have hs := Finset.sum_le_sum (s := Finset.univ) (fun k _ => hm k)
  simpa only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_comm] using hs

/-- Exact total hole budget over all actually occupied cosets. -/
theorem total_holes [Fintype Q] (H : AddSubgroup Q) [Fintype H] [Fintype (Q ⧸ H)]
    (E : Q → Set ℝ) (h : ℝ) :
    (∑ s ∈ (occupied H E), (h - cosetMass H E s)) =
      ((occupied H E).card:ℝ)*h - (Fintype.card (Q ⧸ H):ℝ)*mass E := by
  classical
  rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
  congr 1
  rw [← sum_cosetMass H E]
  exact Finset.sum_subset (Finset.subset_univ _) (fun s _ hs => cosetMass_zero_of_not_occupied H E hs)

/-- Root shifts in the stabilizer subgroup do not change the actual occupied
quotient cosets.  Finite null fibres are retained in both supports. -/
theorem occupied_iff_carrier [Fintype Q] (H : AddSubgroup Q) [Fintype (Q ⧸ H)]
    (E : Q → Set ℝ) (T h : ℝ) (σ : Q) {n : ℕ} (hn : 0 < n) (hσ : σ ∈ H)
    (s : Q ⧸ H) :
    s ∈ occupied H E ↔
      ∃ g : Q, (g : Q ⧸ H) = s ∧ (circleOrbit T E h σ n g).Nonempty := by
  classical
  simp only [occupied, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨g,t,hg,ht⟩
    refine ⟨g,hg,(t : AddCircle T),t,?_,rfl⟩
    refine Set.mem_iUnion.mpr ⟨0,Set.mem_iUnion.mpr ⟨Finset.mem_range.mpr hn,?_⟩⟩
    exact ⟨t,by simpa using ht,by simp⟩
  · rintro ⟨g,hg,z,x,hx,rfl⟩
    obtain ⟨j,hx⟩ := Set.mem_iUnion.mp hx
    obtain ⟨hj,y,hy,hxy⟩ := Set.mem_iUnion.mp hx
    refine ⟨g-j•σ,y,?_,hy⟩
    change QuotientAddGroup.mk' H (g-j•σ) = s
    have hs0 : QuotientAddGroup.mk' H σ = 0 := (QuotientAddGroup.eq_zero_iff _).mpr hσ
    rw [map_sub,map_nsmul,hs0,nsmul_zero,sub_zero]
    exact hg




end CoreJia.HalfCosetReflection

#print axioms CoreJia.HalfCosetReflection.card_decomposition
#print axioms CoreJia.HalfCosetReflection.sum_cosetMass
#print axioms CoreJia.HalfCosetReflection.cosetMass_zero_of_not_occupied
#print axioms CoreJia.HalfCosetReflection.cosetMass_le
#print axioms CoreJia.HalfCosetReflection.total_holes

#print axioms CoreJia.HalfCosetReflection.occupied_iff_carrier

