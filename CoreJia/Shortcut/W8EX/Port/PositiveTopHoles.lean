module
-- W8EX port: verbatim copy of `CoreJia.PositiveTopHoles` (port436), module/namespace renamed (tools/port.py).
public import CoreJia.MultiSourceGrowth
public import Shortcut.W8EX.Port.SmallHingeIteration
public import Shortcut.W8EX.Port.SafeIdealOrdinary

@[expose] public section

namespace CoreJia
end CoreJia
-- cj_merge: transitive imports that the original version of a replaced module brought

@[expose] public section


/-! Actual finite half-hole budget for the positive-TOP consumer. One mesh
point beyond time one controls the original bottom holes on [0,1]; one
mixed word of the same length is reflected against that same bottom prefix.
There is no total-hole integral, infinite sum, or closure assumption on J. -/
noncomputable section
open Set MeasureTheory
open scoped Pointwise BigOperators
namespace Shortcut.W8EX.CoreJia.PositiveTopHoles
open _root_.CoreJia
open Model Erdos361.Final Erdos361.W0Contract Erdos361.W0Foundations
open RealFiniteGrowth RealReflection MultiSourceAlgebra MultiSourceGrowth
open SmallHingeIteration SmallHoleBudget MiddlePrefix DenseWordBudget

variable {Q : Type*} [Fintype Q] [AddCommGroup Q] [DecidableEq Q]

def mixedFamily (E A : Q → Set ℝ) (k : ℕ) : Q → Set ℝ :=
  sumFamilies (List.replicate k E++[A])

/-- All finite mixed defects follow from the fully proved continuous MG.
The starting source is actual and nonempty, even when its mass is zero. -/
theorem mixed_deficit {ρ : ℝ} (hρ : 0<ρ) (E A : Q → Set ℝ)
    (hEc : ∀ q,IsCompact (E q)) (hAc : ∀ q,IsCompact (A q))
    (hE : ∀ q,E q⊆Icc 0 ρ) (hA : ∀ q,A q⊆Icc 0 ρ)
    (hzero : (0:ℝ)∈E 0) {σ : Q} (hend : ρ∈E σ)
    (hgen : AddSubgroup.closure {q | (E q).Nonempty}=⊤)
    (hAne : ∃ q,(A q).Nonempty) (k : ℕ) :
    mass A+(k:ℝ)*ρ-mass (mixedFamily E A k)≤finiteHoleSum (ρ-mass A) (mass E) k := by
  induction k with
  | zero =>
    simp only [mixedFamily,List.replicate_zero,List.nil_append,sumFamilies_singleton,
      Nat.cast_zero,zero_mul,add_zero,sub_self,finiteHoleSum,Finset.range_zero,Finset.sum_empty]
    exact le_refl 0
  | succ k ih =>
    have hg := mixed_repeated_increment hρ E A hEc hAc hE hA hzero hend hgen hAne k
    change mass (mixedFamily E A k)+min ρ (mass A+((k+1:ℕ):ℝ)*mass E)≤
      mass (mixedFamily E A (k+1)) at hg
    have hf : finiteHoleSum (ρ-mass A) (mass E) (k+1)=
        finiteHoleSum (ρ-mass A) (mass E) k+max 0 ((ρ-mass A)-((k:ℝ)+1)*mass E) := by
      simp only [finiteHoleSum,Finset.sum_range_succ]
    rw [hf]
    simp only [Nat.cast_add,Nat.cast_one] at hg ⊢
    have hcap : ρ-min ρ (mass A+((k:ℝ)+1)*mass E)=
        max 0 ((ρ-mass A)-((k:ℝ)+1)*mass E) := by
      by_cases h : ρ≤mass A+((k:ℝ)+1)*mass E
      · rw [min_eq_left h,max_eq_left (by linarith)]
        ring
      · rw [min_eq_right (le_of_not_ge h),max_eq_right (by linarith)]
        ring
    nlinarith only [ih,hg,hcap]

omit [AddCommGroup Q] [DecidableEq Q] in
theorem mass_eq_prefix (A : Q → Set ℝ) {d : ℝ} (hA : ∀ q,A q⊆Icc 0 d) :
    mass A=prefixMass A d := by
  unfold mass prefixMass intervalMass
  congr 1
  apply Finset.sum_congr rfl
  intro q _
  rw [Set.inter_eq_left.mpr (hA q)]

variable {q ℓ : ℕ} [NeZero q]

/-- Every actual mixed word stays inside the same original safe ideal. -/
theorem mixed_prefix_safe (X : Model q ℓ) (A : ZMod q → Set ℝ)
    (hA : ∀ g,A g⊆X.w8ex_safeIdeal g) (k : ℕ) :
    ∀ g,mixedFamily (prefixSource X 0) A k g⊆X.w8ex_safeIdeal g := by
  induction k with
  | zero =>
    simpa only [mixedFamily,List.replicate_zero,List.nil_append,sumFamilies_singleton] using hA
  | succ k ih =>
    intro g z hz
    simp only [mixedFamily,List.replicate_succ,List.cons_append,sumFamilies] at hz
    obtain ⟨h,s,hs,t,ht,rfl⟩ := Set.mem_iUnion.mp hz
    have hj := safeIdeal_add_bottom X (ih (g-h) ht) hs.1
    have hl : (g-h)+h=g := sub_add_cancel _ _
    simpa only [hl,add_comm t s] using hj

/-- An actual safe source in [0,D], D≥1, reflects against the unchanged
bottom prefix [0,1]. Both sets share one finite reflected container. -/
theorem safe_receiver_bound (X : Model q ℓ) (A : ZMod q → Set ℝ)
    (hAc : ∀ g,IsCompact (A g)) (hAsafe : ∀ g,A g⊆X.w8ex_safeIdeal g)
    {D : ℝ} (hD : 1≤D) (hA : ∀ g,A g⊆Icc 0 D) :
    mass A+prefixMass (X.layers 0) 1≤D := by
  let B : ZMod q → Set ℝ := fun g => X.layers 0 g∩Icc 0 1
  by_contra hn
  have hh : (1:ℝ)∈sumset B A X.eta := by
    apply reflection_of_mass_gt B A
      (fun g => (X.valid.closed 0 (Nat.zero_le _) g).measurableSet.inter measurableSet_Icc)
      (fun g => (hAc g).isClosed.measurableSet)
      (L:=1-D) (R:=1) (by linarith)
    · intro g t ht
      exact ⟨by linarith [ht.2.1],ht.2.2⟩
    · intro g t ht
      have hb := hA (X.eta-g) ht
      constructor <;> linarith [hb.1,hb.2]
    · change 1-(1-D)<prefixMass (X.layers 0) 1+mass A
      linarith
  obtain ⟨g,s,hs,t,ht,hst⟩ := Set.mem_iUnion.mp hh
  have hj := safeIdeal_add_bottom X (hAsafe (X.eta-g) ht) hs.1
  have hl : (X.eta-g)+g=X.eta := sub_add_cancel _ _
  exact target_not_mem_safeIdeal X (by simpa only [hl,add_comm t s,hst] using hj)

/-- A single original compact safe source gives the exact finite LEV(8)
budget. Both hole sums have one finite index N; all numerical estimates
may be applied afterwards without an integrability or limit assumption. -/
theorem compact_safe_budget (X : Model q ℓ) (hM : 0<X.bottomMass)
    (hgen : AddSubgroup.closure {g | (prefixSource X 0 g).Nonempty}=⊤)
    (A : ZMod q → Set ℝ) (hAc : ∀ g,IsCompact (A g))
    (hA : ∀ g,A g⊆X.w8ex_safeIdeal g∩Icc 0 X.d)
    (hAne : ∃ g,(A g).Nonempty) :
    ∃ N : ℕ, 1≤X.d-mass A+finiteHoleSum X.d X.bottomMass N+
      finiteHoleSum (X.d-mass A) X.bottomMass N := by
  obtain ⟨ρ,σ,hρ0,hρd,hend,hmax⟩ := prefix_maximum X
  have hMρ : X.bottomMass≤ρ := by
    have hb := mass_le_original_prefix X (prefixSource X 0) (D:=ρ) (by
      intro g t ht
      exact ⟨ht.1,hmax g ht⟩)
    exact hb.trans (prefixMass_le _ hρ0)
  have hρ : 0<ρ := hM.trans_le hMρ
  have hEc := prefix_compact X (Nat.zero_le _)
  have hAρ : ∀ g,A g⊆Icc 0 ρ := by
    intro g t ht
    exact hmax g ⟨(hA g ht).1.1,(hA g ht).2⟩
  let N : ℕ := ⌈1/ρ⌉₊
  have hcover : 1≤(N:ℝ)*ρ := (div_le_iff₀ hρ).mp (Nat.le_ceil (1/ρ))
  have hinc (k : ℕ) (_hk : 1≤k) :
      mass (repeatFamily (prefixSource X 0) k)+min ρ (((k+1:ℕ):ℝ)*X.bottomMass)≤
        mass (repeatFamily (prefixSource X 0) (k+1)) :=
    repeated_increment hρ (prefixSource X 0) hEc hmax (prefix_origin X) hend hgen k
  have hmesh := mesh_hole_bound_of_increment X hρd hmax hinc N
  have hlip := prefixMass_lipschitz (X.layers 0) hcover
  have hbottom : 1-prefixMass (X.layers 0) 1≤finiteHoleSum X.d X.bottomMass N := by linarith
  have hwordc : ∀ g,IsCompact (mixedFamily (prefixSource X 0) A N g) := by
    apply sumFamilies_compact
    intro B hB
    rcases List.mem_append.mp hB with hB | hB
    · obtain ⟨_,rfl⟩ := List.mem_replicate.mp hB
      exact hEc
    · have he := List.mem_singleton.mp hB
      subst B
      exact hAc
  have hwordb : ∀ g,mixedFamily (prefixSource X 0) A N g⊆Icc 0 (X.d+(N:ℝ)*ρ) := by
    have hb := sumFamilies_bound (List.replicate N (prefixSource X 0)++[A]) (L:=ρ) (by
      intro B hB
      rcases List.mem_append.mp hB with hB | hB
      · obtain ⟨_,rfl⟩ := List.mem_replicate.mp hB
        exact hmax
      · have he := List.mem_singleton.mp hB
        subst B
        exact hAρ)
    simp only [List.length_append,List.length_replicate,List.length_cons,List.length_nil,
      Nat.zero_add,Nat.cast_add,Nat.cast_one] at hb
    intro g t ht
    have h := hb g ht
    exact ⟨h.1,by linarith [h.2]⟩
  have hsafe := mixed_prefix_safe X A (fun g t ht => (hA g ht).1) N
  have hupper := safe_receiver_bound X _ hwordc hsafe
    (show 1≤X.d+(N:ℝ)*ρ by linarith [X.positive]) hwordb
  have hlower := mixed_deficit hρ (prefixSource X 0) A hEc hAc hmax hAρ
    (prefix_origin X) hend hgen hAne N
  change mass A+(N:ℝ)*ρ-mass (mixedFamily (prefixSource X 0) A N)≤
    finiteHoleSum (ρ-mass A) X.bottomMass N at hlower
  have hmono : finiteHoleSum (ρ-mass A) X.bottomMass N≤
      finiteHoleSum (X.d-mass A) X.bottomMass N := by
    unfold finiteHoleSum
    apply Finset.sum_le_sum
    intro i _
    exact max_le_max le_rfl (by linarith)
  exact ⟨N,by linarith⟩

/-- Strict failure of the desired endpoint budget is witnessed by one
actual compact safe subset, so the final HH use needs no limit theorem. -/
theorem compact_safe_witness (X : Model q ℓ) {w : ℝ}
    (ht : 0<X.w8ex_safeMass) (hfail : 2*w<X.bottomMass+X.w8ex_safeMass) :
    ∃ A : ZMod q → Set ℝ, (∀ g,IsCompact (A g)) ∧
      (∀ g,A g⊆X.w8ex_safeIdeal g∩Icc 0 X.d) ∧ 0<mass A ∧ mass A≤X.w8ex_safeMass ∧
      2*w<X.bottomMass+mass A := by
  let ε : ℝ := min (X.w8ex_safeMass/2) ((X.bottomMass+X.w8ex_safeMass-2*w)/2)
  have hε : 0<ε := lt_min (by linarith) (by linarith)
  obtain ⟨A,hA,hAc,happrox⟩ := exists_compact_safe_approx X hε
  have hAb : ∀ g,A g⊆Icc 0 X.d := fun g t ht => ⟨(hA g ht).2.1.le,(hA g ht).2.2⟩
  have hm := mass_eq_prefix A hAb
  rw [← hm] at happrox
  have hle : mass A≤X.w8ex_safeMass := by
    rw [hm]
    exact prefixMass_subset (fun g t ht => (hA g ht).1) X.d
  have hεt : ε≤X.w8ex_safeMass/2 := min_le_left _ _
  have hεf : ε≤(X.bottomMass+X.w8ex_safeMass-2*w)/2 := min_le_right _ _
  refine ⟨A,hAc,?_,by linarith,hle,by linarith⟩
  intro g t ht
  exact ⟨(hA g ht).1,hAb g ht⟩

end Shortcut.W8EX.CoreJia.PositiveTopHoles

