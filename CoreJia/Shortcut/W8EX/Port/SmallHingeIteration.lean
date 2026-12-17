module
-- W8EX port: verbatim copy of `CoreJia.SmallHingeIteration` (port436), module/namespace renamed (tools/port.py).
public import Shortcut.W8EX.Port.MiddlePrefix
public import CoreJia.MultiSourceAlgebra
public import Shortcut.W8EX.Port.SmallHoleBudget

@[expose] public section

namespace CoreJia
end CoreJia
-- cj_merge: transitive imports that the original version of a replaced module brought

@[expose] public section


/-! Finite iteration of the exact repeated-source H1 inequality.
The word families are actual set sums. The resulting mesh bound applies
to the unchanged bottom layer, with no global integrability premise. -/
noncomputable section
open Set MeasureTheory
open scoped Pointwise BigOperators
namespace Shortcut.W8EX.CoreJia.SmallHingeIteration
open _root_.CoreJia
open Model Erdos361.Final Erdos361.W0Contract Erdos361.W0Foundations
open RealFiniteGrowth MultiSourceAlgebra SmallHoleBudget MiddlePrefix DenseWordBudget

variable {Q : Type*} [Fintype Q] [AddCommGroup Q] [DecidableEq Q]

def repeatFamily (E : Q → Set ℝ) (n : ℕ) : Q → Set ℝ :=
  sumFamilies (List.replicate n E)

omit [AddCommGroup Q] [DecidableEq Q] in
private theorem mass_nonneg (E : Q → Set ℝ) : 0 ≤ mass E := by
  unfold mass
  exact div_nonneg (Finset.sum_nonneg (fun _ _ => ENNReal.toReal_nonneg)) (Nat.cast_nonneg _)

private theorem hole_succ (ρ e : ℝ) (n : ℕ) :
    finiteHoleSum ρ e (n+1)=finiteHoleSum ρ e n+max 0 (ρ-((n : ℝ)+1)*e) := by
  simp only [finiteHoleSum,Finset.sum_range_succ]

/-- H1 gives the complete finite triangular defect at every natural word
length, including the actual empty word and the one-letter base. -/
theorem repeated_deficit_of_increment (E : Q → Set ℝ) (ρ : ℝ)
    (hinc : ∀ k : ℕ, 1 ≤ k →
      mass (repeatFamily E k)+min ρ (((k+1:ℕ) : ℝ)*mass E) ≤ mass (repeatFamily E (k+1)))
    (n : ℕ) :
    (n : ℝ)*ρ-mass (repeatFamily E n) ≤ finiteHoleSum ρ (mass E) n := by
  induction n with
  | zero =>
    simp only [Nat.cast_zero,zero_mul,zero_sub,finiteHoleSum,Finset.range_zero,Finset.sum_empty]
    exact neg_nonpos.mpr (mass_nonneg _)
  | succ n ih =>
    by_cases hn : n=0
    · subst n
      simp only [Nat.cast_one,one_mul,repeatFamily,List.replicate_one,
        sumFamilies_singleton,finiteHoleSum,Finset.sum_range_one,Nat.cast_zero,zero_add]
      exact le_max_right _ _
    · have hnext := hinc n (by omega)
      rw [hole_succ]
      simp only [Nat.cast_add,Nat.cast_one] at hnext ⊢
      have hcap : ρ-min ρ (((n : ℝ)+1)*mass E)=max 0 (ρ-((n : ℝ)+1)*mass E) := by
        by_cases hh : ρ ≤ ((n : ℝ)+1)*mass E
        · rw [min_eq_left hh,max_eq_left (by linarith)]
          ring
        · rw [min_eq_right (le_of_not_ge hh),max_eq_right (by linarith)]
      nlinarith only [ih,hnext,hcap]

variable {q ℓ : ℕ} [NeZero q]

/-- Every repeated actual bottom-prefix word lies in the original
bottom layer, including zero-time words and the empty word. -/
theorem repeated_prefix_mem_bottom (X : Model q ℓ) (n : ℕ) :
    ∀ g t, t ∈ repeatFamily (prefixSource X 0) n g → t ∈ X.layers 0 g := by
  induction n with
  | zero =>
    intro g t ht
    by_cases hg : g=0
    · have ht0 : t=0 := by simpa [repeatFamily,sumFamilies,hg] using ht
      subst g
      subst t
      exact X.valid.origin
    · simp [repeatFamily,sumFamilies,hg] at ht
  | succ n ih =>
    intro g z hz
    simp only [repeatFamily,List.replicate_succ,sumFamilies] at hz
    obtain ⟨h,s,hs,t,ht,rfl⟩ := Set.mem_iUnion.mp hz
    have ha := X.valid.additive 0 0 (Nat.zero_le _) (Nat.zero_le _)
      h (g-h) s t hs.1 (ih (g-h) t ht)
    have hl : h+(g-h)=g := by abel
    simpa only [Nat.zero_add,Nat.min_eq_left (Nat.zero_le _),hl] using ha

theorem repeated_prefix_bound (X : Model q ℓ) {ρ : ℝ}
    (hmax : ∀ g, prefixSource X 0 g ⊆ Icc 0 ρ) (n : ℕ) :
    ∀ g, repeatFamily (prefixSource X 0) n g ⊆ Icc 0 ((n : ℝ)*ρ) := by
  have hb := sumFamilies_bound (List.replicate n (prefixSource X 0)) (L:=ρ) (by
    intro A hA
    obtain ⟨_,rfl⟩ := List.mem_replicate.mp hA
    exact hmax)
  simpa only [repeatFamily,List.length_replicate] using hb

/-- The exact H1-to-hinge bridge on the original model. Every mesh point
is controlled by the finite hole sum at the original cutoff d. -/
theorem mesh_hole_bound_of_increment (X : Model q ℓ) {ρ : ℝ} (hρd : ρ ≤ X.d)
    (hmax : ∀ g, prefixSource X 0 g ⊆ Icc 0 ρ)
    (hinc : ∀ k : ℕ, 1 ≤ k →
      mass (repeatFamily (prefixSource X 0) k)+min ρ (((k+1:ℕ) : ℝ)*X.bottomMass) ≤
        mass (repeatFamily (prefixSource X 0) (k+1))) (n : ℕ) :
    (n : ℝ)*ρ-prefixMass (X.layers 0) ((n : ℝ)*ρ) ≤ finiteHoleSum X.d X.bottomMass n := by
  have hi := repeated_deficit_of_increment (prefixSource X 0) ρ hinc n
  change (n : ℝ)*ρ-mass (repeatFamily (prefixSource X 0) n) ≤
    finiteHoleSum ρ X.bottomMass n at hi
  have hbound := mass_le_original_prefix X (repeatFamily (prefixSource X 0) n) (by
    intro g t ht
    exact ⟨repeated_prefix_mem_bottom X n g t ht,repeated_prefix_bound X hmax n g ht⟩)
  have hmono : finiteHoleSum ρ X.bottomMass n ≤ finiteHoleSum X.d X.bottomMass n := by
    unfold finiteHoleSum
    apply Finset.sum_le_sum
    intro i _
    exact max_le_max le_rfl (sub_le_sub_right hρd _)
  exact (sub_le_sub_left hbound _).trans (hi.trans hmono)

end Shortcut.W8EX.CoreJia.SmallHingeIteration

