module
-- W8EX port: verbatim copy of `CoreJia.DenseWordBudget` (port436), module/namespace renamed (tools/port.py).
public import Shortcut.W8EX.Port.OriginalGrowth
public import Mathlib.Data.List.OfFn
public import Mathlib.Algebra.BigOperators.Fin

@[expose] public section

namespace CoreJia
end CoreJia

@[expose] public section


/-! Actual mixed-word budgets under the original full-label conductor.
Every letter is an actual closed prefix; repeated grades retain multiplicity.
The real sumset grows by the proved finite-label baseline, and its target
reflection shares one finite container with the original bottom prefix. -/
noncomputable section
open Set MeasureTheory
open scoped Pointwise BigOperators
namespace Shortcut.W8EX.CoreJia.DenseWordBudget
open _root_.CoreJia
open Model Erdos361.Final Erdos361.W0Contract Erdos361.W0Foundations
open RealFiniteGrowth

variable {q ℓ : ℕ} [NeZero q]

def prefixSource (X : Model q ℓ) (i : ℕ) (g : ZMod q) : Set ℝ :=
  X.layers i g ∩ Icc 0 X.d

/-- The actual family of all words with the specified list of grades. -/
def wordFamily (X : Model q ℓ) : List ℕ → ZMod q → Set ℝ
  | [], g => if g=0 then {0} else ∅
  | i::w, g => sumset (prefixSource X i) (wordFamily X w) g

theorem word_compact (X : Model q ℓ) (w : List ℕ)
    (hgrade : ∀ i∈w, i≤ℓ-1) : ∀ g, IsCompact (wordFamily X w g) := by
  exact by classical
           revert hgrade
           induction w with
           | nil =>
             intro _ g
             by_cases hg : g=0 <;> simp [wordFamily,hg]
           | cons i w ih =>
             intro hgrade g
             have hi : i≤ℓ-1 := hgrade i (by simp)
             have ht : ∀ j∈w, j≤ℓ-1 := fun j hj => hgrade j (List.mem_cons_of_mem i hj)
             change IsCompact (⋃ h : ZMod q, prefixSource X i h + wordFamily X w (g-h))
             exact isCompact_iUnion fun h =>
               (isCompact_Icc.inter_left (X.valid.closed i hi h)).add (ih ht (g-h))

theorem word_bounds (X : Model q ℓ) (w : List ℕ) :
    ∀ g, wordFamily X w g ⊆ Icc 0 ((w.length:ℝ)*X.d) := by
  induction w with
  | nil =>
    intro g t ht
    by_cases hg : g=0
    · have ht0 : t=0 := by simpa [wordFamily,hg] using ht
      subst t
      simp
    · simp [wordFamily,hg] at ht
  | cons i w ih =>
    intro g z hz
    obtain ⟨h,s,hs,t,ht,rfl⟩ := Set.mem_iUnion.mp hz
    have hs' : s∈Icc 0 X.d := hs.2
    have ht' := ih (g-h) ht
    constructor
    · exact add_nonneg hs'.1 ht'.1
    · simp only [List.length_cons,Nat.cast_add,Nat.cast_one]
      nlinarith [hs'.2,ht'.2]

theorem word_nonempty (X : Model q ℓ) (w : List ℕ)
    (hpos : ∀ i∈w, 0<prefixMass (X.layers i) X.d) :
    ∃ g, (wordFamily X w g).Nonempty := by
  revert hpos
  induction w with
  | nil =>
    intro _
    exact ⟨0,0,by simp [wordFamily]⟩
  | cons i w ih =>
    intro hpos
    obtain ⟨g,s,hs,hsd⟩ := FinitePrefix.actual_point_of_prefix_pos (X.layers i)
      (hpos i (by simp))
    obtain ⟨h,t,ht⟩ := ih (fun j hj => hpos j (List.mem_cons_of_mem i hj))
    refine ⟨g+h,s+t,?_⟩
    exact Set.mem_iUnion.mpr ⟨g,s,⟨hs,hsd⟩,t,by simpa using ht,rfl⟩

theorem word_mem_layer (X : Model q ℓ) (w : List ℕ)
    (hgrade : ∀ i∈w, i≤ℓ-1) :
    ∀ g t, t∈wordFamily X w g → t∈X.layers (min w.sum (ℓ-1)) g := by
  exact by revert hgrade
           induction w with
           | nil =>
             intro _ g t ht
             by_cases hg : g=0
             · have ht0 : t=0 := by simpa [wordFamily,hg] using ht
               subst g
               subst t
               simpa using X.valid.origin
             · simp [wordFamily,hg] at ht
           | cons i w ih =>
             intro hgrade g z hz
             obtain ⟨h,s,hs,t,ht,rfl⟩ := Set.mem_iUnion.mp hz
             have hi : i≤ℓ-1 := hgrade i (by simp)
             have htail : ∀ j∈w, j≤ℓ-1 := fun j hj => hgrade j (List.mem_cons_of_mem i hj)
             have hw := ih htail (g-h) t ht
             have hm := X.valid.additive i (min w.sum (ℓ-1)) hi (Nat.min_le_right _ _)
               h (g-h) s t hs.1 hw
             have hcap : min (i+min w.sum (ℓ-1)) (ℓ-1) = min (i+w.sum) (ℓ-1) := by omega
             have hlabel : h+(g-h)=g := by abel
             simpa only [List.sum_cons,hcap,hlabel] using hm

/-- Every actual nonempty letter pays its original normalized mass into
the same physical word family. Zero-mass intermediate words remain valid. -/
theorem word_mass_lower (X : Model q ℓ) (w : List ℕ)
    (hgrade : ∀ i∈w, i≤ℓ-1)
    (hpos : ∀ i∈w, 0<prefixMass (X.layers i) X.d) :
    (w.map (fun i => prefixMass (X.layers i) X.d)).sum ≤ mass (wordFamily X w) := by
  classical
  revert hgrade hpos
  induction w with
  | nil =>
    intro _ _
    have hz (g : ZMod q) : volume (wordFamily X [] g)=0 := by
      by_cases hg : g=0 <;> simp [wordFamily,hg]
    simp only [List.map_nil,List.sum_nil,mass]
    simp_rw [hz,ENNReal.toReal_zero]
    simp
  | cons i w ih =>
    intro hgrade hpos
    have hi : i≤ℓ-1 := hgrade i (by simp)
    have hgt : ∀ j∈w, j≤ℓ-1 := fun j hj => hgrade j (List.mem_cons_of_mem i hj)
    have hpt : ∀ j∈w, 0<prefixMass (X.layers j) X.d :=
      fun j hj => hpos j (List.mem_cons_of_mem i hj)
    obtain ⟨g,s,hs,hsd⟩ := FinitePrefix.actual_point_of_prefix_pos (X.layers i)
      (hpos i (by simp))
    have hne : ∃ g, (prefixSource X i g).Nonempty := ⟨g,s,⟨hs,hsd⟩⟩
    have hNC := compact_sumset_growth (prefixSource X i) (wordFamily X w)
      (fun g => isCompact_Icc.inter_left (X.valid.closed i hi g))
      (word_compact X w hgt) (fun _ _ ht => ht.2) (word_bounds X w)
      hne (word_nonempty X w hpt)
    have hm : mass (prefixSource X i)=prefixMass (X.layers i) X.d := rfl
    rw [hm] at hNC
    have htail := ih hgt hpt
    change prefixMass (X.layers i) X.d +
      (w.map (fun j => prefixMass (X.layers j) X.d)).sum ≤
        mass (sumset (prefixSource X i) (wordFamily X w))
    linarith

/-- The conductor forbids every actual TOP point at or below the stated
time, including isolated points and the exact endpoint. -/
theorem top_time_gt (X : Model q ℓ)
    (hconductor : ∀ g, Ici (2*(X.d-X.bottomMass)) ⊆ X.layers 0 g)
    {g : ZMod q} {t : ℝ} (ht : t∈X.layers (ℓ-1) g) :
    1-2*(X.d-X.bottomMass)<t := by
  by_contra hn
  have hc : 1-t∈X.layers 0 (X.eta-g) :=
    hconductor (X.eta-g) (by change 2*(X.d-X.bottomMass)≤1-t; linarith)
  have hm := X.valid.additive (ℓ-1) 0 le_rfl (Nat.zero_le _)
    g (X.eta-g) t (1-t) ht hc
  have hlabel : g+(X.eta-g)=X.eta := by abel
  have htime : t+(1-t)=1 := by ring
  exact X.valid.avoids (by simpa only [Nat.add_zero,min_self,hlabel,htime] using hm)

/-- The complete actual mixed-word row, with one original bottom prefix.
No interval-filling or word-mass inequality is an additional input. -/
theorem word_mass_bound (X : Model q ℓ)
    (hdense : X.d/2≤X.bottomMass)
    (hconductor : ∀ g, Ici (2*(X.d-X.bottomMass)) ⊆ X.layers 0 g)
    (w : List ℕ) (hgrade : ∀ i∈w, i≤ℓ-1) (htop : ℓ-1≤w.sum)
    (hpos : ∀ i∈w, 0<prefixMass (X.layers i) X.d) :
    X.bottomMass + (w.map (fun i => prefixMass (X.layers i) X.d)).sum ≤
      X.d + max 0 ((w.length:ℝ)*X.d-1) := by
  classical
  let L : ℝ := min 0 (1-(w.length:ℝ)*X.d)
  have hLR : L≤X.d := (min_le_left _ _).trans X.positive.le
  have hA : ∀ g, prefixSource X 0 g ⊆ Icc L X.d := by
    intro g t ht
    exact ⟨(min_le_left _ _).trans ht.2.1,ht.2.2⟩
  have hB : ∀ g, (fun t : ℝ => 1-t) ⁻¹' wordFamily X w (X.eta-g) ⊆ Icc L X.d := by
    intro g t ht
    have hb := word_bounds X w (X.eta-g) ht
    have hm := word_mem_layer X w hgrade (X.eta-g) (1-t) ht
    rw [min_eq_right htop] at hm
    have he := top_time_gt X hconductor hm
    constructor
    · exact (min_le_right _ _).trans (by linarith [hb.2])
    · linarith
  have hwidth : X.d-L = X.d+max 0 ((w.length:ℝ)*X.d-1) := by
    dsimp only [L]
    by_cases h : (w.length:ℝ)*X.d≤1
    · rw [min_eq_left (by linarith),max_eq_left (by linarith)]
      ring
    · rw [min_eq_right (by linarith),max_eq_right (by linarith)]
      ring
  have hmiss : (1:ℝ) ∉ sumset (prefixSource X 0) (wordFamily X w) X.eta := by
    intro hsum
    obtain ⟨g,s,hs,t,ht,hst⟩ := Set.mem_iUnion.mp hsum
    have hw := word_mem_layer X w hgrade (X.eta-g) t ht
    rw [min_eq_right htop] at hw
    have hm := X.valid.additive 0 (ℓ-1) (Nat.zero_le _) le_rfl
      g (X.eta-g) s t hs.1 hw
    have hlabel : g+(X.eta-g)=X.eta := by abel
    exact X.valid.avoids (by simpa only [Nat.zero_add,min_self,hlabel,hst] using hm)
  have hmass := word_mass_lower X w hgrade hpos
  have hbottom : mass (prefixSource X 0)=X.bottomMass := rfl
  by_contra hn
  apply hmiss
  apply RealReflection.reflection_of_mass_gt (prefixSource X 0) (wordFamily X w)
    (fun g => (X.valid.closed 0 (Nat.zero_le _) g).measurableSet.inter measurableSet_Icc)
    (fun g => (word_compact X w hgrade g).isClosed.measurableSet) hLR hA hB
  rw [hwidth,hbottom]
  linarith

/-- Finite indexed form; distinct indices may name the same actual grade. -/
theorem finite_word_mass_bound (X : Model q ℓ)
    (hdense : X.d/2≤X.bottomMass)
    (hconductor : ∀ g, Ici (2*(X.d-X.bottomMass)) ⊆ X.layers 0 g)
    {r : ℕ} (g : Fin r → ℕ) (hgrade : ∀ i, g i≤ℓ-1)
    (htop : ℓ-1≤∑ i, g i)
    (hpos : ∀ i, 0<prefixMass (X.layers (g i)) X.d) :
    X.bottomMass + (∑ i, prefixMass (X.layers (g i)) X.d) ≤
      X.d+max 0 ((r:ℝ)*X.d-1) := by
  have h := word_mass_bound X hdense hconductor (List.ofFn g)
    (List.forall_mem_ofFn_iff.mpr hgrade)
    (by simpa only [List.sum_ofFn] using htop)
    (List.forall_mem_ofFn_iff.mpr hpos)
  simpa only [List.map_ofFn,List.sum_ofFn,List.length_ofFn,Function.comp_apply] using h

/-- An actual repeated point cannot reach TOP before the conductor barrier.
This applies to every repetition count, including all boundary equalities. -/
theorem repeated_prefix_empty (X : Model q ℓ)
    (hconductor : ∀ g, Ici (2*(X.d-X.bottomMass)) ⊆ X.layers 0 g)
    {i k : ℕ} (hi : i≤ℓ-1) (hgrade : ℓ-1≤k*i)
    (hwindow : (k:ℝ)*X.d≤1-2*(X.d-X.bottomMass)) :
    ∀ g, X.layers i g ∩ Icc 0 X.d = ∅ := by
  intro g
  apply Set.eq_empty_iff_forall_notMem.mpr
  intro t ht
  have hw := repeated_point X hi ht.1 k
  rw [min_eq_right hgrade] at hw
  have he := top_time_gt X hconductor hw
  have htd := mul_le_mul_of_nonneg_left ht.2.2 (Nat.cast_nonneg k : (0:ℝ)≤k)
  linarith

theorem repeated_prefix_mass_zero (X : Model q ℓ)
    (hconductor : ∀ g, Ici (2 * (X.d - X.bottomMass)) ⊆ X.layers 0 g)
    {i k : ℕ} (hi : i ≤ ℓ - 1) (hgrade : ℓ - 1 ≤ k * i)
    (hwindow : (k : ℝ) * X.d ≤ 1 - 2 * (X.d - X.bottomMass)) :
    prefixMass (X.layers i) X.d=0 := by
  have he := repeated_prefix_empty X hconductor hi hgrade hwindow
  simp [prefixMass,intervalMass,he]

/-- In the closed one-third window, every grade at least half of TOP has
an actually empty prefix under the conductor. No atom is discarded. -/
theorem high_grade_prefix_empty (X : Model q ℓ) (hwindow : X.d≤1/3)
    (hdense : X.d/2≤X.bottomMass)
    (hconductor : ∀ g, Ici (2*(X.d-X.bottomMass)) ⊆ X.layers 0 g)
    {i : ℕ} (hi : i≤ℓ-1) (hhigh : ℓ-1≤2*i) :
    ∀ g, X.layers i g ∩ Icc 0 X.d = ∅ := by
  intro g
  apply Set.eq_empty_iff_forall_notMem.mpr
  intro t ht
  have hw := repeated_point X hi ht.1 2
  rw [min_eq_right hhigh] at hw
  have he := top_time_gt X hconductor hw
  norm_num only [Nat.cast_ofNat] at he
  linarith [ht.2.2]

theorem high_grade_mass_zero (X : Model q ℓ) (hwindow : X.d≤1/3)
    (hdense : X.d/2≤X.bottomMass)
    (hconductor : ∀ g, Ici (2*(X.d-X.bottomMass)) ⊆ X.layers 0 g)
    {i : ℕ} (hi : i≤ℓ-1) (hhigh : ℓ-1≤2*i) :
    prefixMass (X.layers i) X.d=0 := by
  have he := high_grade_prefix_empty X hwindow hdense hconductor hi hhigh
  simp [prefixMass,intervalMass,he]

end Shortcut.W8EX.CoreJia.DenseWordBudget

