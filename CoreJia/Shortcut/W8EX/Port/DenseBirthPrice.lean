module
-- W8EX port: verbatim copy of `CoreJia.DenseBirthPrice` (port436), module/namespace renamed (tools/port.py).
public import Shortcut.W8EX.Port.PrefixPrice
public import Shortcut.W8EX.Port.DenseWordBudget
public import Shortcut.W8EX.Port.TopClock

@[expose] public section

namespace CoreJia
end CoreJia

@[expose] public section


/-! A common birth price from all actual points of the original layered model.
The auxiliary alphabet adds one artificial TOP letter of the conductor budget.
Every crossing word is checked using actual capped layer addition and the
original target exclusion. No layer minimum, positive mass, or price premise
is assumed. Empty layers and isolated zero-time points remain in the model. -/
noncomputable section
open Set MeasureTheory
open scoped BigOperators
namespace Shortcut.W8EX.CoreJia.DenseBirthPrice
open _root_.CoreJia
open Model Erdos361.Final Erdos361.W0Contract Erdos361.W0Foundations
open PrefixPrice

private theorem exists_map_some_of_none_not_mem {A : Type*}
    (w : List (Option A)) (hnone : none ∉ w) :
    ∃ u : List A, w = u.map some := by
  induction w with
  | nil => exact ⟨[],rfl⟩
  | cons a w ih =>
    have ht : none ∉ w := fun h => hnone (List.mem_cons_of_mem a h)
    obtain ⟨u,hu⟩ := ih ht
    cases a with
    | none => exact (hnone (by simp)).elim
    | some a => exact ⟨a::u,by simp only [List.map_cons,hu]⟩

variable {q ℓ : ℕ} [NeZero q]

/-- All actual points on every original grade, without a cutoff restriction. -/
structure ActualLetter (X : Model q ℓ) where
  grade : ℕ
  le_top : grade ≤ ℓ-1
  time : ℝ
  label : ZMod q
  mem : time ∈ X.layers grade label

def birthBudget (X : Model q ℓ) : ℝ := 1-2*(X.d-X.bottomMass)

def letterGrade (X : Model q ℓ) : Option (ActualLetter X) → ℕ
  | none => ℓ-1
  | some a => a.grade

def letterCost (X : Model q ℓ) : Option (ActualLetter X) → ℝ
  | none => birthBudget X
  | some a => a.time

def birthPrice (X : Model q ℓ) : ℕ → ℝ :=
  wordPrice (letterGrade X) (letterCost X)

theorem birthBudget_ge_cutoff (X : Model q ℓ)
    (hdense : X.d/2 ≤ X.bottomMass) : X.d ≤ birthBudget X := by
  dsimp only [birthBudget]
  linarith [X.half]

theorem birthBudget_pos (X : Model q ℓ)
    (hdense : X.d/2 ≤ X.bottomMass) : 0 < birthBudget X :=
  X.positive.trans_le (birthBudget_ge_cutoff X hdense)

theorem letterCost_nonneg (X : Model q ℓ)
    (hdense : X.d/2 ≤ X.bottomMass) : ∀ a, 0 ≤ letterCost X a := by
  intro a
  cases a with
  | none => exact (birthBudget_pos X hdense).le
  | some a => exact X.valid.nonnegative a.grade a.le_top a.label a.time a.mem

/-- Every finite word of actual points belongs to the actual capped sum layer. -/
theorem actual_word_mem_layer (X : Model q ℓ) (w : List (ActualLetter X)) :
    wordCost (fun a => a.time) w ∈
      X.layers (min (wordGrade (fun a => a.grade) w) (ℓ-1))
        ((w.map (fun a => a.label)).sum) := by
  induction w with
  | nil => simpa [wordCost,wordGrade] using X.valid.origin
  | cons a w ih =>
    have hm := X.valid.additive a.grade
      (min (wordGrade (fun a => a.grade) w) (ℓ-1))
      a.le_top (Nat.min_le_right _ _) a.label ((w.map (fun a => a.label)).sum)
      a.time (wordCost (fun a => a.time) w) a.mem ih
    have hcap :
        min (a.grade+min (wordGrade (fun a => a.grade) w) (ℓ-1)) (ℓ-1) =
          min (a.grade+wordGrade (fun a => a.grade) w) (ℓ-1) := by omega
    change a.time+wordCost (fun a => a.time) w ∈
      X.layers (min (a.grade+wordGrade (fun a => a.grade) w) (ℓ-1))
        (a.label+(w.map (fun a => a.label)).sum)
    simpa only [hcap] using hm

theorem actual_crossing_word_gt (X : Model q ℓ)
    (hconductor : ∀ g, Ici (2*(X.d-X.bottomMass)) ⊆ X.layers 0 g)
    (w : List (ActualLetter X)) (hw : ℓ-1 ≤ wordGrade (fun a => a.grade) w) :
    birthBudget X < wordCost (fun a => a.time) w := by
  have hm := actual_word_mem_layer X w
  rw [min_eq_right hw] at hm
  exact DenseWordBudget.top_time_gt X hconductor hm

/-- The artificial letter also passes the complete crossing-word guard.
Words without it use actual target exclusion; words with it pay its cost. -/
theorem augmented_crossing_word_bound (X : Model q ℓ)
    (hdense : X.d/2 ≤ X.bottomMass)
    (hconductor : ∀ g, Ici (2*(X.d-X.bottomMass)) ⊆ X.layers 0 g)
    (w : List (Option (ActualLetter X))) (hw : ℓ-1 ≤ wordGrade (letterGrade X) w) :
    birthBudget X ≤ wordCost (letterCost X) w := by
  classical
  by_cases hnone : none ∈ w
  · exact letter_cost_le_wordCost (letterCost_nonneg X hdense) none w hnone
  · obtain ⟨u,rfl⟩ := exists_map_some_of_none_not_mem w hnone
    have hu : ℓ-1 ≤ wordGrade (fun a : ActualLetter X => a.grade) u := by
      simpa only [wordGrade,List.map_map,Function.comp_def,letterGrade] using hw
    simpa only [wordCost,List.map_map,Function.comp_def,letterCost] using
      (actual_crossing_word_gt X hconductor u hu).le


theorem birthPrice_monotone (X : Model q ℓ)
    (hdense : X.d/2 ≤ X.bottomMass) : MonotoneOn (birthPrice X) (Icc 0 (ℓ-1)) :=
  wordPrice_monotone (letterGrade X) (letterCost_nonneg X hdense) none rfl

theorem birthPrice_capped_subadditive (X : Model q ℓ)
    (hdense : X.d/2 ≤ X.bottomMass) : CappedSubadditive (ℓ-1) (birthPrice X) :=
  wordPrice_capped_subadditive (letterGrade X) (letterCost_nonneg X hdense) none rfl

theorem birthPrice_top (X : Model q ℓ)
    (hdense : X.d / 2 ≤ X.bottomMass)
    (hconductor : ∀ g, Ici (2 * (X.d - X.bottomMass)) ⊆ X.layers 0 g) :
    birthPrice X (ℓ-1) = birthBudget X :=
  wordPrice_top (letterGrade X) (letterCost_nonneg X hdense) none rfl rfl
    (augmented_crossing_word_bound X hdense hconductor)

/-- One actual letter bounds the same price; its mass may be zero. -/
theorem birthPrice_le_actual (X : Model q ℓ)
    (hdense : X.d/2 ≤ X.bottomMass) {i : ℕ} (hi : i ≤ ℓ-1)
    {g : ZMod q} {t : ℝ} (ht : t ∈ X.layers i g) : birthPrice X i ≤ t := by
  exact wordPrice_le_letter (letterGrade X) (letterCost_nonneg X hdense)
    (some ⟨i,hi,t,g,ht⟩) le_rfl

theorem layer_mass_le_birthPrice (X : Model q ℓ)
    (hdense : X.d/2 ≤ X.bottomMass) {i : ℕ} (hi : i ≤ ℓ-1) :
    prefixMass (X.layers i) X.d ≤ max 0 (X.d-birthPrice X i) := by
  exact TopClock.prefix_mass_le_birth (X.layers i)
    (fun _ _ ht => birthPrice_le_actual X hdense hi ht)

/-- All initial collections of actual positive layers obey one triangle. -/
theorem positive_layer_sum_bound (X : Model q ℓ)
    (hdense : X.d/2 ≤ X.bottomMass)
    (hconductor : ∀ g, Ici (2*(X.d-X.bottomMass)) ⊆ X.layers 0 g)
    {n : ℕ} (hn : n ≤ ℓ-1) :
    (∑ j ∈ Finset.range n, prefixMass (X.layers (j+1)) X.d) ≤
      ∑ j ∈ Finset.range n, max 0 (X.d-birthBudget X*((j : ℝ)+1)/(ℓ-1:ℕ)) := by
  calc
    (∑ j ∈ Finset.range n, prefixMass (X.layers (j+1)) X.d) ≤
        ∑ j ∈ Finset.range n, max 0 (X.d-birthPrice X (j+1)) := by
      apply Finset.sum_le_sum
      intro j hj
      exact layer_mass_le_birthPrice X hdense
        (by have := Finset.mem_range.mp hj; omega)
    _ ≤ _ := by
      have hm : 0 < ℓ-1 := by have := X.large; omega
      simpa only [birthPrice_top X hdense hconductor] using
        positive_part_majorant hm hn (birthPrice_capped_subadditive X hdense)
          (birthPrice_monotone X hdense) X.d

theorem score_eq_bottom_add_positive (X : Model q ℓ) :
    (ℓ : ℝ)*X.score X.d = X.bottomMass+
      ∑ j ∈ Finset.range (ℓ-1), prefixMass (X.layers (j+1)) X.d := by
  have hℓ : ℓ-1+1=ℓ := by have := X.large; omega
  have hne : (ℓ : ℝ) ≠ 0 := by exact_mod_cast (show ℓ ≠ 0 by have := X.large; omega)
  calc
    (ℓ : ℝ)*X.score X.d =
        ∑ i ∈ Finset.range (ℓ-1+1), prefixMass (X.layers i) X.d := by
      dsimp only [score,layerMass]
      rw [hℓ]
      field_simp
    _ = _ := by rw [Finset.sum_range_succ']; simp only [bottomMass]; ring

/-- Full actual birth frame, including the TOP term. -/
theorem score_birth_bound (X : Model q ℓ)
    (hdense : X.d/2 ≤ X.bottomMass)
    (hconductor : ∀ g, Ici (2*(X.d-X.bottomMass)) ⊆ X.layers 0 g) :
    (ℓ : ℝ)*X.score X.d ≤ X.bottomMass+
      ∑ j ∈ Finset.range (ℓ-1), max 0 (X.d-birthBudget X*((j : ℝ)+1)/(ℓ-1:ℕ)) := by
  rw [score_eq_bottom_add_positive X]
  exact _root_.add_le_add le_rfl (positive_layer_sum_bound X hdense hconductor le_rfl)

/-- The final TOP summand vanishes even at equality T=d. This is the
original m-1 truncation used by the staircase comparison. -/
theorem score_birth_bound_truncated (X : Model q ℓ)
    (hdense : X.d/2 ≤ X.bottomMass)
    (hconductor : ∀ g, Ici (2*(X.d-X.bottomMass)) ⊆ X.layers 0 g) :
    (ℓ : ℝ)*X.score X.d ≤ X.bottomMass+
      ∑ j ∈ Finset.range (ℓ-2), max 0 (X.d-birthBudget X*((j : ℝ)+1)/(ℓ-1:ℕ)) := by
  have htop : ℓ-2+1=ℓ-1 := by have := X.large; omega
  have htopR : ((ℓ-2:ℕ) : ℝ)+1=((ℓ-1:ℕ) : ℝ) := by exact_mod_cast htop
  have hne : ((ℓ-1:ℕ) : ℝ) ≠ 0 := by
    exact_mod_cast (show ℓ-1 ≠ 0 by have := X.large; omega)
  have hz : max 0 (X.d-birthBudget X*(((ℓ-2:ℕ) : ℝ)+1)/(ℓ-1:ℕ)) = 0 := by
    rw [htopR,mul_div_cancel_right₀ _ hne]
    exact max_eq_left (sub_nonpos.mpr (birthBudget_ge_cutoff X hdense))
  have he := Finset.sum_range_succ
    (fun j => max 0 (X.d-birthBudget X*((j : ℝ)+1)/(ℓ-1:ℕ))) (ℓ-2)
  rw [htop,hz,add_zero] at he
  simpa only [he] using score_birth_bound X hdense hconductor

end Shortcut.W8EX.CoreJia.DenseBirthPrice

