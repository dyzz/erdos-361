module
-- W8EX port: verbatim copy of `CoreJia.DenseMassPrice` (port436), module/namespace renamed (tools/port.py).
public import Shortcut.W8EX.Port.DenseWordBudget
public import Shortcut.W8EX.Port.PrefixPrice

@[expose] public section

namespace CoreJia
end CoreJia

@[expose] public section


/-! Actual mass prices for every positive head of the original model.
The all-word crossing guard is proved from the original conductor and the
actual closed-prefix word families. No abstract word budget is assumed. -/
noncomputable section
open Set MeasureTheory
open scoped BigOperators
namespace Shortcut.W8EX.CoreJia.DenseMassPrice
open _root_.CoreJia
open Model Erdos361.Final Erdos361.W0Contract Erdos361.W0Foundations
open PrefixPrice DenseWordBudget

variable {q ℓ : ℕ} [NeZero q]

def beta (X : Model q ℓ) (j : ℕ) : ℝ :=
  X.d-prefixMass (X.layers j) X.d

def budget (X : Model q ℓ) : ℝ := 1-(X.d-X.bottomMass)

theorem beta_nonneg (X : Model q ℓ) (j : ℕ) : 0≤beta X j := by
  have h := prefixMass_le (X.layers j) X.positive.le
  dsimp only [beta]
  linarith

theorem budget_nonneg (X : Model q ℓ) : 0≤budget X := by
  have hM : 0≤X.bottomMass := prefixMass_nonneg _ _
  have hd := X.half
  dsimp only [budget]
  linarith

theorem sum_beta (X : Model q ℓ) (w : List ℕ) :
    (w.map (beta X)).sum = (w.length:ℝ)*X.d-
      (w.map (fun i => prefixMass (X.layers i) X.d)).sum := by
  induction w with
  | nil => simp
  | cons i w ih =>
    simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.cast_add,Nat.cast_one,ih]
    dsimp only [beta]
    ring

theorem prefix_beta (X : Model q ℓ) (p : ℕ) :
    prefixSum (beta X) p = (p:ℝ)*X.d-
      prefixSum (fun i => prefixMass (X.layers i) X.d) p := by
  simp [prefixSum,beta,Finset.sum_sub_distrib]

private theorem list_sum_le_length_mul (w : List ℕ) (p : ℕ)
    (h : ∀ j∈w, j≤p) : w.sum≤w.length*p := by
  revert h
  induction w with
  | nil => simp
  | cons i w ih =>
    intro h
    have hi : i≤p := h i (by simp)
    have ht := ih (fun j hj => h j (List.mem_cons_of_mem i hj))
    simp only [List.sum_cons,List.length_cons,Nat.add_mul,Nat.one_mul]
    omega

/-- Every actual long crossing word has the same deficit price. -/
theorem word_deficit_bound (X : Model q ℓ)
    (hdense : X.d/2≤X.bottomMass)
    (hconductor : ∀ g, Ici (2*(X.d-X.bottomMass)) ⊆ X.layers 0 g)
    (w : List ℕ) (hgrade : ∀ i∈w, i≤ℓ-1) (htop : ℓ-1≤w.sum)
    (hpos : ∀ i∈w, 0<prefixMass (X.layers i) X.d)
    (hlong : 1≤(w.length:ℝ)*X.d) :
    budget X≤(w.map (beta X)).sum := by
  have h := word_mass_bound X hdense hconductor w hgrade htop hpos
  rw [max_eq_right (by linarith : 0≤(w.length:ℝ)*X.d-1)] at h
  rw [sum_beta]
  dsimp only [budget]
  linarith

/-- Complete head price. The length guard is derived for every crossing
word from its actual grades; repeated letters and p=0 are included. -/
theorem head_price (X : Model q ℓ)
    (hdense : X.d/2≤X.bottomMass)
    (hconductor : ∀ g, Ici (2*(X.d-X.bottomMass)) ⊆ X.layers 0 g)
    {p n : ℕ} (hp : p≤ℓ-1) (hn : 1≤n)
    (hshort : (n-1)*p<ℓ-1) (hwide : 1≤(n:ℝ)*X.d)
    (hpos : ∀ j, 1≤j → j≤p → 0<prefixMass (X.layers j) X.d) :
    (p:ℝ)*((p:ℝ)+1)*budget X/(2*((ℓ-1:ℕ):ℝ))≤prefixSum (beta X) p := by
  have hm : 0<ℓ-1 := by have := X.large; omega
  apply prefix_bound_of_crossing_words hm hp (beta X) (budget X) (budget_nonneg X)
    (fun j _ _ => beta_nonneg X j)
  intro w hw htop
  have hsum := list_sum_le_length_mul w p (fun j hj => (hw j hj).2)
  have hlen : n≤w.length := by
    by_contra hh
    have hl : w.length≤n-1 := by omega
    have hmul := Nat.mul_le_mul_right p hl
    omega
  have hlenr : (n:ℝ)≤w.length := by exact_mod_cast hlen
  have hlong : 1≤(w.length:ℝ)*X.d :=
    hwide.trans (mul_le_mul_of_nonneg_right hlenr X.positive.le)
  exact word_deficit_bound X hdense hconductor w
    (fun j hj => ((hw j hj).2).trans hp) htop
    (fun j hj => hpos j (hw j hj).1 (hw j hj).2) hlong

/-- The same actual head price in the mass form used by the finite kernels. -/
theorem head_mass_bound (X : Model q ℓ)
    (hdense : X.d/2≤X.bottomMass)
    (hconductor : ∀ g, Ici (2*(X.d-X.bottomMass)) ⊆ X.layers 0 g)
    {p n : ℕ} (hp : p≤ℓ-1) (hn : 1≤n)
    (hshort : (n-1)*p<ℓ-1) (hwide : 1≤(n:ℝ)*X.d)
    (hpos : ∀ j, 1≤j → j≤p → 0<prefixMass (X.layers j) X.d) :
    X.bottomMass+prefixSum (fun i => prefixMass (X.layers i) X.d) p≤
      ((p:ℝ)+1)*X.d-(p:ℝ)*((p:ℝ)+1)/(2*((ℓ-1:ℕ):ℝ))+
        (X.d-X.bottomMass)*((p:ℝ)*((p:ℝ)+1)/(2*((ℓ-1:ℕ):ℝ))-1) := by
  have h := head_price X hdense hconductor hp hn hshort hwide hpos
  rw [prefix_beta] at h
  dsimp only [budget] at h
  have he : (p:ℝ)*((p:ℝ)+1)*(1-(X.d-X.bottomMass))/(2*((ℓ-1:ℕ):ℝ))=
      (p:ℝ)*((p:ℝ)+1)/(2*((ℓ-1:ℕ):ℝ))-
        (X.d-X.bottomMass)*((p:ℝ)*((p:ℝ)+1)/(2*((ℓ-1:ℕ):ℝ))) := by ring
  rw [he] at h
  nlinarith

end Shortcut.W8EX.CoreJia.DenseMassPrice

