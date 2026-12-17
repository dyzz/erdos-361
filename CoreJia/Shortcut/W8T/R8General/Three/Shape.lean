module
public import Shortcut.W8T.R8General.Three.Rotate

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option linter.unusedVariables false
noncomputable section
open Finset
namespace Shortcut.W8T.R8General.LB.Three
open Shortcut.W8T.Z Shortcut.W8T.R8General
variable {n c z : ℕ} {Z K L G R H B : List ℕ} {y : ℕ → ℝ}

variable {C : Cfg} {a b i : ℕ} {r : Ineq}

theorem evalW (C : Cfg) (y : ℕ → ℝ) {i : ℕ} (hi : i < C.n) (k : ℤ) :
    (wTerm C i k).ev y = k * ww y i := by
  by_cases e : i = 0 <;> simp [wTerm, Cfg.W,Nat.mod_eq_of_lt hi, e, ww, Form.ev]

theorem shapeVB (hi : i ∈ C.Z) (hn : i < C.n) (e : rowOf C (.vb i) = some r) :
    r.Holds y ↔ y 1 + 2 * bb y i + 2 * y (C.v i) ≤ 2 := by
  by_cases h : i = 0
  · subst i
    simp [rowOf,hi] at e
    subst r
    simp [Ineq.Holds, Form.ev,bb];constructor <;> intro hh <;> linarith
  · simp only [rowOf,hi,ite_true,h,ite_false,Option.some.injEq] at e
    subst r
    simp [Ineq.Holds,Form.ev_append,evalW C y hn,ww,bb,h,Form.ev_cons,show Form.ev [] y=0 from rfl,add_assoc]

theorem shapePair (ha : a ∈ C.Z) (hb : b ∈ C.Z) (hab : a ≤ b) (hn : 0 < C.n)
    (e : rowOf C (.vpair a b) = some r) :
    r.Holds y ↔ y 0 + y 1 - ww y (C.sub (a+b)) + y (C.v a) + y (C.v b) ≤ 2 := by
  simp only [rowOf,ha,hb,hab,and_self,ite_true,Option.some.injEq] at e
  subst r
  have hl : C.sub (a+b) < C.n := Nat.mod_lt _ hn
  by_cases h : a=b
  · subst b
    simp [Ineq.Holds,Form.ev_append,evalW C y hl,Form.ev_cons,show Form.ev [] y=0 from rfl]
    constructor <;> intro hh <;> linarith
  · simp [h,Ineq.Holds,Form.ev_append,evalW C y hl,Form.ev_cons,show Form.ev [] y=0 from rfl]
    constructor <;> intro hh <;> linarith

theorem pairAt (hr : Rows C y) (ha : a ∈ C.Z) (hb : b ∈ C.Z) (hn : 0 < C.n) :
    y 0 + y 1 - ww y (C.sub (a+b)) + y (C.v a) + y (C.v b) ≤ 2 := by
  have h : ∀ i ∈ C.Z, ∀ j ∈ C.Z, i ≤ j →
      y 0 + y 1 - ww y (C.sub (i+j)) + y (C.v i) + y (C.v j) ≤ 2 := by
    intro i hi j hj hij
    obtain ⟨r,he⟩ : ∃ r, rowOf C (.vpair i j) = some r := by simp [rowOf,hi,hj,hij]
    exact (shapePair hi hj hij hn he).mp (hr _ _ he)
  rcases le_total a b with h'|h'
  · exact h a ha b hb h'
  · have hh := h b hb a ha h'
    rw [Nat.add_comm b a] at hh
    linarith

theorem shapeShift (ha : a ∈ C.Z) (hi : i ∈ C.shiftSet a) (hn : i < C.n)
    (e : rowOf C (.vshift a i) = some r) :
    r.Holds y ↔ y 0 + y 1 - ww y i + y (C.v a) ≤ 3 := by
  simp only [rowOf,ha,hi,and_self,ite_true,Option.some.injEq] at e
  subst r
  simp [Ineq.Holds,Form.ev_append,evalW C y hn,Form.ev_cons,show Form.ev [] y=0 from rfl,sub_eq_add_neg,add_assoc]

theorem shapeSub {j : ℕ} (e : rowOf C (.sub i j) = some r)
    (h : ∀ a < C.n, ∀ b < C.n, ww y ((a+b)%C.n) ≤ ww y a + ww y b) :
    r.Holds y := by
  simp only [rowOf] at e
  split at e
  · rename_i hi
    rcases hi with ⟨h1,hij,hj,hne⟩
    have h0 := h i (by omega) j hj
    by_cases lt : i+j < C.n
    · rw [Nat.mod_eq_of_lt lt] at h0
      simp only [ww,ite_eq_right (show i ≠ 0 by omega),ite_eq_right (show j ≠ 0 by omega),
        ite_eq_right (show i+j ≠ 0 by omega)] at h0
      rw [ite_eq_left lt, Option.some.injEq] at e
      subst r
      by_cases h' : i = j
      · subst j; simp [Ineq.Holds,Form.ev];linarith
      · simp [Ineq.Holds,Form.ev,h'];linarith
    · rw [Nat.mod_eq_sub_mod (by omega),Nat.mod_eq_of_lt (by omega)] at h0
      simp only [ww,ite_eq_right (show i ≠ 0 by omega),ite_eq_right (show j ≠ 0 by omega),
        ite_eq_right (show i+j-C.n ≠ 0 by omega)] at h0
      rw [ite_eq_right lt, Option.some.injEq] at e
      subst r
      by_cases h' : i = j
      · subst j; simp [Ineq.Holds,Form.ev];linarith
      · simp [Ineq.Holds,Form.ev,h'];linarith
  · contradiction
end Shortcut.W8T.R8General.LB.Three
