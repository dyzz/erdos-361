module
public import A5H.Freiman

@[expose] public section


set_option autoImplicit false
noncomputable section
open scoped Pointwise Classical
namespace Erdos361.A5Low
open Erdos361.A5H

def sums {G : Type*} [AddCommMonoid G] [DecidableEq G] (A : Finset G) : ℕ → Finset G
  | 0 => {0}
  | n+1 => sums A n + A

@[simp] theorem sums_zero {G : Type*} [AddCommMonoid G] [DecidableEq G] (A : Finset G) :
    sums A 0={0} := rfl
@[simp] theorem sums_succ {G : Type*} [AddCommMonoid G] [DecidableEq G] (A : Finset G) (n : ℕ) :
    sums A (n+1)=sums A n+A := rfl
@[simp] theorem sums_one {G : Type*} [AddCommMonoid G] [DecidableEq G] (A : Finset G) :
    sums A 1=A := by change (0 : Finset G)+A=A;exact zero_add A

theorem sums_add {G : Type*} [AddCommMonoid G] [DecidableEq G] (A : Finset G) (i j : ℕ) :
    sums A (i+j)=sums A i+sums A j := by
  induction j with
  | zero => change sums A i=sums A i+0;exact (add_zero _).symm
  | succ j ih => simp only [Nat.add_succ,sums_succ,ih,add_assoc]

theorem zero_mem_sums {G : Type*} [AddCommMonoid G] [DecidableEq G] {A : Finset G}
    (h0 : 0∈A) (n : ℕ) : 0∈sums A n := by
  induction n with
  | zero => simp
  | succ n ih => simpa using Finset.add_mem_add ih h0

theorem sums_image {G R : Type*} [AddCommMonoid G] [AddCommMonoid R]
    [DecidableEq G] [DecidableEq R] (f : G →+ R) (A : Finset G) (n : ℕ) :
    (sums A n).image f=sums (A.image f) n := by
  induction n with
  | zero => simp
  | succ n ih => rw [sums_succ,sums_succ,Finset.image_add,ih]


theorem mem_sums_word {G : Type*} [AddCommMonoid G] [DecidableEq G]
    {A : Finset G} {n : ℕ} {z : G} (hz : z∈sums A n) :
    ∃ w : List G,w.length=n ∧ (∀ a∈w,a∈A) ∧ w.sum=z := by
  induction n generalizing z with
  | zero =>
    have hz0 : z=0 := by simpa using hz
    subst z
    exact ⟨[],rfl,by simp,rfl⟩
  | succ n ih =>
    obtain ⟨a,ha,b,hb,rfl⟩ := Finset.mem_add.mp hz
    obtain ⟨w,hw,hA,hs⟩ := ih ha
    refine ⟨w++[b],by simp [hw],?_,by simp [hs]⟩
    intro c hc
    rcases List.mem_append.mp hc with hc | hc
    · exact hA c hc
    · simpa using (List.mem_singleton.mp hc) ▸ hb

end Erdos361.A5Low
