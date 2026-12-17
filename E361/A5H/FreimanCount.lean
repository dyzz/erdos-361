module
public import A5H.IntegerDivisor
public import Mathlib.Algebra.Group.Pointwise.Finset.Basic

@[expose] public section


set_option autoImplicit false
noncomputable section
open scoped Pointwise
namespace Erdos361.A5H

theorem card_image_gain {α β : Type*} [DecidableEq α] [DecidableEq β]
    (f : α → β) {X Y : Finset α} (hYX : Y⊆X) :
    (X.image f).card+Y.card≤X.card+(Y.image f).card := by
  have hs : X.image f⊆Y.image f∪(X\Y).image f := by
    intro b hb
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hb
    by_cases hy : a∈Y
    · exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨a,hy,rfl⟩)
    · exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨a,Finset.mem_sdiff.mpr ⟨ha,hy⟩,rfl⟩)
  have hh := (Finset.card_le_card hs).trans (Finset.card_union_le _ _)
  have hi := Finset.card_image_le (s := X\Y) (f := f)
  have hd := Finset.card_sdiff_add_card_eq_card hYX
  omega

theorem integer_sum_growth (A B : Finset ℤ) (hA : A.Nonempty) (hB : B.Nonempty) :
    A.card+B.card≤(A+B).card+1 := by
  let a := A.max' hA
  let b := B.min' hB
  let L := A.image (fun x => x+b)
  let R := B.image (fun y => a+y)
  have hcL : L.card=A.card := Finset.card_image_of_injective _ (by
    intro x y h;exact add_right_cancel h)
  have hcR : R.card=B.card := Finset.card_image_of_injective _ (by
    intro x y h;exact add_left_cancel h)
  have hi : L∩R⊆{a+b} := by
    intro t ht
    obtain ⟨x,hx,hxt⟩ := Finset.mem_image.mp (Finset.mem_inter.mp ht).1
    obtain ⟨y,hy,hyt⟩ := Finset.mem_image.mp (Finset.mem_inter.mp ht).2
    have hxa : x≤a := Finset.le_max' A x hx
    have hby : b≤y := Finset.min'_le B y hy
    simp only [Finset.mem_singleton]
    omega
  have hs : L∪R⊆A+B := by
    intro t ht
    rcases Finset.mem_union.mp ht with ht | ht
    · obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp ht
      exact Finset.add_mem_add hx (Finset.min'_mem B hB)
    · obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp ht
      exact Finset.add_mem_add (Finset.max'_mem A hA) hy
  have hh := Finset.card_union_add_card_inter L R
  have hb := Finset.card_le_card hi
  have hu := Finset.card_le_card hs
  simp only [Finset.card_singleton] at hb
  omega

end Erdos361.A5H
