module
public import Shortcut.W8LOW.WL.RootTargetWindows
public import Mathlib.GroupTheory.Coset.Card

@[expose] public section

@[expose] public section
noncomputable section
open Set MeasureTheory
namespace Shortcut.W8LOW.WL.CoreJiaRootQuotient
open Erdos361.Final Erdos361.W0Contract CoreJiaRootWindows
variable {Q : Type*} [Fintype Q] [AddCommGroup Q] {Ω : Q → Set ℝ} {ν : Q}
def zeroSubgroup (hΩ : TargetAdmissible Ω ν) : AddSubgroup Q where
  carrier := {g | 0 ∈ Ω g}
  zero_mem' := hΩ.origin
  add_mem' := by
    intro g h hg hh
    simpa using hΩ.additive g h 0 0 hg hh
  neg_mem' := by
    intro g hg
    have hm := multiple_mem hΩ hg (Fintype.card Q - 1)
    have hc : 0 < Fintype.card Q := Fintype.card_pos
    have heq : (Fintype.card Q - 1) • g = -g := by
      apply eq_neg_iff_add_eq_zero.mpr
      rw [← succ_nsmul, Nat.sub_one_add_one_eq_of_pos hc]
      exact card_nsmul_eq_zero
    simpa [heq] using hm

/-- Fibers are invariant under translation by zero-time labels. -/
theorem fiber_add_zero (hΩ : TargetAdmissible Ω ν) {h : Q}
    (hh : h ∈ zeroSubgroup hΩ) (g : Q) : Ω (g+h) = Ω g := by
  ext t
  constructor
  · intro ht
    have hneg : (0 : ℝ) ∈ Ω (-h) := (zeroSubgroup hΩ).neg_mem hh
    have hm := hΩ.additive (g+h) (-h) t 0 ht hneg
    simpa using hm
  · intro ht
    simpa using hΩ.additive g h t 0 ht hh

instance quotientFintype (hΩ : TargetAdmissible Ω ν) : Fintype (Q ⧸ zeroSubgroup hΩ) :=
  Fintype.ofFinite _

instance subgroupFintype (hΩ : TargetAdmissible Ω ν) : Fintype (zeroSubgroup hΩ) :=
  Fintype.ofFinite _

def quotientFiber (hΩ : TargetAdmissible Ω ν) (c : Q ⧸ zeroSubgroup hΩ) : Set ℝ :=
  {t | ∃ g : Q, QuotientAddGroup.mk' (zeroSubgroup hΩ) g = c ∧ t ∈ Ω g}

@[simp] theorem quotientFiber_mk (hΩ : TargetAdmissible Ω ν) (g : Q) :
    quotientFiber hΩ (QuotientAddGroup.mk' (zeroSubgroup hΩ) g) = Ω g := by
  ext t
  constructor
  · rintro ⟨h,hq,ht⟩
    obtain ⟨z,hz,hzg⟩ := (QuotientAddGroup.mk'_eq_mk' (zeroSubgroup hΩ)).mp hq
    rw [← hzg, fiber_add_zero hΩ hz]
    exact ht
  · intro ht
    exact ⟨g,rfl,ht⟩



/-- A concrete decomposition whose quotient coordinate is definitionally the original class. -/
def decomposition (hΩ : TargetAdmissible Ω ν) : Q ≃ (Q ⧸ zeroSubgroup hΩ) × zeroSubgroup hΩ :=
  AddSubgroup.addGroupEquivQuotientProdAddSubgroup

@[simp] theorem decomposition_fst (hΩ : TargetAdmissible Ω ν) (g : Q) :
    (decomposition hΩ g).1 = QuotientAddGroup.mk' (zeroSubgroup hΩ) g := rfl



end Shortcut.W8LOW.WL.CoreJiaRootQuotient
