module
public import LocalPayment.Dense
public import Mathlib.GroupTheory.QuotientGroup.Basic
public import Mathlib.GroupTheory.Coset.Card

@[expose] public section


noncomputable section
open MeasureTheory Set
namespace Erdos361.LocalQuotient
open Erdos361.W0Contract Erdos361.ZeroFibre Erdos361.BearingGap
variable {Q : Type*} [Fintype Q] [AddCommGroup Q]
variable {Ω : Q → Set ℝ} {nu : Q}

theorem fiber_add_zero (hΩ : TargetAdmissible Ω nu) {h : Q}
    (hh : h∈zeroTimes hΩ) (g : Q) : Ω (g+h)=Ω g := by
  ext t
  constructor
  · intro ht
    have hneg : (0:ℝ)∈Ω (-h) := (zeroTimes hΩ).neg_mem hh
    simpa using hΩ.additive (g+h) (-h) t 0 ht hneg
  · intro ht
    simpa using hΩ.additive g h t 0 ht hh

instance quotientFintype (hΩ : TargetAdmissible Ω nu) : Fintype (Q ⧸ zeroTimes hΩ) :=
  Fintype.ofFinite _

instance subgroupFintype (hΩ : TargetAdmissible Ω nu) : Fintype (zeroTimes hΩ) :=
  Fintype.ofFinite _

def quotientFiber (hΩ : TargetAdmissible Ω nu) (c : Q ⧸ zeroTimes hΩ) : Set ℝ :=
  {t | ∃ g : Q, QuotientAddGroup.mk' (zeroTimes hΩ) g = c ∧ t ∈ Ω g}

@[simp] theorem quotientFiber_mk (hΩ : TargetAdmissible Ω nu) (g : Q) :
    quotientFiber hΩ (QuotientAddGroup.mk' (zeroTimes hΩ) g) = Ω g := by
  ext t
  constructor
  · rintro ⟨h,hq,ht⟩
    obtain ⟨z,hz,hzg⟩ := (QuotientAddGroup.mk'_eq_mk' (zeroTimes hΩ)).mp hq
    rw [← hzg, fiber_add_zero hΩ hz]
    exact ht
  · intro ht
    exact ⟨g,rfl,ht⟩

theorem quotient_admissible (hΩ : TargetAdmissible Ω nu) :
    TargetAdmissible (quotientFiber hΩ) (QuotientAddGroup.mk' (zeroTimes hΩ) nu) where
  nonnegative := by
    rintro c t ⟨g,_,ht⟩
    exact hΩ.nonnegative g t ht
  closed := by
    intro c
    obtain ⟨g,rfl⟩ := QuotientAddGroup.mk'_surjective (zeroTimes hΩ) c
    rw [quotientFiber_mk]
    exact hΩ.closed g
  origin := by
    exact ⟨0, map_zero _, hΩ.origin⟩
  additive := by
    rintro c e s t ⟨g,hg,hs⟩ ⟨h,hh,ht⟩
    refine ⟨g+h,?_,hΩ.additive g h s t hs ht⟩
    rw [map_add,hg,hh]
  avoids := by
    intro ht
    rw [quotientFiber_mk hΩ nu] at ht
    exact hΩ.avoids ht

/-- After quotienting, the only zero-time label is the identity. -/
theorem quotient_zero_iff (hΩ : TargetAdmissible Ω nu) (c : Q ⧸ zeroTimes hΩ) :
    0 ∈ quotientFiber hΩ c ↔ c = 0 := by
  constructor
  · rintro ⟨g,hg,ht⟩
    rw [← hg]
    exact (QuotientAddGroup.eq_zero_iff g).mpr ht
  · rintro rfl
    exact (quotient_admissible hΩ).origin

/-- A concrete decomposition whose quotient coordinate is definitionally the original class. -/
def decomposition (hΩ : TargetAdmissible Ω nu) : Q ≃ (Q ⧸ zeroTimes hΩ) × zeroTimes hΩ :=
  AddSubgroup.addGroupEquivQuotientProdAddSubgroup

@[simp] theorem decomposition_fst (hΩ : TargetAdmissible Ω nu) (g : Q) :
    (decomposition hΩ g).1 = QuotientAddGroup.mk' (zeroTimes hΩ) g := rfl

/-- Taking the zero-time quotient preserves the normalized mass exactly. -/
theorem quotient_mass (hΩ : TargetAdmissible Ω nu) (d : ℝ) :
    prefixMass (quotientFiber hΩ) d = prefixMass Ω d := by
  classical
  let H := zeroTimes hΩ
  have hsum : (∑ g : Q, intervalMass (Ω g) d) =
      (Fintype.card H : ℝ) * ∑ c : Q ⧸ H, intervalMass (quotientFiber hΩ c) d := by
    have he := (decomposition hΩ).sum_comp
      (fun p : (Q ⧸ H) × H => intervalMass (quotientFiber hΩ p.1) d)
    simp only [decomposition_fst, quotientFiber_mk] at he
    rw [he, Fintype.sum_prod_type]
    simp only [Finset.sum_const, nsmul_eq_mul, Finset.card_univ]
    rw [← Finset.mul_sum]
  have hcard : Fintype.card Q = Fintype.card (Q ⧸ H) * Fintype.card H := by
    rw [Fintype.card_congr (decomposition hΩ), Fintype.card_prod]
  have hH : (Fintype.card H : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  unfold prefixMass
  rw [hsum,hcard,Nat.cast_mul]
  field_simp
  dsimp [H]
  ring

end Erdos361.LocalQuotient
