module
public import Erdos361.W0.Model
public import Mathlib.GroupTheory.QuotientGroup.Basic
public import Mathlib.GroupTheory.Coset.Card

@[expose] public section


noncomputable section
open MeasureTheory Set
namespace Erdos361.W0QuotientModel
open Erdos361.W0Contract Erdos361.W0Model
variable {Q : Type*} [Fintype Q] [AddCommGroup Q]
variable {Ω : Q → Set ℝ}

instance quotientFintype (hΩ : Admissible Ω) : Fintype (Q ⧸ zeroSubgroup hΩ) :=
  Fintype.ofFinite _

instance subgroupFintype (hΩ : Admissible Ω) : Fintype (zeroSubgroup hΩ) :=
  Fintype.ofFinite _

def quotientFiber (hΩ : Admissible Ω) (c : Q ⧸ zeroSubgroup hΩ) : Set ℝ :=
  {t | ∃ g : Q, QuotientAddGroup.mk' (zeroSubgroup hΩ) g = c ∧ t ∈ Ω g}

@[simp] theorem quotientFiber_mk (hΩ : Admissible Ω) (g : Q) :
    quotientFiber hΩ (QuotientAddGroup.mk' (zeroSubgroup hΩ) g) = Ω g := by
  ext t
  constructor
  · rintro ⟨h,hq,ht⟩
    obtain ⟨z,hz,hzg⟩ := (QuotientAddGroup.mk'_eq_mk' (zeroSubgroup hΩ)).mp hq
    rw [← hzg, fiber_add_zero hΩ hz]
    exact ht
  · intro ht
    exact ⟨g,rfl,ht⟩

theorem quotient_admissible (hΩ : Admissible Ω) : Admissible (quotientFiber hΩ) where
  nonnegative := by
    rintro c t ⟨g,_,ht⟩
    exact hΩ.nonnegative g t ht
  closed := by
    intro c
    obtain ⟨g,rfl⟩ := QuotientAddGroup.mk'_surjective (zeroSubgroup hΩ) c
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
    have hz : quotientFiber hΩ 0 = Ω 0 := by
      simpa using quotientFiber_mk hΩ 0
    rw [hz] at ht
    exact hΩ.avoids ht

/-- After quotienting, the only zero-time label is the identity. -/
theorem quotient_zero_iff (hΩ : Admissible Ω) (c : Q ⧸ zeroSubgroup hΩ) :
    0 ∈ quotientFiber hΩ c ↔ c = 0 := by
  constructor
  · rintro ⟨g,hg,ht⟩
    rw [← hg]
    exact (QuotientAddGroup.eq_zero_iff g).mpr ht
  · rintro rfl
    exact (quotient_admissible hΩ).origin

/-- A concrete decomposition whose quotient coordinate is definitionally the original class. -/
def decomposition (hΩ : Admissible Ω) : Q ≃ (Q ⧸ zeroSubgroup hΩ) × zeroSubgroup hΩ :=
  AddSubgroup.addGroupEquivQuotientProdAddSubgroup

@[simp] theorem decomposition_fst (hΩ : Admissible Ω) (g : Q) :
    (decomposition hΩ g).1 = QuotientAddGroup.mk' (zeroSubgroup hΩ) g := rfl

/-- Taking the zero-time quotient preserves the normalized mass exactly. -/
theorem quotient_mass (hΩ : Admissible Ω) (d : ℝ) :
    prefixMass (quotientFiber hΩ) d = prefixMass Ω d := by
  classical
  let H := zeroSubgroup hΩ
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

end Erdos361.W0QuotientModel
