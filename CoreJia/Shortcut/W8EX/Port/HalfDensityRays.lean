module
-- W8EX port: verbatim copy of `CoreJia.HalfDensityRays` (port436), module/namespace renamed (tools/port.py).
public import Shortcut.W8EX.Port.DenseConductor
public import Mathlib.Algebra.Group.Subgroup.Basic

@[expose] public section

namespace CoreJia
end CoreJia

@[expose] public section


/-! The actual zero-first-time boundary of the dense argument.
An upper family at half density either becomes strictly dense at EVERY larger
cutoff, or every actual label in the closed prefix already occurs at time zero.
In particular, labels appearing only at the right endpoint are retained. -/
noncomputable section
open Set MeasureTheory
open scoped BigOperators
namespace Shortcut.W8EX.CoreJia.HalfDensityRays
open _root_.CoreJia
open Erdos361.W0Contract Erdos361.W0Foundations
open CoreJia.ActualConductor

/-- A closed nonnegative upper fibre which contains the cutoff is an actual
closed ray with an attained nonnegative starting point. -/
theorem upper_fibre_ray (A : Set ℝ) (hc : IsClosed A)
    (hnonneg : ∀ t ∈ A, 0 ≤ t) (hu : IsUpperSet A)
    {d : ℝ} (hd : d ∈ A) :
    ∃ a : ℝ, 0 ≤ a ∧ a ≤ d ∧ a ∈ A ∧ A = Ici a := by
  have hb : BddBelow A := ⟨0, hnonneg⟩
  have hm := hc.isLeast_csInf ⟨d, hd⟩ hb
  refine ⟨sInf A, hnonneg _ hm.1, hm.2 hd, hm.1, ?_⟩
  ext t
  exact ⟨fun ht => hm.2 ht, fun ht => hu ht hm.1⟩

/-- Exact original mass of an active closed ray. -/
theorem intervalMass_ray {a d : ℝ} (ha : 0 ≤ a) (had : a ≤ d) :
    intervalMass (Ici a) d = d-a := by
  have he : Ici a ∩ Icc 0 d = Icc a d := by
    ext t
    constructor
    · exact fun h => ⟨h.1, h.2.2⟩
    · exact fun h => ⟨h.1, ha.trans h.1, h.2⟩
  rw [intervalMass, he, Real.volume_Icc, ENNReal.toReal_ofReal (sub_nonneg.mpr had)]

/-- A cutoff which is absent from an upper fibre has no earlier actual point. -/
theorem intervalMass_of_not_cutoff (A : Set ℝ) (hu : IsUpperSet A)
    {d : ℝ} (hd : d ∉ A) : intervalMass A d = 0 := by
  have he : A ∩ Icc 0 d = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro t ht
    exact hd (hu ht.2.2 ht.1)
  simp [intervalMass, he]

/-- The exact half-density boundary, expressed using actual closed-prefix
support, not positive-measure support. No subgroup is silently saturated. -/
theorem half_density_upper_dichotomy {Q : Type*} [Fintype Q] [AddCommGroup Q]
    (D : Q → Set ℝ) (hc : ∀ g, IsClosed (D g))
    (hnonneg : ∀ g t, t ∈ D g → 0 ≤ t) (hu : ∀ g, IsUpperSet (D g))
    {d : ℝ} (hd : 0 < d) (hm : d/2 ≤ prefixMass D d) :
    (∀ e : ℝ, d < e → e/2 < prefixMass D e) ∨
    (∀ g : Q, d ∈ D g → (0 : ℝ) ∈ D g) := by
  classical
  by_cases hflat : ∀ g : Q, d ∈ D g → (0 : ℝ) ∈ D g
  · exact Or.inr hflat
  · left
    push Not at hflat
    obtain ⟨g0, hg0, hz0⟩ := hflat
    let w : Q → ℝ := fun g => if d ∈ D g then 1 else 0
    let c : ℝ := (∑ g : Q, w g) / Fintype.card Q
    have hcap (g : Q) : intervalMass (D g) d ≤ w g*d := by
      by_cases hg : d ∈ D g
      · simpa only [w, ite_eq_left hg, one_mul] using intervalMass_le_self (D g) hd.le
      · simp [w, hg, intervalMass_of_not_cutoff (D g) (hu g) hg]
    have hstrict : intervalMass (D g0) d < w g0*d := by
      obtain ⟨a, ha0, had, haD, he⟩ := upper_fibre_ray (D g0) (hc g0) (hnonneg g0) (hu g0) hg0
      have ha : 0 < a := lt_of_le_of_ne ha0 (by intro h; exact hz0 (h.symm ▸ haD))
      rw [he, intervalMass_ray ha0 had]
      simp only [w, ite_eq_left hg0, one_mul]
      linarith
    have hsum : (∑ g : Q, intervalMass (D g) d) < (∑ g : Q, w g)*d := by
      have hh := Finset.sum_lt_sum (s := Finset.univ) (fun g _ => hcap g)
        ⟨g0, Finset.mem_univ _, hstrict⟩
      simpa only [Finset.sum_mul] using hh
    have hcd : prefixMass D d < c*d := by
      unfold prefixMass c
      calc
        (∑ g : Q, intervalMass (D g) d) / Fintype.card Q
            < ((∑ g : Q, w g)*d) / Fintype.card Q :=
          (div_lt_div_iff_of_pos_right (card_pos' : (0 : ℝ) < Fintype.card Q)).mpr hsum
        _ = ((∑ g : Q, w g) / Fintype.card Q)*d := by ring
    have hc2 : 1/2 < c := by nlinarith
    intro e hde
    have hinc (g : Q) :
        intervalMass (D g) d + w g*(e-d) ≤ intervalMass (D g) e := by
      by_cases hg : d ∈ D g
      · obtain ⟨a, ha0, had, _, he⟩ :=
          upper_fibre_ray (D g) (hc g) (hnonneg g) (hu g) hg
        rw [he, intervalMass_ray ha0 had, intervalMass_ray ha0 (had.trans hde.le)]
        simp only [w, ite_eq_left hg, one_mul]
        linarith
      · simpa only [w, ite_eq_right hg, zero_mul, add_zero] using
          intervalMass_mono (D g) hde.le
    have htotal : prefixMass D d + c*(e-d) ≤ prefixMass D e := by
      have hh := Finset.sum_le_sum (s := Finset.univ) (fun g _ => hinc g)
      rw [Finset.sum_add_distrib, ← Finset.sum_mul] at hh
      have hh' := (div_le_div_iff_of_pos_right
        (card_pos' : (0 : ℝ) < Fintype.card Q)).mpr hh
      unfold prefixMass c
      convert hh' using 1
      ring
    have : e/2 < prefixMass D d + c*(e-d) := by nlinarith
    exact this.trans_le htotal

/-- The actual time-zero labels form a subgroup of the ORIGINAL finite group. -/
def zeroLabels {Q : Type*} [Fintype Q] [AddCommGroup Q]
    (D : Q → Set ℝ) (hzero : (0 : ℝ) ∈ D 0)
    (hadd : ∀ i j s t, s ∈ D i → t ∈ D j → s+t ∈ D (i+j)) : AddSubgroup Q where
  carrier := {g | (0 : ℝ) ∈ D g}
  zero_mem' := hzero
  add_mem' := by
    intro g h hg hh
    simpa using hadd g h 0 0 hg hh
  neg_mem' := by
    intro g hg
    change (0 : ℝ) ∈ D (-g)
    have hc : 1 ≤ Fintype.card Q := Fintype.card_pos
    have he : (Fintype.card Q-1) • g = -g := by
      apply eq_neg_iff_add_eq_zero.mpr
      rw [← succ_nsmul, Nat.sub_add_cancel hc]
      simp
    have hw := multiple_mem hzero hadd hg (Fintype.card Q-1)
    simpa only [he, mul_zero] using hw

end Shortcut.W8EX.CoreJia.HalfDensityRays

