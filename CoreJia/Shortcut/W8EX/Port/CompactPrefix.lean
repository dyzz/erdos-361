module
-- W8EX port: verbatim copy of `CoreJia.CompactPrefix` (port436), module/namespace renamed (tools/port.py).
public import W0Lean.Foundations
public import Mathlib.MeasureTheory.Measure.Regular
public import Mathlib.Topology.Order.Compact

@[expose] public section

namespace CoreJia
end CoreJia
-- cj_merge: transitive imports that the original version of a replaced module brought

@[expose] public section


/-! Compact inner approximation for the original normalized finite-label prefix.
Zero-time points are removed only from auxiliary compact sources. The original
family is unchanged, and its original [0,d] mass is retained in the conclusion.
-/
noncomputable section
open Set MeasureTheory
open scoped BigOperators
namespace Shortcut.W8EX.CoreJia.CompactPrefix
open _root_.CoreJia
open Erdos361.W0Contract Erdos361.W0Foundations

variable {Q : Type*} [Fintype Q] [Nonempty Q]

/-- A simultaneous compact inner approximation in all original fibres. -/
theorem exists_fiber_compact_approx (A : Q → Set ℝ)
    (hA : ∀ g, MeasurableSet (A g)) (d : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ K : Q → Set ℝ,
      (∀ g, K g ⊆ A g ∩ Ioc 0 d) ∧ (∀ g, IsCompact (K g)) ∧
      prefixMass A d ≤ prefixMass K d + ε := by
  let C : Q → Set ℝ := fun g => A g ∩ Ioc 0 d
  have hCm (g : Q) : MeasurableSet (C g) := (hA g).inter measurableSet_Ioc
  have hCf (g : Q) : volume (C g) ≠ ⊤ := by
    apply ne_of_lt
    have h : C g ⊆ A g ∩ Icc 0 d := by
      intro t ht
      exact ⟨ht.1, ht.2.1.le, ht.2.2⟩
    exact (measure_mono h).trans_lt (intervalMass_lt_top (A g) d)
  have hex (g : Q) := (hCm g).exists_isCompact_lt_add (hCf g)
    (ne_of_gt (ENNReal.ofReal_pos.mpr hε))
  choose K hKC hKcompact hKmass using hex
  refine ⟨K, hKC, hKcompact, ?_⟩
  have hq (g : Q) : intervalMass (A g) d ≤ intervalMass (K g) d + ε := by
    have hKf : volume (K g) ≠ ⊤ := ne_of_lt
      ((measure_mono (hKC g)).trans_lt (lt_top_iff_ne_top.mpr (hCf g)))
    have hCvol : volume (C g) = volume (A g ∩ Icc 0 d) :=
      measure_congr (.inter .rfl Ioc_ae_eq_Icc)
    have hKwindow : K g ∩ Icc 0 d = K g := by
      apply Set.inter_eq_left.mpr
      intro t ht
      have h := hKC g ht
      exact ⟨h.2.1.le, h.2.2⟩
    have h := ENNReal.toReal_mono
      (ENNReal.add_ne_top.mpr ⟨hKf, ENNReal.ofReal_ne_top⟩) (hKmass g).le
    rw [ENNReal.toReal_add hKf ENNReal.ofReal_ne_top,
      ENNReal.toReal_ofReal hε.le, hCvol] at h
    simpa only [intervalMass, hKwindow] using h
  have hsum := Finset.sum_le_sum (fun g (_ : g ∈ (Finset.univ : Finset Q)) => hq g)
  simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul] at hsum
  have hn : (0 : ℝ) < Fintype.card Q := by exact_mod_cast Fintype.card_pos
  unfold prefixMass
  calc
    (∑ g : Q, intervalMass (A g) d) / (Fintype.card Q : ℝ)
      ≤ ((∑ g : Q, intervalMass (K g) d) +
          (Fintype.card Q : ℝ) * ε) / (Fintype.card Q : ℝ) :=
      div_le_div_of_nonneg_right hsum hn.le
    _ = (∑ g : Q, intervalMass (K g) d) / (Fintype.card Q : ℝ) + ε := by
      field_simp [ne_of_gt hn]

/-- The finite fibre approximation is one compact labelled source with one
strictly positive lower time bound, suitable for a single closed completion. -/
theorem exists_compact_positive_approx [TopologicalSpace Q]
    (A : Q → Set ℝ) (hA : ∀ g, MeasurableSet (A g)) (d : ℝ)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (K : Set (ℝ × Q)) (a : ℝ), IsCompact K ∧ 0 < a ∧
      (∀ p ∈ K, a ≤ p.1) ∧ (∀ p ∈ K, p.1 ∈ A p.2 ∧ p.1 ≤ d) ∧
      prefixMass A d ≤ prefixMass (fun g => {t | (t, g) ∈ K}) d + ε := by
  obtain ⟨F, hFA, hFc, hFm⟩ := exists_fiber_compact_approx A hA d hε
  let K : Set (ℝ × Q) := {p | p.1 ∈ F p.2}
  have hKeq : K = ⋃ g : Q, (fun t : ℝ => (t, g)) '' F g := by
    ext p
    constructor
    · intro hp
      exact Set.mem_iUnion.mpr ⟨p.2, Set.mem_image_of_mem (fun t : ℝ => (t, p.2)) hp⟩
    · intro hp
      obtain ⟨g, t, ht, hp⟩ := Set.mem_iUnion.mp hp
      rw [← hp]
      exact ht
  have hKc : IsCompact K := by
    rw [hKeq]
    exact isCompact_iUnion fun g => (hFc g).image (continuous_id.prodMk continuous_const)
  obtain ⟨a, ha, hKa⟩ := hKc.exists_forall_le' continuous_fst.continuousOn
    (show ∀ p ∈ K, (0 : ℝ) < p.1 from fun p hp => (hFA p.2 hp).2.1)
  exact ⟨K, a, hKc, ha, hKa, fun p hp => ⟨(hFA p.2 hp).1, (hFA p.2 hp).2.2⟩, hFm⟩

end Shortcut.W8EX.CoreJia.CompactPrefix
