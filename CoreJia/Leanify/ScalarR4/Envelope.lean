module
public import Leanify.Exit3.ExitSource

@[expose] public section


/-!
# ScalarR4 · Envelope: lower bounds `2E ≥ B` from the bands `M₃, M₅, M₇, M₂`

`gamma k` is the band `M_{k+1}` (open intervals `((j+1)/(k+2), (j+1)/(k+1))`), and
`envelope d ≥ |gamma k ∩ [0,d]|` (`Leanify.Exit3.le_envelope`).  UNIFIED_PROOF §8.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set

namespace Leanify.ScalarR4
open Erdos361.W0Contract Leanify.Exit3

theorem gamma_mem {k j : ℕ} {t : ℝ}
    (ht : t ∈ Ioo (((j : ℝ) + 1) / ((k : ℝ) + 2)) (((j : ℝ) + 1) / ((k : ℝ) + 1))) :
    t ∈ gamma k := Set.mem_iUnion.mpr ⟨j, ht⟩

/-- `M₃`: `E ≥ 1/12` for `d ≥ 1/3`. -/
theorem envelope_ge_M3 {d : ℝ} (hd : 1 / 3 ≤ d) : 1 / 12 ≤ envelope d := by
  have hS : Ioo (1 / 4 : ℝ) (1 / 3) ⊆ gamma 2 ∩ Icc 0 d := by
    intro t ht
    refine ⟨gamma_mem (j := 0) ?_, by linarith [ht.1], by linarith [ht.2]⟩
    norm_num; exact ht
  have := intervalMass_ge_of_subset hS
  rw [Real.volume_Ioo, ENNReal.toReal_ofReal (by norm_num)] at this
  exact (by norm_num : (1 : ℝ) / 12 = 1 / 3 - 1 / 4) ▸ this.trans (le_envelope (by linarith))

/-- `M₅`: `E ≥ min(d, 2/5) - 3/10` for `d ≥ 1/3`. -/
theorem envelope_ge_M5 {d : ℝ} (hd : 1 / 3 ≤ d) : min d (2 / 5) - 3 / 10 ≤ envelope d := by
  set m := min d (2 / 5) with hm
  have hm1 : m ≤ d := min_le_left _ _
  have hm2 : m ≤ 2 / 5 := min_le_right _ _
  have hm3 : 1 / 3 ≤ m := le_min hd (by norm_num)
  have hS : Ioo (1 / 6 : ℝ) (1 / 5) ∪ Ioo (1 / 3 : ℝ) m ⊆ gamma 4 ∩ Icc 0 d := by
    rintro t (ht | ht)
    · refine ⟨gamma_mem (j := 0) ?_, by linarith [ht.1], by linarith [ht.2]⟩
      norm_num; exact ht
    · refine ⟨gamma_mem (j := 1) ?_, by linarith [ht.1], by linarith [ht.2]⟩
      norm_num; exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hd12 : Disjoint (Ioo (1 / 6 : ℝ) (1 / 5)) (Ioo (1 / 3 : ℝ) m) := by
    rw [Set.disjoint_left]; intro t h1 h2; linarith [h1.2, h2.1]
  have := intervalMass_ge_of_subset hS
  rw [measure_union hd12 measurableSet_Ioo, Real.volume_Ioo, Real.volume_Ioo,
    ← ENNReal.ofReal_add (by norm_num) (by linarith), ENNReal.toReal_ofReal (by linarith)]
    at this
  have := this.trans (le_envelope (k := 4) (by linarith))
  linarith

/-- `M₇`: `E ≥ min(d, 3/7) - 9/28` for `d ≥ 3/8`. -/
theorem envelope_ge_M7 {d : ℝ} (hd : 3 / 8 ≤ d) : min d (3 / 7) - 9 / 28 ≤ envelope d := by
  set m := min d (3 / 7) with hm
  have hm1 : m ≤ d := min_le_left _ _
  have hm2 : m ≤ 3 / 7 := min_le_right _ _
  have hm3 : 3 / 8 ≤ m := le_min hd (by norm_num)
  have hS : Ioo (1 / 8 : ℝ) (1 / 7) ∪ Ioo (1 / 4 : ℝ) (2 / 7) ∪ Ioo (3 / 8 : ℝ) m ⊆
      gamma 6 ∩ Icc 0 d := by
    rintro t ((ht | ht) | ht)
    · refine ⟨gamma_mem (j := 0) ?_, by linarith [ht.1], by linarith [ht.2]⟩
      norm_num; exact ht
    · refine ⟨gamma_mem (j := 1) ?_, by linarith [ht.1], by linarith [ht.2]⟩
      norm_num; exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
    · refine ⟨gamma_mem (j := 2) ?_, by linarith [ht.1], by linarith [ht.2]⟩
      norm_num; exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have d1 : Disjoint (Ioo (1 / 8 : ℝ) (1 / 7) ∪ Ioo (1 / 4 : ℝ) (2 / 7)) (Ioo (3 / 8 : ℝ) m) := by
    rw [Set.disjoint_left]
    rintro t (ht | ht) ht'
    · linarith [ht.2, ht'.1]
    · linarith [ht.2, ht'.1]
  have d2 : Disjoint (Ioo (1 / 8 : ℝ) (1 / 7)) (Ioo (1 / 4 : ℝ) (2 / 7)) := by
    rw [Set.disjoint_left]; intro t h1 h2; linarith [h1.2, h2.1]
  have := intervalMass_ge_of_subset hS
  rw [measure_union d1 measurableSet_Ioo, measure_union d2 measurableSet_Ioo,
    Real.volume_Ioo, Real.volume_Ioo, Real.volume_Ioo,
    ← ENNReal.ofReal_add (by norm_num) (by norm_num),
    ← ENNReal.ofReal_add (by norm_num) (by linarith), ENNReal.toReal_ofReal (by linarith)]
    at this
  have := this.trans (le_envelope (k := 6) (by linarith))
  linarith

end Leanify.ScalarR4
