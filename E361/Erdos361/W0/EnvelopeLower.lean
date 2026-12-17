module
public import Erdos361.W0.Foundations

@[expose] public section


noncomputable section
open MeasureTheory Set
namespace Erdos361.W0EnvelopeLower
open Erdos361.W0Contract
open Erdos361.W0Foundations

/-- Any finite family of disjoint intervals inside a gamma prefix supplies a
kernel-checked lower bound for the supremum. No claimed envelope formula is used. -/
theorem intervals_le_envelope {n : ℕ} (k : ℕ) {d : ℝ} (hd : 0 ≤ d)
    (L U : Fin n → ℝ)
    (hL : ∀ i, 0 ≤ L i) (hLU : ∀ i, L i ≤ U i) (hU : ∀ i, U i ≤ d)
    (hΓ : ∀ i, Set.Ioo (L i) (U i) ⊆ gamma k)
    (hdis : Pairwise (fun i j => Disjoint (Set.Ioo (L i) (U i)) (Set.Ioo (L j) (U j)))) :
    (∑ i, (U i - L i)) ≤ envelope d := by
  have hsub : (⋃ i, Set.Ioo (L i) (U i)) ⊆ gamma k ∩ Set.Icc 0 d := by
    intro t ht
    obtain ⟨i,hi⟩ := Set.mem_iUnion.mp ht
    exact ⟨hΓ i hi, (hL i).trans hi.1.le, hi.2.le.trans (hU i)⟩
  have hv : volume (⋃ i, Set.Ioo (L i) (U i)) =
      ENNReal.ofReal (∑ i, (U i - L i)) := by
    rw [measure_iUnion hdis (fun _ => measurableSet_Ioo), tsum_fintype]
    simp_rw [Real.volume_Ioo]
    exact (ENNReal.ofReal_sum_of_nonneg (fun i _ => sub_nonneg.mpr (hLU i))).symm
  have hm := ENNReal.toReal_mono (intervalMass_lt_top (gamma k) d).ne (measure_mono hsub)
  rw [hv, ENNReal.toReal_ofReal (Finset.sum_nonneg (fun i _ => sub_nonneg.mpr (hLU i)))] at hm
  exact hm.trans (le_csSup (envelope_bddAbove d hd) ⟨k,rfl⟩)

end Erdos361.W0EnvelopeLower
