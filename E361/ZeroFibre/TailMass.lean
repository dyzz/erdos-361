module
public import ZeroFibre.ArrivalIntegral
public import W0Lean.MeasuredFibers

@[expose] public section


/-! The short-tail payment now follows from the actual measurable fibers,
finite Kneser, and the socle-target condition. No ArrivalBound assumption. -/
noncomputable section
open Set MeasureTheory
namespace Erdos361.ZeroFibre
open Erdos361.W0Contract Erdos361.W0Foundations Erdos361.W0MeasuredFibers
variable {Q : Type*} [Fintype Q] [AddCommGroup Q] {Ω : Q → Set ℝ} {nu : Q}

theorem density_le_arrival (t : ℝ) :
    density Ω t ≤ (arrivalCount Ω t+1)/(Fintype.card Q : ℝ) := by
  classical
  have hp (g : Q) : occupancy Ω g t ≤ if g ∈ arrivals Ω t then 1 else 0 := by
    by_cases hg : t ∈ Ω g
    · have hm : g ∈ arrivals Ω t := mem_arrivals.mpr ⟨t, hg, le_rfl⟩
      simp [occupancy, hg, hm]
    · simp [occupancy, hg]
      split_ifs <;> norm_num
  have hs := Finset.sum_le_sum (fun g (_ : g ∈ (Finset.univ : Finset Q)) => hp g)
  have he : (∑ g : Q, if g ∈ arrivals Ω t then (1:ℝ) else 0) =
      ((arrivals Ω t).card : ℝ) := by
    rw [Finset.sum_ite_mem]
    simp
  rw [he] at hs
  unfold density arrivalCount
  apply div_le_div_of_nonneg_right _ card_pos'.le
  simpa using hs



end Erdos361.ZeroFibre
