module
public import Erdos361.Paper.UpperMiddle

@[expose] public section


/-!
# §9: the upper window (`thm:upper-window`)

Both assertions, from the relative bound on the trivial group (§6) and the kernels of prime order
`p ≥ 5` (§§7–8).
-/

set_option autoImplicit false
noncomputable section
open Set MeasureTheory
open Erdos361.Final Erdos361.W0Contract
open CoreJiaR7 (InMul relSup)
open Shortcut.W8UP

namespace Erdos361.Paper

/-- A target outside `pG`, `p ≤ 3`: the divisor bound gives `V_G(ν;d) ≤ B`. -/
theorem prefixMass_le_of_not_inMul {G : Type} [AddCommGroup G] [Fintype G] {ν : G} {d B : ℝ}
    (hd : 0 < d) (hd2 : d ≤ 1 / 2) (hP : Pays ν d B) {p : ℕ} (hp : 0 < p) (hp3 : p ≤ 3)
    (hν : ¬ InMul p ν) {Ω : G → Set ℝ} (hΩ : TargetAdmissible Ω ν) : prefixMass Ω d ≤ B := by
  by_cases h : ν ∈ labels Ω d
  · obtain ⟨J, hJ, hi⟩ := exists_avoiding hp hν
    have h0 : (0 : ℝ) < J.index := by
      exact_mod_cast Nat.pos_of_ne_zero J.index_ne_zero_of_finite
    have h1 := third_of_mem hΩ hd hd2 h
    have h2 := div_le_div_of_nonneg_left hd.le h0
      (show (J.index : ℝ) ≤ 3 by exact_mod_cast hi.trans hp3)
    exact h1.trans (h2.trans (hP.index J hJ))
  · exact (CoreJiaOrdinaryThird.support_capacity (labels Ω d) hd.le
      fun g hg => AddSubgroup.subset_closure hg).trans (hP.index _ h)

/-- **Upper window**, ordinary families. -/
theorem upperOrdinary_of_kernel (hS : ScalarRelative) (hU : UpperKernel) : UpperOrdinary := by
  suffices h : ∀ (N : ℕ) (G : Type) [AddCommGroup G] [Fintype G], Fintype.card G = N →
      ∀ (ν : G) (d B : ℝ), 1 / 3 ≤ d → d ≤ 1 / 2 → Pays ν d B →
      ∀ Ω : G → Set ℝ, TargetAdmissible Ω ν → prefixMass Ω d ≤ B by
    intro G _ _ ν d B h1 h2 hP Ω hΩ
    exact h _ G rfl ν d B h1 h2 hP Ω hΩ
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
  intro G _ _ hN ν d B h1 h2 hP Ω hΩ
  have hd0 : 0 < d := by linarith
  by_cases hν2 : InMul 2 ν
  · by_cases hν3 : InMul 3 ν
    · refine upper_middle hS hU (inMul_six hν2 hν3) h1 h2 hP (fun H _ _ σ hσ hlt => ?_) hΩ
      exact ordinarySup_le hP.nonneg
        fun Ω' hΩ' => ih _ (hN ▸ hlt) H rfl (σ ν) d B h1 h2 (hP.map σ hσ) Ω' hΩ'
    · exact prefixMass_le_of_not_inMul hd0 h2 hP (by norm_num) le_rfl hν3 hΩ
  · exact prefixMass_le_of_not_inMul hd0 h2 hP (by norm_num) (by norm_num) hν2 hΩ

/-- **Upper window**, sources with a target in `6G`. -/
theorem upperRelative_of_kernel (hS : ScalarRelative) (hU : UpperKernel) : UpperRelative :=
  fun G _ _ ν _ _ h1 h2 hP h6 => relSup_six hS hU h1 h2 _ G rfl ν h6 hP

end Erdos361.Paper
end

#print axioms Erdos361.Paper.upperOrdinary_of_kernel
#print axioms Erdos361.Paper.upperRelative_of_kernel
