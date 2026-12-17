module
public import Erdos361.Paper.UpperCoprime

@[expose] public section


/-!
# §9: the relative bound in the upper window (`prop:up-relative6`)

For `ν ∈ 6G` and an admissible budget `B` on `1/3 ≤ d ≤ 1/2`,
`R⁺_G(ν;d) ≤ max B (d/2 - 1/9)`: induction along subgroups of order 3, with `order_three` applied
to the layers of a source and of its safe part.
-/

set_option autoImplicit false
noncomputable section
open Set MeasureTheory
open Erdos361.Final Erdos361.W0Contract
open CoreJiaR7 (RelSource InMul relSup safe)
open CoreJiaR7Counted
open Shortcut.W8UP

namespace Erdos361.Paper

/-- One step along a subgroup of order 3. -/
theorem three_kernel {G H : Type} [AddCommGroup G] [Fintype G] [AddCommGroup H] [Fintype H]
    {π : G →+ H} (hπ : Function.Surjective π) (hk : Nat.card π.ker = 3) {ν : G} (hν : InMul 3 ν)
    {d B : ℝ} (hL : UpLow d B) (hB9 : d / 2 - 1 / 9 ≤ B) (hH : relSup (π ν) d ≤ B) :
    relSup ν d ≤ B := by
  have hd0 := hL.d_pos
  have hB0 := hL.B_pos
  have hd2 := hL.d_le
  refine relSup_le hB0.le fun M hM hJ => ?_
  by_contra hcon
  push Not at hcon
  have hp : (Nat.card π.ker).Prime := by rw [hk]; norm_num
  have hex := exact_S (d := d) (η := ν) hπ hM
  rw [hk] at hex
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.cast_ofNat] at hex
  have hb : 2 * B < L π M d 0 := by
    by_contra hn
    push Not at hn
    have := qt hπ hM (η := ν) hd0.le (by linarith)
    have := max_le (by linarith : 2 * relSup (π ν) d ≤ 2 * B) hn
    linarith
  obtain ⟨ξ, hξ⟩ := hν
  have hsafe : ∀ g g' (s u : ℝ), s ∈ safe M ν g → u ∈ M g' → s + u ∈ safe M ν (g + g') :=
    fun g g' s u hs hu => CoreJiaR7.safe_add hM hs hu
  have h := order_three (layer_rel hM hp) hL (α := π ν) (ξ := π ξ)
    (label_of_relSup hd0.le hH (by unfold L at hb; linarith)) hb
    (E := fun j => layer π M j) (Y := fun j => layer π (safe M ν) j)
    (fun j => layer_closed π hM.closed j) (layer_measurable π (safe_measurable hM))
    (fun j => layer_succ_subset π M j) (fun j => layer_succ_subset π _ j)
    (fun j => layer_mono_source π (CoreJiaR7.safe_subset M ν) j)
    (fun j => layer_anti π M (Nat.zero_le j))
    (fun i j hij g h s t hs ht => by
      rw [add_comm s t, add_comm g h]
      exact safe_top hp hM (by rw [hk]; omega) ht hs)
    (fun g h k s t r hs ht hr => safe_top3 hp hM (by rw [hk]) hs ht hr)
    (fun q s t hs ht hst => short_point hM hp.pos (g₁ := ξ) (by rw [hk]; exact hξ) ht (by
      rw [hk, Nat.cast_ofNat, show (1 : ℝ) / 3 - t = s by linarith, sub_sub_cancel]
      exact hs))
    rfl rfl rfl rfl rfl rfl (V0_pos hπ hM hJ) (by unfold L V at hex; linarith)
  obtain ⟨-, -, -, -, hΘ, -⟩ := h
  unfold L V at hex
  linarith

/-- **Relative bound** (`prop:up-relative6`). -/
theorem relSup_six (hS : ScalarRelative) (hU : UpperKernel) {d B : ℝ} (hd1 : 1 / 3 ≤ d)
    (hd2 : d ≤ 1 / 2) : ∀ (N : ℕ) (G : Type) [AddCommGroup G] [Fintype G], Fintype.card G = N →
      ∀ ν : G, InMul 6 ν → Pays ν d B → relSup ν d ≤ max B (d / 2 - 1 / 9) := by
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
  intro G _ _ hN ν hν hP
  by_cases h3 : 3 ∣ N
  · obtain ⟨H, _, _, π, hs, hk, he⟩ := exists_kernel (G := G) Nat.prime_three (hN ▸ h3)
    have hposH : 0 < Fintype.card H := Fintype.card_pos_iff.mpr ⟨0⟩
    refine three_kernel hs hk (inMul_six_three hν)
      ((upLow_of_env hd1 hd2 hP.env).mono (le_max_left _ _)) (le_max_right _ _) ?_
    exact ih _ (by omega) H rfl (π ν) (CoreJiaR7.inMul_map π hν) (hP.map π hs)
  · exact (relSup_coprime_three hS hU hd1 hd2 N G hN h3 ν (inMul_six_two hν) hP).trans
      (le_max_left _ _)

end Erdos361.Paper
end

#print axioms Erdos361.Paper.relSup_six
