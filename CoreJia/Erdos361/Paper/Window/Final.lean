module
public import Erdos361.Paper.Window.Close
public import Erdos361.Paper.Window.Low
public import Erdos361.Paper.Window.Many
public import Erdos361.Paper.Window.FrontTwo
public import Erdos361.Paper.Window.FrontThree
public import Erdos361.Paper.Window.BackTwo
public import Erdos361.Paper.Window.BackThree
public import Erdos361.Paper.Window.SixThree
public import Erdos361.Paper.Window.SixFour

@[expose] public section


/-!
# §5: the window lemma and formula (U)

All corners are proved: `corners` for a completed family, `corners_envelope` for the interval
staircase itself (formula (U)), `w0` the zero-target theorem for every finite abelian group.
-/

set_option autoImplicit false
noncomputable section
open Erdos361.W0Contract Erdos361.W0Foundations
namespace Erdos361.Paper.Window

private theorem hZ (L a : ℝ) (G : ℝ → ℝ) (T : Set ℝ) (h : Win L a G T) : Z2 L a G := h.z2

private theorem split {P : ℕ → Prop} {K : ℕ} (hlow : ∀ N, 2 ≤ N → N < K → P N)
    (hbig : ∀ N, K ≤ N → P N) (N : ℕ) (hN : 2 ≤ N) : P N :=
  (lt_or_ge N K).elim (hlow N hN) (hbig N)

/-- Every corner bound holds for every completed family. -/
theorem corners {a : ℝ} {G : ℝ → ℝ} {T : Set ℝ} (h : Win 1 a G T) : Corners G := by
  refine corners_of_rows ?_ ?_ ?_ ?_ ?_ ?_ h (fun d r hr h0 _ hda => single_band h hr h0 hda)
    (low_corners h)
  · refine split (K := 3) (fun N h1 h2 => ?_) (many1 hZ)
    obtain rfl : N = 2 := by omega
    exact front_two_1
  · refine split (K := 4) (fun N h1 h2 => ?_) (many2 hZ)
    obtain rfl | rfl : N = 2 ∨ N = 3 := by omega
    exacts [front_two_2, front_three_2 hZ]
  · refine split (K := 5) (fun N h1 h2 => ?_) (many3 hZ)
    obtain rfl | rfl | rfl : N = 2 ∨ N = 3 ∨ N = 4 := by omega
    exacts [front_two_3, front_three_3 hZ, front_four_3 hZ]
  · refine split (K := 4) (fun N h1 h2 => ?_) (many4 hZ)
    obtain rfl | rfl : N = 2 ∨ N = 3 := by omega
    exacts [back_two_4, back_three_4]
  · refine split (K := 4) (fun N h1 h2 => ?_) (many5 hZ)
    obtain rfl | rfl : N = 2 ∨ N = 3 := by omega
    exacts [back_two_5, back_three_5]
  · refine split (K := 5) (fun N h1 h2 => ?_) (many6 hZ)
    obtain rfl | rfl | rfl : N = 2 ∨ N = 3 ∨ N = 4 := by omega
    exacts [back_two_6, six_three, six_four]

/-! ## The window lemma and formula (U) -/

theorem win_bound {a : ℝ} {G : ℝ → ℝ} {T : Set ℝ} (h : Win 1 a G T) {d : ℝ} (hd : 0 < d)
    (hd2 : d ≤ 1 / 2) : G d ≤ envelope d :=
  (corners h).le_envelope (fun _ _ hxy => h.mono hxy) (fun _ _ hxy => by linarith [h.lip hxy]) hd hd2

section Model
variable {Q : Type*} [Fintype Q] [AddCommGroup Q] {Ω : Q → Set ℝ}

theorem corners_zero {F : ℝ → ℝ} (h : ∀ d, 0 ≤ d → d ≤ 1 / 2 → F d = 0) : Corners F := by
  refine ⟨fun n hn => ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have hn' : (7 : ℝ) ≤ n := by exact_mod_cast hn
    have h1 : (0 : ℝ) < (n - 1) * (n - 2) := mul_pos (by linarith) (by linarith)
    rw [h _ (by positivity) (by rw [div_le_iff₀ h1]; nlinarith)]
    positivity
  all_goals rw [h _ (by norm_num) (by norm_num)]; norm_num

/-- All corners hold for every admissible family. -/
theorem corners_of_model (hΩ : Admissible Ω) : Corners (prefixMass Ω) := by
  have hq := W0QuotientModel.quotient_admissible hΩ
  have hz : ∀ g, (0 : ℝ) ∈ W0QuotientModel.quotientFiber hΩ g → g = 0 :=
    fun g hg => (W0QuotientModel.quotient_zero_iff hΩ g).mp hg
  have key : ∀ F : ℝ → ℝ, Corners F → (∀ d, d ≤ 1 / 2 → prefixMass Ω d = F d) →
      Corners (prefixMass Ω) := by
    intro F hF he
    refine ⟨fun n hn => ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · have hn' : (7 : ℝ) ≤ n := by exact_mod_cast hn
      have h1 : (0 : ℝ) < (n - 1) * (n - 2) := mul_pos (by linarith) (by linarith)
      rw [he _ (by rw [div_le_iff₀ h1]; nlinarith)]
      exact hF.low n hn
    · rw [he _ (by norm_num)]; exact hF.c1
    · rw [he _ (by norm_num)]; exact hF.c2
    · rw [he _ (by norm_num)]; exact hF.c3
    · rw [he _ (by norm_num)]; exact hF.c4
    · rw [he _ (by norm_num)]; exact hF.c5
    · rw [he _ (by norm_num)]; exact hF.c6
  by_cases hne : ∃ g t, t ∈ W0QuotientModel.quotientFiber hΩ g ∧ 0 < t
  · obtain ⟨a, ha, ⟨σ, hroot⟩, hmin⟩ := W0Model.exists_minimum hq hne
    rcases le_or_gt a (1 / 2) with h2 | h2
    · refine key _ (corners (win_of_model hq hz ha hroot h2 hmin)) fun d hd => ?_
      rw [W0Completion.completed_mass hq hd, W0QuotientModel.quotient_mass]
    · refine corners_zero fun d hd0 hd => ?_
      rw [← W0QuotientModel.quotient_mass hΩ]
      exact W0Model.mass_zero_below_minimum hq hmin (hd.trans h2.le)
  · refine corners_zero fun d hd0 hd => ?_
    rw [← W0QuotientModel.quotient_mass hΩ]
    exact W0Model.no_positive_mass_zero hq hne d

/-- §5: the zero-target theorem for every finite abelian label group. -/
theorem w0 : W0 Q := fun Ω hΩ _ hd hd2 =>
  (corners_of_model hΩ).le_envelope (fun _ _ h => prefixMass_mono Ω h)
    (fun _ _ h => by linarith [prefixMass_lipschitz Ω h]) hd hd2

end Model

/-- §2, §5, formula (U): the upper half, at the corners. -/
theorem corners_envelope : Corners envelope := by
  have key : ∀ d B : ℝ, 0 ≤ d → 0 ≤ B →
      (∀ Ω : Unit → Set ℝ, Admissible Ω → prefixMass Ω d ≤ B) → envelope d ≤ B := by
    intro d B hd hB h
    refine (CoreJia.Ordinary.envelope_le_ordinarySup (0 : Unit) hd).trans ?_
    refine csSup_le ⟨0, Or.inl rfl⟩ ?_
    rintro x (rfl | ⟨Ω, hΩ, rfl⟩)
    · exact hB
    · exact h Ω ⟨hΩ.nonnegative, hΩ.closed, hΩ.origin, hΩ.additive, hΩ.avoids⟩
  refine ⟨fun n hn => ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have hn' : (7 : ℝ) ≤ n := by exact_mod_cast hn
    have h1 : (0 : ℝ) < (n - 1) * (n - 2) := mul_pos (by linarith) (by linarith)
    exact key _ _ (by positivity) (by positivity) fun Ω hΩ => (corners_of_model hΩ).low n hn
  · exact key _ _ (by norm_num) (by norm_num) fun Ω hΩ => (corners_of_model hΩ).c1
  · exact key _ _ (by norm_num) (by norm_num) fun Ω hΩ => (corners_of_model hΩ).c2
  · exact key _ _ (by norm_num) (by norm_num) fun Ω hΩ => (corners_of_model hΩ).c3
  · exact key _ _ (by norm_num) (by norm_num) fun Ω hΩ => (corners_of_model hΩ).c4
  · exact key _ _ (by norm_num) (by norm_num) fun Ω hΩ => (corners_of_model hΩ).c5
  · exact key _ _ (by norm_num) (by norm_num) fun Ω hΩ => (corners_of_model hΩ).c6

end Erdos361.Paper.Window
end
