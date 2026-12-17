module
public import Erdos361.Paper.Statements
public import Erdos361.Paper.UpperWindow
public import Erdos361.Paper.KernelTwoNum
public import Erdos361.Model.DiscreteBridge
public import Erdos361.Entry.Unified.LowerBound
public import Erdos361.Entry.Unified.Bridges

@[expose] public section


/-!
# Assembly of the main theorem, as in the paper

`erdos361_of_paper`: the kernel statements of §§7–12, the trivial-group bound of §6 and the
discrete inputs of §§1–3 and Appendix A imply the asymptotic formula.

* `lowRelative_of_kernels`: the induction on the group order of §10, peeling a kernel of order the
  smallest prime factor;
* `cyclicUpper_of_paper`: Theorem 3 (upper bound) on `ZMod q`.
-/

set_option autoImplicit false
noncomputable section
open Erdos361.Final Erdos361.W0Contract
open CoreJiaR7 (InMul relSup RelSource safe)
open CoreJiaR7Counted (L V)
open Shortcut.W8UP

namespace Erdos361.Paper

/-! ## §10: the induction -/

theorem lowRelative_of_kernels (hS : ScalarRelative) (hR : UpperRelative)
    (h2 : LowKernelTwo) (h3 : LowKernelThree)
    (h57 : LowKernelFiveSeven) (h11 : LowKernelLarge) : LowRelative := by
  suffices h : ∀ (N : ℕ) (G : Type) [AddCommGroup G] [Fintype G],
      Fintype.card G = N → ∀ (ν : G) (d B : ℝ), 0 < d → d < 1 / 3 → Pays ν d B → relSup ν d ≤ B by
    intro G _ _ ν d B h0 h1 hP
    exact h _ G rfl ν d B h0 h1 hP
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
  intro G _ _ hN ν d B hd0 hd1 hP
  by_cases hN1 : N = 1
  · exact ((relSup_le_unit (hN.trans hN1) ν hd0.le).trans (hS d hd0 (by linarith))).trans hP.env
  have hp : N.minFac.Prime := Nat.minFac_prime hN1
  obtain ⟨H, _, _, π, hs, hk, he⟩ := exists_kernel (G := G) hp
    (by rw [hN]; exact Nat.minFac_dvd N)
  have hposH : 0 < Fintype.card H := Fintype.card_pos_iff.mpr ⟨0⟩
  have hlt : Fintype.card H < N := by
    rw [← hN, he]; exact lt_mul_of_one_lt_left hposH hp.one_lt
  have hIH : ∀ (θ : H) (d B : ℝ), 0 < d → d < 1 / 3 → Pays θ d B → relSup θ d ≤ B :=
    fun θ d B h0 h1 hθ => ih _ hlt H rfl θ d B h0 h1 hθ
  have hq : relSup (π ν) d ≤ B := hIH (π ν) d B hd0 hd1 (hP.map π hs)
  have hkp : (Nat.card π.ker).Prime := hk ▸ hp
  by_cases e2 : N.minFac = 2
  · exact h2 G H π hs (hk.trans e2)
      (fun θ d B h1 h2 hθ h6 => hR H θ d B h1 h2 hθ h6) hIH ν d B hd0 hd1 hP
  by_cases e3 : N.minFac = 3
  · exact h3 G H π hs hkp (hk.trans e3) ν d B hd0 hd1 hP hq
  by_cases e5 : N.minFac = 5 ∨ N.minFac = 7
  · exact h57 G H π hs hkp (by rw [hk]; exact e5) ν d B hd0 hd1 hP hq
  · refine h11 G H π hs hkp ?_ ν d B hd0 hd1 hP hq
    rw [hk]
    push Not at e5
    by_contra hlt11
    have h2le := hp.two_le
    generalize N.minFac = p at *
    have : p ≤ 10 := by omega
    interval_cases p <;> first | omega | exact absurd hp (by norm_num)

/-! ## Theorem 3 on cyclic groups and the main theorem -/

/-- The four inequalities packed in `cyclicCandidate`. -/
structure Budget (q r : ℕ) (d B : ℝ) : Prop where
  zero : 0 ≤ B
  env : envelope d ≤ B
  div : ∀ k : ℕ, 0 < k → k ∣ q → ¬ k ∣ r → d / (k : ℝ) ≤ B
  prime : ∀ p : ℕ, p.Prime → p ∣ q → ¬ p ∣ r → stair p d ≤ B



theorem candidate_budget (q : ℕ) [NeZero q] (r : ℕ) (d : ℝ) :
    Budget q r d (cyclicCandidate q r d) := by
  let K : Set ℕ := Set.Iic q
  have hf : K.Finite := Set.finite_Iic _
  have hb : BddAbove (cyclicValues q r d) := by
    have hlow := hf.image (fun k : ℕ => d / (k : ℝ))
    have hhigh := hf.image (fun p : ℕ => stair p d)
    apply ((hlow.union hhigh).insert 0).bddAbove.mono
    intro x hx
    rcases hx with ((hzero | ⟨k, _, hk, _, rfl⟩) | ⟨p, _, hp, _, rfl⟩)
    · exact Or.inl (show x = 0 from hzero)
    · exact Or.inr (Or.inl ⟨k, Nat.le_of_dvd (NeZero.pos q) hk, rfl⟩)
    · exact Or.inr (Or.inr ⟨p, Nat.le_of_dvd (NeZero.pos q) hp, rfl⟩)
  have h0 : (0 : ℝ) ∈ cyclicValues q r d := Or.inl (Or.inl rfl)
  refine ⟨(le_csSup hb h0).trans (le_max_right _ _), le_max_left _ _, ?_, ?_⟩
  · intro k hk hkq hkr
    exact (le_csSup hb (show d / (k : ℝ) ∈ cyclicValues q r d from
      Or.inl (Or.inr ⟨k, hk, hkq, hkr, rfl⟩))).trans (le_max_right _ _)
  · intro p hp hpq hpr
    exact (le_csSup hb (show stair p d ∈ cyclicValues q r d from
      Or.inr ⟨p, hp, hpq, hpr, rfl⟩)).trans (le_max_right _ _)

theorem index_not_dvd {q : ℕ} [NeZero q] (J : AddSubgroup (ZMod q)) {ν : ZMod q} (hν : ν ∉ J) :
    0 < J.index ∧ J.index ∣ q ∧ ¬ J.index ∣ ν.val := by
  refine ⟨Nat.pos_of_ne_zero J.index_ne_zero_of_finite, ?_, ?_⟩
  · simpa [Nat.card_eq_fintype_card, ZMod.card] using J.index_dvd_card
  · rintro ⟨k, hk⟩
    apply hν
    have := index_nsmul_mem' J (k : ZMod q)
    rwa [nsmul_eq_mul, ← Nat.cast_mul, ← hk, ZMod.natCast_zmod_val] at this

theorem pays_cyclicCandidate (q : ℕ) [NeZero q] (ν : ZMod q) (d : ℝ) :
    Pays ν d (cyclicCandidate q ν.val d) := by
  have hb := candidate_budget q ν.val d
  refine ⟨hb.env, ?_, ?_⟩
  · intro J hJ
    obtain ⟨h0, hq, hn⟩ := index_not_dvd J hJ
    exact hb.div _ h0 hq hn
  · intro p hp hpq hpν
    rw [ZMod.card] at hpq
    refine hb.prime p hp hpq (fun h => hpν ?_)
    obtain ⟨k, hk⟩ := h
    exact ⟨(k : ZMod q), by rw [nsmul_eq_mul, ← Nat.cast_mul, ← hk, ZMod.natCast_zmod_val]⟩

/-- Theorem 3 (upper bound) for `ZMod q`, from §9 and §10. -/
theorem cyclicUpper_of_paper (hO : UpperOrdinary) (hL : LowRelative) : CyclicUpper := by
  intro q _ ν Ω hΩ d hd hh
  have hP := pays_cyclicCandidate q ν d
  rcases le_or_gt (1 / 3) d with h | h
  · exact hO (ZMod q) ν d _ h hh hP Ω hΩ
  · exact ((le_csSup (ordinaryValues_bdd ν hd.le) (Or.inr ⟨Ω, hΩ, rfl⟩)).trans
      (CoreJiaR7.ordinarySup_le_relSup ν hd.le)).trans (hL (ZMod q) ν d _ hd h hP)

/-- **Main theorem, assembled as in the paper.**  Hypotheses, in the order of the text:
§6 (trivial group), §§7–8 (upper kernels), §10 (orders 2 and 3), §12 (orders 5 and 7),
§11 (orders `≥ 11`); then the discrete inputs: Appendix A (bridge), §2 (constructions),
§3 (Proposition 3.1: repeated sums and reflection), §1 (`c ≥ 1`). -/
theorem erdos361_of_paper
    (hScalar : ScalarRelative) (hUpper : UpperKernel)
    (hTwo : LowKernelTwo) (hThree : LowKernelThree)
    (hFiveSeven : LowKernelFiveSeven) (hLarge : LowKernelLarge)
    (hBridge : DiscreteModelBridge) (hLower : CandidateLowerBound)
    (hRepeated : DistinctSumBridge) (hReflection : ReflectionBridge)
    (hLargeCutoff : LargeCutoffBridge) : Erdos361Asymptotic :=
  original_asymptotic_of_cyclic
    (cyclicUpper_of_paper (upperOrdinary_of_kernel hScalar hUpper)
      (lowRelative_of_kernels hScalar (upperRelative_of_kernel hScalar hUpper) hTwo
        hThree hFiveSeven hLarge))
    hBridge hLower hRepeated hReflection hLargeCutoff

/-! ## Kernel statements from rows -/

theorem count_le_of_rows {G H : Type} [AddCommGroup G] [Fintype G] [AddCommGroup H] [Fintype H]
    {π : G →+ H} (hπ : Function.Surjective π) {M : G → Set ℝ} (hM : RelSource M) {ν : G}
    {d B : ℝ} (hd : 0 < d) (hp : (Nat.card π.ker).Prime)
    (h : ∑ i ∈ Finset.range (Nat.card π.ker), (L π M d i / d + V π M ν d i / d) ≤
      (Nat.card π.ker : ℝ) * (2 * B / d)) :
    prefixMass M d + prefixMass (safe M ν) d ≤ 2 * B := by
  have hpR : (0 : ℝ) < Nat.card π.ker := by exact_mod_cast hp.pos
  simp only [← add_div] at h
  rw [← Finset.sum_div, CoreJiaR7Counted.exact_S hπ hM, mul_div_assoc] at h
  have := le_of_mul_le_mul_left h hpR
  exact (div_le_div_iff_of_pos_right hd).mp this

/-- §§7–8 from the rows. -/
theorem upperKernel_of_rows (hR : UpperRowsOfFailure) (hC : UpperCount) : UpperKernel := by
  classical
  intro p hp h5 G H _ _ _ _ π hπ hk hcop ν d h1 h2
  subst hk
  have hd0 : 0 < d := by linarith
  have hER : envelope d ≤ relSup (π ν) d := env_le_relSup (π ν) hd0.le
  have hst : ¬ InMul (Nat.card π.ker) ν → stair (Nat.card π.ker) d ≤
      (if InMul (Nat.card π.ker) ν then envelope d else stair (Nat.card π.ker) d) :=
    fun hA => (ite_eq_right hA).ge
  refine relSup_le ((Erdos361.W0Foundations.envelope_nonneg d).trans
    (hER.trans (le_max_left _ _))) fun M hM hJ => ?_
  by_contra hcon
  obtain ⟨β, hβ⟩ := hR G H π hπ hp hcop ν d _ h1 h2 (hER.trans (le_max_left _ _))
    (fun hA => (hst hA).trans (le_max_right _ _)) (le_max_left _ _) M hM hJ
    (by linarith [not_le.mp hcon])
  have := count_le_of_rows hπ hM hd0 hp (hC _ _ _ _ _ _ _ hβ)
  exact hcon (by linarith)

/-- One kernel step of §§10–12 from the rows. -/
theorem lowKernel_of_rows {P : ℕ → Prop} (hR : LowRowsOfFailure) (hC : LowCount P) :
    LowKernel P := by
  intro G H _ _ _ _ π hπ hp hPp ν d B h0 h1 hP hq
  refine relSup_le hP.nonneg fun M hM hJ => ?_
  by_contra hcon
  obtain ⟨β, hβ⟩ := hR G H π hπ hp ν d B h0 h1 hP hq M hM hJ
    (by linarith [not_le.mp hcon])
  have := count_le_of_rows hπ hM h0 hp (hC _ _ _ _ _ _ _ hPp hβ)
  exact hcon (by linarith)

end Erdos361.Paper
end

#print axioms Erdos361.Paper.erdos361_of_paper
