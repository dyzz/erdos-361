module
public import Shortcut.WIN.LowCut
public import Shortcut.WIN.Merge

@[expose] public section


/-! # P7: the ordinary 8.56 (i), (ii) for window inputs: `lowCutI : LowCutI`, `lowCutII : LowCutII`

The ℓ-free cores of `LowCut.lean` with the hypotheses of a `WindowInput`:
`C := W.clock`, `hnd := W.nd`, `hgen := W.gen` (8.36 on `⟨A(d)⟩`), `hidx := W.idx`, `hf := W.hf`,
`hL3 := W.hL3` (§2–§3 of E361_Window, ray-price lemma), and the prime-power rule `hpp` from `W.ppow`
(every `ν`-avoiding index has a factor `p^e ≥ n+2`, `e ≥ 2`, hence not prime).
For (i) the final quotient comes from `select_A` (minimal half-full avoiding `H`) or `select_B`
(no half-full avoiding subgroup; familyword `W.fam`), as in W8LOW's `lowcut_i_model`. -/

set_option autoImplicit false

open scoped Pointwise Classical
open Finset Erdos361.Final Erdos361.W0Contract Shortcut.W8LOW.Low

namespace Shortcut.WIN

/-- copy of `Shortcut.W8LOW.Low.exists_min_half` (W8LOW/Low/LowCutModel.lean; that module is model-level) -/
theorem exists_min_half' {Q : Type*} [Fintype Q] [AddCommGroup Q] {Ω : Q → Set ℝ} {a d : ℝ} {σ ν : Q}
    (h : ∃ H : AddSubgroup Q, σ ∈ H ∧ ν ∉ H ∧ ∃ y, HalfFull Ω a d H y) :
    ∃ H : AddSubgroup Q, σ ∈ H ∧ ν ∉ H ∧ (∃ y, HalfFull Ω a d H y) ∧
      (∀ K : AddSubgroup Q, σ ∈ K → ν ∉ K → K.index < H.index → ∀ k : Q ⧸ K, ¬ HalfFull Ω a d K k) := by
  have hex : ∃ m, ∃ H : AddSubgroup Q, σ ∈ H ∧ ν ∉ H ∧ (∃ y, HalfFull Ω a d H y) ∧ H.index = m := by
    obtain ⟨H, h1, h2, h3⟩ := h; exact ⟨_, H, h1, h2, h3, rfl⟩
  obtain ⟨H, h1, h2, h3, hm⟩ := Nat.find_spec hex
  exact ⟨H, h1, h2, h3, fun K hσ hν hlt k hk => Nat.find_min hex (hm ▸ hlt) ⟨K, hσ, hν, ⟨k, hk⟩, rfl⟩⟩

namespace WindowInput

variable {Q : Type*} [Fintype Q] [AddCommGroup Q] [IsAddCyclic Q] {Ω : Q → Set ℝ} {ν σ : Q} {a d b : ℝ} {n : ℕ}

/-- the prime-power rule of the ℓ-free cores, for ordinary input -/
theorem hpp (W : WindowInput Ω ν σ a d b n) (K : AddSubgroup Q) (hK : ν ∉ K) :
    ∃ m, m ∣ K.index ∧ n + 2 ≤ m ∧ IsPrimePow m ∧ ¬ m.Prime := by
  obtain ⟨p, e, hp, he, hdvd, hn⟩ := W.ppow K hK
  exact ⟨p ^ e, hdvd, hn, hp.isPrimePow.pow (by omega), Nat.Prime.not_prime_pow he⟩

end WindowInput

/-- **8.56 (i), ordinary.** -/
theorem lowCutI : LowCutI := by
  intro Q _ _ _ Ω ν σ a d b n W hn8
  have C := W.clock
  have hsel : ∃ U : AddSubgroup Q, ∃ T : Finset (Q ⧸ U), σ ∈ U ∧ T ⊆ actSet Ω d U ∧ T.Nonempty ∧
      (∀ c, HalfFull Ω a d U c → c ∈ T) ∧
      (ν : Q ⧸ U) ∉ 2 • T + (n - 2) • actSet Ω d U ∧
      (2 • T + (n - 2) • actSet Ω d U).addStab = {0} ∧
      (n - 2) * ((actSet Ω d U).card - 1) + 2 * T.card ≤ U.index ∧
      (U.index : ℝ) * prefixMass Ω d ≤ ((actSet Ω d U).card + eD Ω a d U) * d / 2 := by
    by_cases hA : ∃ H : AddSubgroup Q, σ ∈ H ∧ ν ∉ H ∧ ∃ y, HalfFull Ω a d H y
    · obtain ⟨H0, hσ0, -, hy0, hmin0⟩ := exists_min_half' hA
      obtain ⟨U, T, hHU, h3, h4, h5, h6, h7, h8, h9, -⟩ := select_A C (by omega) W.nd hσ0 hy0 hmin0
      exact ⟨U, T, hHU hσ0, h3, h4, h5, h6, h7, h8, h9⟩
    · push Not at hA
      have hfam := W.fam (n - 2) d W.d_pos.le (by
        rw [Nat.cast_sub (by omega)]; push_cast; linarith [W.nd, C.ha])
      exact select_B C (by omega) (fun K hσ hν k hk => hA K hσ hν k hk) hfam
  exact LowCut.lowcut_i_core_free C hn8 W.nd W.gen W.idx W.hf (W.hL3 (by omega)) W.hpp hsel

/-- **8.56 (ii), ordinary.** -/
theorem lowCutII : LowCutII := by
  intro Q _ _ _ Ω ν σ a d b n W hn6 hn7 H hσH hνH hy hmin hI24
  exact LowCut.lowcut_ii_core_free W.clock hn6 hn7 W.nd W.gen W.idx W.hf (W.hL3 hn6) hσH hy hmin
    (W.hpp H hνH) hI24

/-- **`Radical`** (the ordinary §8 window for radical targets), with the endpoint `d = 1/3` as hypothesis. -/
theorem radical_of_third (hthird : ThirdEndpoint) : Summit.Radical :=
  radical_of_lowcut hthird lowCutI lowCutII

end Shortcut.WIN

#print axioms Shortcut.WIN.lowCutI
#print axioms Shortcut.WIN.lowCutII
#print axioms Shortcut.WIN.radical_of_third
