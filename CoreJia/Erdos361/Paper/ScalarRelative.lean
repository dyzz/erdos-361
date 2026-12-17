module
public import Erdos361.Paper.Statements
public import Erdos361.Paper.ScalarLarge

@[expose] public section


/-!
# The relative bound on the trivial group (E361_Unified §6, "平凡群上的相对界")

`F(d) + T(d) ≤ 2 S(d)` for `0 < d ≤ 1/2`.  If `1 ∉ M` this is the zero-target theorem of §5.
Otherwise let `a` be the least positive element of `M` and `τ = inf J`: the window case
`3τ ≤ 1 + 2a` is `Scalar.Src.window_case`, the remaining cases are `Scalar.Src.small_min`
(`a ≤ 1/9`) and `Scalar.Src.large_min` (`a > 1/9`).
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set
open Erdos361.W0Contract Erdos361.W0Foundations
open CoreJiaR7 (relSup RelSource safe)

namespace Erdos361.Paper

namespace Scalar

/-- The bound for one source with a safe part of positive mass. -/
theorem source_bound {M : Set ℝ} (hcl : IsClosed M) (h0 : ∀ t ∈ M, 0 ≤ t) (hz : (0 : ℝ) ∈ M)
    (ha : ∀ x ∈ M, ∀ y ∈ M, x + y ∈ M) {d : ℝ} (hd : 0 < d) (hd2 : d ≤ 1 / 2)
    (hJ : 0 < intervalMass {t | t ∈ M ∧ 1 - t ∉ M} d) :
    intervalMass M d + intervalMass {t | t ∈ M ∧ 1 - t ∉ M} d ≤ 2 * envelope d := by
  set J : Set ℝ := {t | t ∈ M ∧ 1 - t ∉ M} with hJd
  by_cases h1 : (1 : ℝ) ∉ M
  · have hb := scaled_bound hcl h0 hz ha one_pos h1 hd hd2
    rw [one_mul, one_mul] at hb
    have hs : intervalMass J d ≤ intervalMass M d :=
      ENNReal.toReal_mono (intervalMass_lt_top M d).ne
        (measure_mono (inter_subset_inter_left _ fun t ht => ht.1))
    linarith
  rw [not_not] at h1
  have hJ0 : (0 : ℝ) ∉ J := fun hc => hc.2 (by simpa using h1)
  have hJbd : BddBelow J := ⟨0, fun t ht => h0 t ht.1⟩
  have hex : ∃ b ∈ J, b < d := by
    by_contra hne
    push Not at hne
    have hsub : J ∩ Icc 0 d ⊆ {d} := fun t ht => le_antisymm ht.2.2 (hne t ht.1)
    have : volume (J ∩ Icc 0 d) = 0 :=
      le_antisymm ((measure_mono hsub).trans_eq (measure_singleton _)) zero_le
    simp [intervalMass, this] at hJ
  obtain ⟨b, hb, hbd⟩ := hex
  have hc0 : 0 < 1 - b := by linarith
  -- the least positive time
  have hadm := scaled_admissible hcl h0 hz ha hc0 hb.2
  obtain ⟨a', ha', ⟨-, hroot⟩, hmin⟩ := W0Model.exists_minimum hadm
    ⟨0, 1 / (1 - b), by
      change (1 - b) * (1 / (1 - b)) ∈ M
      rwa [mul_one_div_cancel hc0.ne'], by positivity⟩
  have hS : Src M J ((1 - b) * a') (sInf J) :=
    { closed := hcl, nonneg := h0, zero := hz, one := h1, add := ha, safe := fun t => Iff.rfl,
      a_pos := mul_pos hc0 ha', a_mem := hroot,
      least := by
        intro t ht ht0
        have := hmin 0 (t / (1 - b))
          (by change (1 - b) * (t / (1 - b)) ∈ M; rwa [mul_div_cancel₀ _ hc0.ne'])
          (by positivity)
        linarith [(le_div_iff₀ hc0).1 this]
      τ_le := fun t ht => csInf_le hJbd ht
      τ_near := fun ε hε => by
        obtain ⟨t, ht, hlt⟩ := exists_lt_of_csInf_lt ⟨b, hb⟩ (lt_add_of_pos_right (sInf J) hε)
        exact ⟨t, ht, hlt⟩ }
  have hτ : sInf J < d := (csInf_le hJbd hb).trans_lt hbd
  rcases le_or_gt (3 * sInf J) (1 + 2 * ((1 - b) * a')) with h3 | h3
  · exact hS.window_case hd hd2 hτ h3
  rcases le_or_gt ((1 - b) * a') (1 / 9) with h9 | h9
  · exact hS.small_min hd2 hτ h3 h9
  · exact hS.large_min hd2 hτ h3 h9

end Scalar

/-- §6: the relative capacity of the trivial group is at most the interval staircase. -/
theorem scalarRelative : ScalarRelative := by
  intro d hd hd2
  refine csSup_le ⟨0, Or.inl rfl⟩ ?_
  rintro x (rfl | ⟨M, hM, hp, rfl⟩)
  · exact envelope_nonneg d
  have e1 : prefixMass M d = intervalMass (M 0) d := by simp [prefixMass]
  have e2 : prefixMass (safe M 0) d = intervalMass {t | t ∈ M 0 ∧ 1 - t ∉ M 0} d := by
    simp [prefixMass, safe]
  rw [e2] at hp
  have := Scalar.source_bound (hM.closed 0) (hM.nonneg 0) hM.origin
    (fun x hx y hy => hM.additive 0 0 x y hx hy) hd hd2 hp
  rw [e1, e2]
  linarith

end Erdos361.Paper
end
