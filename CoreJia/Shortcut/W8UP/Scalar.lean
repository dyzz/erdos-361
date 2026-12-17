module
public import Leanify.ScalarR4.Envelope
public import W0Lean.EnvelopeLower

@[expose] public section


/-! # Lower bounds for the scalar envelope on `[1/3,1/2]` -/

set_option autoImplicit false
noncomputable section
open Erdos361.W0Contract

namespace Shortcut.W8UP

theorem env_twelfth {d : ℝ} (h : 1 / 3 ≤ d) : 1 / 12 ≤ envelope d :=
  Leanify.ScalarR4.envelope_ge_M3 h

/-- Copy of `Leanify.CapDescent.envelope_first_gamma` (that module pulls the whole
`HighPrimeOrdinaryComparator` tree, which this cut removes). -/
theorem envelope_first_gamma (k : ℕ) {b d : ℝ} (hb : b ≤ 1 / ((k : ℝ) + 1))
    (hab : 1 / ((k : ℝ) + 2) ≤ b) (hbd : b ≤ d) : b - 1 / ((k : ℝ) + 2) ≤ envelope d := by
  have ha0 : (0 : ℝ) ≤ 1 / ((k : ℝ) + 2) := by positivity
  have h := Erdos361.W0EnvelopeLower.intervals_le_envelope k (d := d)
    (ha0.trans (hab.trans hbd)) (fun _ : Fin 1 => 1 / ((k : ℝ) + 2)) (fun _ : Fin 1 => b)
    (fun _ => ha0) (fun _ => hab) (fun _ => hbd)
    (by
      intro _ t ht
      apply Set.mem_iUnion.mpr
      refine ⟨0, ?_⟩
      simp only [Nat.cast_zero, zero_add]
      exact ⟨ht.1, ht.2.trans_le hb⟩)
    (by intro i j hij; exact False.elim (hij (Subsingleton.elim _ _)))
  simpa using h

theorem env_third {d : ℝ} (h1 : 1 / 3 ≤ d) (h2 : d ≤ 1 / 2) : d - 1 / 3 ≤ envelope d := by
  have := envelope_first_gamma 1 (b := d) (by norm_num; linarith) (by norm_num; linarith) le_rfl
  norm_num at this ⊢
  linarith

theorem env_lines {d : ℝ} (h1 : 1 / 3 ≤ d) (h2 : d ≤ 4 / 9) :
    (6 * d - 1) / 16 ≤ envelope d ∧ d / 3 - 5 / 108 ≤ envelope d ∧
      5 * d / 9 - 5 / 36 ≤ envelope d ∧ d < 6 * envelope d := by
  have a := env_twelfth h1
  have b := env_third h1 (by linarith)
  have c := Leanify.ScalarR4.envelope_ge_M5 h1
  rcases le_total d (2 / 5) with h | h
  · rw [min_eq_left h] at c
    refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith
  · rw [min_eq_right h] at c
    have e := Leanify.ScalarR4.envelope_ge_M7 (d := d) (by linarith)
    rcases le_total d (3 / 7) with h' | h'
    · rw [min_eq_left h'] at e
      refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith
    · rw [min_eq_right h'] at e
      refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith

end Shortcut.W8UP
end

#print axioms Shortcut.W8UP.env_lines
#print axioms Shortcut.W8UP.env_third
