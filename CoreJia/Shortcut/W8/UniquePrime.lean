module
public import Shortcut.W8.Eliminate

@[expose] public section


/-!
# Corollary 8.39 (unique active prime)

For a model `X = (q, ℓ, η, D, d)`, every prime `r ∣ q` with `r > ℓ` (any multiplicity), or with `r < ℓ` and
`r ∤ η`, makes `X` paid — the first case using the label-count induction hypothesis `MinimalBelow q`, the second
without it (this covers `r = 2, 3, 5`).

Proof shape (paper, W1 §2.3(3)): `score X ≤ V_{qℓ}((η,-1))` (Lemma 8.3 + CRT); then Lemma 8.38
* `r > ℓ`: eliminate `r` (`p = ℓ`), then compress the ordinary family on `ℤ/(q/r) × ℤ/ℓ` along the order-`ℓ` kernel
  (`Erdos361.Final.prime_fibre_layers`), apply the induction hypothesis at `q/r`, and pull back (Lemma 8.5(i));
* `r < ℓ`, `r ∤ η`: eliminate `ℓ` (`p = r`), landing directly on `V_q(η)`.
-/

set_option autoImplicit false

noncomputable section

open Set
open scoped BigOperators

namespace Shortcut.W8
open CoreJia CoreJia.Model Erdos361.Final Erdos361.W0Contract

/-- The minimal-counterexample hypothesis: every model with fewer labels is paid. -/
def MinimalBelow (q : ℕ) : Prop :=
  ∀ m, m < q → ∀ (ℓ : ℕ) [NeZero m] (Y : Model m ℓ), Y.Paid

variable {q ℓ : ℕ} [NeZero q]

/-- Lemma 8.3 in cyclic form: `score X ≤ V_N(ν)` for `N = q ℓ`, with `ν ≡ η (mod q)` and `ℓ ∤ ν`. -/
theorem score_le_cyclic (X : Model q ℓ) {N : ℕ} [NeZero N] (hN : N = q * ℓ) :
    ∃ ν : ZMod N, ((ν.val : ℕ) : ZMod q) = X.eta ∧ ¬ ℓ ∣ ν.val ∧
      X.score X.d ≤ ordinarySup ν X.d := by
  subst hN
  have hℓ1 : 1 < ℓ := X.prime.one_lt
  haveI : Fact (1 < ℓ) := ⟨hℓ1⟩
  let c : ZMod (q * ℓ) ≃+* ZMod q × ZMod ℓ := ZMod.chineseRemainder X.coprime
  let ν : ZMod (q * ℓ) := c.symm (X.eta, -1)
  have hcν : c ν = (X.eta, -1) := c.apply_symm_apply _
  have h1 : ((ν.val : ℕ) : ZMod q) = X.eta := by
    have : (c ν).1 = ((ν.val : ℕ) : ZMod q) := by
      change (ZMod.cast ν : ZMod q × ZMod ℓ).1 = _
      rw [Prod.fst_zmod_cast, ZMod.cast_eq_val]
    rw [← this, hcν]
  have h2 : ((ν.val : ℕ) : ZMod ℓ) = -1 := by
    have : (c ν).2 = ((ν.val : ℕ) : ZMod ℓ) := by
      change (ZMod.cast ν : ZMod q × ZMod ℓ).2 = _
      rw [Prod.snd_zmod_cast, ZMod.cast_eq_val]
    rw [← this, hcν]
  refine ⟨ν, h1, ?_, ?_⟩
  · intro hdvd
    rw [(ZMod.natCast_eq_zero_iff _ _).mpr hdvd] at h2
    exact zero_ne_one (neg_eq_zero.mp h2.symm).symm
  · obtain ⟨n, rfl⟩ : ∃ n, ℓ = n + 1 := ⟨ℓ - 1, by omega⟩
    have hs : X.score X.d ≤ ordinarySup ((X.eta, -1) : ZMod q × ZMod (n + 1)) X.d := by
      have h := layerMass_le_gradeSup X.valid X.positive.le
      rw [Nat.add_sub_cancel] at h
      unfold Model.score
      rw [Nat.add_sub_cancel]
      exact h
    have he := ordinarySup_relabel_eq c.toAddEquiv ν X.positive.le
    change ordinarySup (c ν) X.d = _ at he
    rwa [← hcν, he] at hs

/-- Cor 8.39, case `r < ℓ`, `r ∤ η`: eliminate `ℓ`. No induction hypothesis needed. -/
theorem paid_of_small_prime (X : Model q ℓ) {r : ℕ} (hr : r.Prime) (hrq : r ∣ q) (hlt : r < ℓ)
    (hη : ¬ r ∣ X.eta.val) : X.Paid := by
  haveI : NeZero (ℓ * q) := ⟨Nat.mul_ne_zero X.prime.ne_zero (NeZero.ne q)⟩
  obtain ⟨ν, hνq, -, hs⟩ := score_le_cyclic X (N := ℓ * q) (Nat.mul_comm ℓ q)
  have hν : ¬ r ∣ ν.val := by
    intro h
    apply hη
    rw [← hνq, ZMod.val_natCast]
    exact (Nat.dvd_mod_iff hrq).mpr h
  have hel := eliminate_prime_le (p := r) (r := ℓ) (M := q) hr X.prime hlt.le hrq hν X.positive.le
  rw [hνq] at hel
  unfold Model.Paid Model.bound Model.ordinary
  exact hs.trans (hel.trans (le_max_right _ _))

/-- The ordinary bound on `ℤ/(sℓ)` from the induction hypothesis at `s` (compression along the `ℓ`-kernel). -/
theorem ordinarySup_le_of_minimal {s : ℕ} [NeZero s] [NeZero (s * ℓ)] (hℓ : ℓ.Prime)
    (h7 : 7 ≤ ℓ) (hcop : s.Coprime ℓ)
    (hpaid : ∀ Y : Model s ℓ, Y.Paid) (μ : ZMod (s * ℓ)) {d : ℝ} (hd : 0 < d) (hd2 : d ≤ 1 / 2) :
    ordinarySup μ d ≤ max (stair ℓ d) (ordinarySup ((μ.val : ℕ) : ZMod s) d) := by
  refine csSup_le ⟨0, Or.inl rfl⟩ ?_
  rintro x (rfl | ⟨Ω, hΩ, rfl⟩)
  · exact le_max_of_le_left (stair_nonneg _ _)
  obtain ⟨D, hD, hm⟩ := prime_fibre_layers hℓ hcop hΩ d
  have hP := hpaid ⟨hℓ, h7, hcop, ((μ.val : ℕ) : ZMod s), D, hD, d, hd, hd2⟩
  unfold Model.Paid Model.bound Model.ordinary Model.score at hP
  rw [← hm]
  exact hP

/-- Cor 8.39, case `r > ℓ`: eliminate `r`, then use the induction hypothesis at `q / r`. -/
theorem paid_of_large_prime (X : Model q ℓ) {r : ℕ} (hr : r.Prime) (hrq : r ∣ q) (hlt : ℓ < r)
    (ih : MinimalBelow q) : X.Paid := by
  obtain ⟨s, hqs⟩ := hrq
  have hs0 : s ≠ 0 := by
    rintro rfl
    exact NeZero.ne q (by simpa using hqs)
  haveI : NeZero s := ⟨hs0⟩
  haveI : NeZero (s * ℓ) := ⟨Nat.mul_ne_zero hs0 X.prime.ne_zero⟩
  haveI : NeZero (r * (s * ℓ)) := ⟨Nat.mul_ne_zero hr.ne_zero (NeZero.ne (s * ℓ))⟩
  have hsq : s ∣ q := ⟨r, by rw [hqs, Nat.mul_comm]⟩
  have hslt : s < q := by
    rw [hqs]
    exact lt_mul_left (Nat.pos_of_ne_zero hs0) hr.one_lt
  have hcop : s.Coprime ℓ := X.coprime.coprime_dvd_left hsq
  obtain ⟨ν, hνq, hνℓ, hs⟩ := score_le_cyclic X (N := r * (s * ℓ)) (by rw [hqs]; ring)
  have hel := eliminate_prime_le (p := ℓ) (r := r) (M := s * ℓ) X.prime hr hlt.le
    (dvd_mul_left ℓ s) hνℓ X.positive.le
  have hmin := ordinarySup_le_of_minimal X.prime X.large hcop (fun Y => ih s hslt ℓ Y)
    ((ν.val : ℕ) : ZMod (s * ℓ)) X.positive X.half
  -- the label of the compressed target is `η mod s`
  let θ : ZMod q →+ ZMod s := (ZMod.castHom hsq (ZMod s)).toAddMonoidHom
  have hθ : θ X.eta = ((((ν.val : ℕ) : ZMod (s * ℓ)).val : ℕ) : ZMod s) := by
    rw [ZMod.val_natCast, ← hνq]
    change ZMod.castHom hsq (ZMod s) ((ν.val : ℕ) : ZMod q) = _
    rw [map_natCast]
    exact (ZMod.natCast_eq_natCast_iff' _ _ _).mpr (Nat.mod_mod_of_dvd _ (dvd_mul_right s ℓ)).symm
  have hpull := ordinarySup_pullback θ (ZMod.castHom_surjective hsq) X.eta X.positive.le
  rw [hθ] at hpull
  unfold Model.Paid Model.bound Model.ordinary
  exact hs.trans (hel.trans (hmin.trans (max_le_max le_rfl hpull)))

/-- **Corollary 8.39.** In an unpaid model all of whose smaller-label models are paid, every prime
`r ∣ q` satisfies `r < ℓ` and `r ∣ η`. -/
theorem unique_active_prime (X : Model q ℓ) (ih : MinimalBelow q) (hu : ¬ X.Paid) :
    ∀ r : ℕ, r.Prime → r ∣ q → r < ℓ ∧ r ∣ X.eta.val := by
  intro r hr hrq
  have hne : r ≠ ℓ := by
    rintro rfl
    have h := Nat.Coprime.coprime_dvd_left hrq X.coprime
    rw [Nat.coprime_self] at h
    exact X.prime.one_lt.ne' h
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · refine ⟨hlt, ?_⟩
    by_contra hη
    exact hu (paid_of_small_prime X hr hrq hlt hη)
  · exact absurd (paid_of_large_prime X hr hrq hgt ih) hu

end Shortcut.W8

#print axioms Shortcut.W8.score_le_cyclic
#print axioms Shortcut.W8.paid_of_small_prime
#print axioms Shortcut.W8.paid_of_large_prime
#print axioms Shortcut.W8.unique_active_prime
