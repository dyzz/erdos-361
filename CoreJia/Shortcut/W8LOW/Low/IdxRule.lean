module
public import Shortcut.W8LOW.Low.IdxModel

@[expose] public section


/-! # W8LOW: the prime-power index rule (prop:cj-lowcut, `n ∈ {6,7}`)

* `ppow_avoid`: in a finite cyclic group, a `ν`-avoiding subgroup has a `ν`-avoiding overgroup-index divisor
  which is a prime power (CRT, `crt_step`);
* `index_rule`: for an unpaid model with `hdiv` and `n d ≤ 1` (`n ≥ 1`), every `ν`-avoiding `K` has a prime power
  `m ∣ [G:K]` with `m ≥ n+2`, and `m` prime only if `m = ℓ`. -/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace Shortcut.W8LOW.Low

open CoreJia

theorem ppow_avoid {G : Type*} [AddCommGroup G] [Finite G] [IsAddCyclic G] {ν : G} :
    ∀ (I : ℕ) (K : AddSubgroup G), K.index = I → ν ∉ K →
      ∃ K' : AddSubgroup G, ν ∉ K' ∧ K'.index ∣ I ∧ IsPrimePow K'.index := by
  intro I
  induction I using Nat.strong_induction_on with
  | _ I ih =>
  intro K hK hν
  have hI0 : I ≠ 0 := by rw [← hK]; exact AddSubgroup.index_ne_zero_of_finite
  have hI1 : I ≠ 1 := by
    intro h; rw [h, AddSubgroup.index_eq_one] at hK; exact hν (hK ▸ AddSubgroup.mem_top ν)
  set p := I.minFac
  have hp : p.Prime := Nat.minFac_prime hI1
  set k := I.factorization p
  have hk : k ≠ 0 := by
    have : 0 < k := hp.factorization_pos_of_dvd hI0 (Nat.minFac_dvd I)
    omega
  set m := I / p ^ k
  have hpm : p ^ k * m = I := Nat.ordProj_mul_ordCompl_eq_self I p
  have hc : Nat.Coprime (p ^ k) m := Nat.Coprime.pow_left k (Nat.coprime_ordCompl hp hI0)
  have hpp : IsPrimePow (p ^ k) := hp.isPrimePow.pow hk
  by_cases hm1 : m = 1
  · refine ⟨K, hν, by rw [hK], ?_⟩
    rw [hK, ← hpm, hm1, mul_one]; exact hpp
  rcases crt_step K hν hc (by rw [hK, hpm]) with ⟨K', h1, h2⟩ | ⟨K', h1, h2⟩
  · exact ⟨K', h1, by rw [h2, ← hpm]; exact Dvd.intro m rfl, by rw [h2]; exact hpp⟩
  · have hmI : m < I := by
      have hp2 : 2 ≤ p ^ k := by
        calc 2 ≤ p := hp.two_le
          _ ≤ p ^ k := Nat.le_self_pow hk p
      have hm0 : m ≠ 0 := by intro h; rw [h, mul_zero] at hpm; exact hI0 hpm.symm
      rw [← hpm]; nlinarith [Nat.pos_of_ne_zero hm0]
    obtain ⟨K'', h3, h4, h5⟩ := ih m hmI K' h2 h1
    exact ⟨K'', h3, h4.trans (Dvd.intro_left _ hpm), h5⟩

variable {q ℓ : ℕ} [NeZero q] [NeZero ℓ]

theorem index_rule (X : Model q ℓ) (hu : ¬ X.Paid) (hdiv : ∀ p, p.Prime → p ∣ q → p ∣ X.eta.val)
    (K : AddSubgroup (ZMod q × ZMod ℓ)) (hν : ((X.eta, -1) : ZMod q × ZMod ℓ) ∉ K)
    {n : ℕ} (hn1 : 1 ≤ n) (hnd : (n : ℝ) * X.d ≤ 1) :
    ∃ m, m ∣ K.index ∧ n + 2 ≤ m ∧ IsPrimePow m ∧ (m.Prime → m = ℓ) := by
  have := model_cyclic X
  obtain ⟨K', h1, h2, h3⟩ := ppow_avoid K.index K rfl hν
  refine ⟨K'.index, h2, indices_i X hu K' h1 n hn1 hnd, h3, fun hpr => ?_⟩
  by_contra hne
  refine no_sqfree X hdiv K' h1 ?_ hpr.squarefree
  intro hl
  exact hne ((Nat.prime_dvd_prime_iff_eq X.prime hpr).1 hl).symm

end Shortcut.W8LOW.Low
