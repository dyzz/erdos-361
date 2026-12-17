module
public import Mathlib
public import Shortcut.W8LOW.Low.Gate
public import Shortcut.W8LOW.Low.PrimeIdx
public import Shortcut.W8LOW.Low.Fields

@[expose] public section


/-!
# The index hypotheses `IdxHyp` of `prop:cj-unirec` for an unpaid model

For an unpaid model whose primes `p ∣ q` divide `η` (as in `prop:cj-unirec`; true for reduced models):
* `no_sqfree`: no subgroup `K ∌ ν` has a squarefree index prime to `ℓ` (its index divides `η`);
* `indices_small`, `indices_seven`: no `ν`-avoiding index `≤ 5`, none of index `7` when `ℓ ≠ 7`
  (lem:cj-d23-indices (i), and the index-5/7 step: here via the prime condition instead of lem:cj-compare (v));
* `idx_allowed`: every `K ∋ σ, ∌ ν` has an allowed index in the sense of the enumeration of `prop:cj-unirec`
  (`P8.allowedI`: `I ≥ max(⌊H⌋+2,7)`, `I ∤ 60`, `I ∤ 420` when `L > 7`, the factor rule);
* `idxHyp_of`: `IdxHyp` from the above, `primeidx`, and the two hypotheses of `prop:cj-unirec` on half-full
  subgroups (indices `≥ Q_0`; at most two half-full classes at indices `24, 25, 27` when `Q_0 = 24`).
-/

set_option autoImplicit false

noncomputable section

namespace Shortcut.W8LOW.Low
open CoreJia Erdos361.Final Erdos361.W0Contract Shortcut.W8LOW.P8

variable {q ℓ : ℕ} [NeZero q] [NeZero ℓ]

theorem eta_mem_of_dvd (K₁ : AddSubgroup (ZMod q)) {η : ZMod q} (h : K₁.index ∣ η.val) : η ∈ K₁ := by
  obtain ⟨m, hm⟩ := h
  have : η = m • (K₁.index • (1 : ZMod q)) := by
    have e1 : η = ((K₁.index * m : ℕ) : ZMod q) := by rw [← hm, ZMod.natCast_zmod_val]
    rw [e1]; simp [nsmul_eq_mul, mul_comm]
  rw [this]
  exact K₁.nsmul_mem (K₁.nsmul_index_mem 1) m

/-- the first-coordinate subgroup of a `ν`-avoiding `K` with `ℓ ∤ [G:K]` -/
theorem split_index (X : Model q ℓ) (K : AddSubgroup (ZMod q × ZMod ℓ))
    (hν : ((X.eta, -1) : ZMod q × ZMod ℓ) ∉ K) (hl : ¬ ℓ ∣ K.index) :
    ∃ K₁ : AddSubgroup (ZMod q), K.index = K₁.index ∧ X.eta ∉ K₁ := by
  obtain ⟨_, hmem, hη⟩ := gate_split X K hν hl
  set K₁ : AddSubgroup (ZMod q) := K.comap (AddMonoidHom.inl (ZMod q) (ZMod ℓ))
  have hK : K = K₁.prod ⊤ := by
    ext ⟨g, y⟩
    simp only [AddSubgroup.mem_prod, AddSubgroup.mem_top, and_true, K₁, AddSubgroup.mem_comap,
      AddMonoidHom.inl_apply]
    exact hmem g y
  refine ⟨K₁, by rw [hK, AddSubgroup.index_prod, AddSubgroup.index_top, mul_one], ?_⟩
  simp only [K₁, AddSubgroup.mem_comap, AddMonoidHom.inl_apply]; exact hη

/-- a `ν`-avoiding subgroup with squarefree index prime to `ℓ` does not exist when every prime of `q` divides `η` -/
theorem no_sqfree (X : Model q ℓ) (hdiv : ∀ p, p.Prime → p ∣ q → p ∣ X.eta.val)
    (K : AddSubgroup (ZMod q × ZMod ℓ)) (hν : ((X.eta, -1) : ZMod q × ZMod ℓ) ∉ K) (hl : ¬ ℓ ∣ K.index)
    (hs : Squarefree K.index) : False := by
  obtain ⟨K₁, hidx, hη⟩ := split_index X K hν hl
  rw [hidx] at hs
  have hq : K₁.index ∣ q := by simpa [Nat.card_zmod] using K₁.index_dvd_card
  apply hη
  apply eta_mem_of_dvd
  rw [← Nat.prod_primeFactors_of_squarefree hs]
  apply Finset.prod_primes_dvd
  · intro p hp; exact (Nat.prime_of_mem_primeFactors hp).prime
  · intro p hp
    exact hdiv p (Nat.prime_of_mem_primeFactors hp) ((Nat.dvd_of_mem_primeFactors hp).trans hq)

theorem prime_sqfree {p : ℕ} (hp : p.Prime) : Squarefree p := hp.squarefree

/-- no `ν`-avoiding index `≤ 5` (lem:cj-d23-indices (i), index 5 via the prime condition) -/
theorem indices_small (X : Model q ℓ) (hu : ¬ X.Paid) (hdiv : ∀ p, p.Prime → p ∣ q → p ∣ X.eta.val)
    (hd3 : 3 * X.d ≤ 1) : ∀ n : ℕ, n ≤ 5 → ¬ BadIdx ((X.eta, -1) : ZMod q × ZMod ℓ) n := by
  rintro n hn ⟨K, hν, rfl⟩
  have h5 := indices_i X hu K hν 3 (by norm_num) (by push_cast; linarith)
  have hK5 : K.index = 5 := by omega
  have hl : ¬ ℓ ∣ K.index := by
    rw [hK5]; intro h
    have := Nat.le_of_dvd (by norm_num) h
    have := X.large; omega
  exact no_sqfree X hdiv K hν hl (by rw [hK5]; exact prime_sqfree (by norm_num))

theorem indices_seven (X : Model q ℓ) (hdiv : ∀ p, p.Prime → p ∣ q → p ∣ X.eta.val) (h7 : ℓ ≠ 7) :
    ¬ BadIdx ((X.eta, -1) : ZMod q × ZMod ℓ) 7 := by
  rintro ⟨K, hν, hK⟩
  have hl : ¬ ℓ ∣ K.index := by
    rw [hK]; intro h
    rcases (Nat.dvd_prime (by norm_num)).1 h with h | h
    · have := X.large; omega
    · exact h7 h
  exact no_sqfree X hdiv K hν hl (by rw [hK]; exact prime_sqfree (by norm_num))

theorem mem_primes {i p : ℕ} (hi : i ≠ 0) : p ∈ primes i ↔ p.Prime ∧ p ∣ i := by
  unfold primes
  rw [List.mem_dedup, Nat.mem_primeFactorsList hi]

/-- **allowed indices** of `prop:cj-unirec` for an unpaid model whose primes divide `η` -/
theorem idx_allowed (X : Model q ℓ) (hu : ¬ X.Paid) (hdiv : ∀ p, p.Prime → p ∣ q → p ∣ X.eta.val)
    {L h' : ℕ} (hL : L ≤ ℓ) (hL7 : 7 ≤ L) (hh1 : 3 ≤ h') (hhd : (h' : ℝ) * X.d ≤ 1)
    (K : AddSubgroup (ZMod q × ZMod ℓ)) (hν : ((X.eta, -1) : ZMod q × ZMod ℓ) ∉ K) :
    allowedI K.index L h' = true := by
  set ν : ZMod q × ZMod ℓ := (X.eta, -1)
  set I := K.index with hIdef
  have hd0 := X.positive
  have hd3 : 3 * X.d ≤ 1 := by
    have : (3 : ℝ) ≤ h' := by exact_mod_cast hh1
    nlinarith
  have hsmall := indices_small X hu hdiv hd3
  have hcyc := model_cyclic X
  -- the lower bound
  have hh2 : h' + 2 ≤ I := indices_i X hu K hν h' (by omega) hhd
  have hI0 : I ≠ 0 := by omega
  have h60 : ¬ I ∣ 60 := fun h => indices_ii_group ν hsmall I h ⟨K, hν, rfl⟩
  have h7 : 7 ≤ I := by
    by_contra hc
    have : I = 5 ∨ I = 6 := by omega
    rcases this with h | h <;> exact h60 (by rw [h]; norm_num)
  have h420 : L = 7 ∨ ¬ I ∣ 420 := by
    by_cases hL' : L = 7
    · exact Or.inl hL'
    · right
      intro h
      exact indices_iii_group ν hsmall (indices_seven X hdiv (by omega)) I h ⟨K, hν, rfl⟩
  -- the factor rule
  have hrule : ∃ p, p.Prime ∧ p ∣ I ∧ (L ≤ p ∨ (2 < p ∧ p * p ∣ I) ∨ 8 ∣ I) := by
    by_contra hno
    push Not at hno
    obtain ⟨p₀, hp₀, hp₀I⟩ : ∃ p, p.Prime ∧ p ∣ I := ⟨I.minFac, Nat.minFac_prime (by omega), Nat.minFac_dvd I⟩
    have h8 : ¬ 8 ∣ I := (hno p₀ hp₀ hp₀I).2.2
    have hlI : ¬ ℓ ∣ I := fun h => by
      have := (hno ℓ X.prime h).1; omega
    have hodd : ∀ p, p.Prime → 2 < p → ¬ p * p ∣ I := fun p hp h2 h => by
      exact (hno p hp ((Nat.dvd_mul_left p p).trans h)).2.1 h2 h
    by_cases h4 : 4 ∣ I
    · obtain ⟨m, hm⟩ := h4
      have hmodd : ¬ 2 ∣ m := fun h => h8 (by rw [hm]; exact Nat.mul_dvd_mul_left 4 h)
      have hc : Nat.Coprime 4 m := by
        have : Nat.Coprime 2 m := (Nat.Prime.coprime_iff_not_dvd Nat.prime_two).2 hmodd
        simpa using Nat.Coprime.pow_left 2 this
      rcases crt_step K hν hc hm with ⟨K', h1, h2⟩ | ⟨K', h1, h2⟩
      · exact hsmall 4 (by norm_num) ⟨K', h1, h2⟩
      · refine no_sqfree X hdiv K' h1 (by rw [h2]; exact fun h => hlI (by rw [hm]; exact h.mul_left 4)) ?_
        rw [h2, Nat.squarefree_iff_prime_squarefree]
        intro p hp hpp
        rcases hp.eq_two_or_odd' with rfl | hpo
        · exact hmodd ((Nat.dvd_mul_left 2 2).trans hpp)
        · have h2p : 2 < p := by have := hp.two_le; rcases hpo with ⟨k, hk⟩; omega
          exact hodd p hp h2p (by rw [hm]; exact hpp.mul_left 4)
    · refine no_sqfree X hdiv K hν hlI ?_
      rw [Nat.squarefree_iff_prime_squarefree]
      intro p hp hpp
      rcases hp.eq_two_or_odd' with rfl | hpo
      · exact h4 hpp
      · have h2p : 2 < p := by have := hp.two_le; rcases hpo with ⟨k, hk⟩; omega
        exact hodd p hp h2p hpp
  -- assemble
  simp only [allowedI, Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne, ne_eq, Bool.or_eq_true, beq_iff_eq,
    List.any_eq_true]
  refine ⟨⟨⟨max_le hh2 h7, fun h => h60 (Nat.dvd_of_mod_eq_zero h)⟩, ?_⟩, ?_⟩
  · rcases h420 with h | h
    · exact Or.inl h
    · exact Or.inr fun h' => h (Nat.dvd_of_mod_eq_zero h')
  · obtain ⟨p, hp, hpI, hr⟩ := hrule
    refine ⟨p, (mem_primes hI0).2 ⟨hp, hpI⟩, ?_⟩
    rcases hr with h | ⟨h1, h2⟩ | h
    · exact Or.inl (Or.inl h)
    · exact Or.inl (Or.inr ⟨h1, Nat.mod_eq_zero_of_dvd h2⟩)
    · exact Or.inr (Nat.mod_eq_zero_of_dvd h)

theorem isPrimeI_prime {i : ℕ} (h : isPrimeI i = true) : i.Prime := by
  simp only [isPrimeI, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  exact Nat.prime_def_minFac.2 ⟨h.1, h.2⟩

open scoped Classical in
/-- **`IdxHyp` for an unpaid model** (`prop:cj-unirec`): from the prime condition, a first clock with `d ≤ 1/3`,
`top(X) > 0`, `ℓ ≥ L`, `⌊H⌋ d ≤ 1`, and the proposition's own hypotheses on half-full subgroups:
`hQ0` (indices `≥ Q_0`) and `hE` (`≤ 2` half-full classes at the exceptional indices). -/
theorem idxHyp_of (X : Model q ℓ) (hu : ¬ X.Paid) (hdiv : ∀ p, p.Prime → p ∣ q → p ∣ X.eta.val)
    {a : ℝ} {ρ : ZMod q} (ha : 0 < a) (had : a ≤ X.d) (hρ : a ∈ X.layers 0 ρ) (htop : 0 < X.topMass)
    (hd3 : X.d ≤ 1 / 3) {M L h' : ℕ} (hL : L ≤ ℓ) (hL7 : 7 ≤ L) (hh1 : 3 ≤ h') (hhd : (h' : ℝ) * X.d ≤ 1)
    (hQ0 : ∀ H : AddSubgroup (ZMod q × ZMod ℓ), ((ρ, 0) : ZMod q × ZMod ℓ) ∈ H →
      ((X.eta, -1) : ZMod q × ZMod ℓ) ∉ H → ∀ y, HalfFull (lift X) a X.d H y → M ≤ H.index)
    (hE : ∀ H : AddSubgroup (ZMod q × ZMod ℓ), ((ρ, 0) : ZMod q × ZMod ℓ) ∈ H →
      ((X.eta, -1) : ZMod q × ZMod ℓ) ∉ H → exception M H.index = true →
      (Finset.univ.filter (HalfFull (lift X) a X.d H)).card ≤ 2) :
    IdxHyp (lift X) a X.d (ρ, 0) (X.eta, -1) M L h' where
  idx H _ hνH := idx_allowed X hu hdiv hL hL7 hh1 hhd H hνH
  half H hσH hνH hc y hy := by
    rcases hc with h | h
    · have := hQ0 H hσH hνH y hy; omega
    · exact primeidx X ha had hρ htop hd3 hdiv H hσH hνH (isPrimeI_prime h) y hy
  exc := hE

end Shortcut.W8LOW.Low

#print axioms Shortcut.W8LOW.Low.idx_allowed
#print axioms Shortcut.W8LOW.Low.idxHyp_of
