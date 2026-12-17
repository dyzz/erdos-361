module
public import Shortcut.W8.Rearrange
public import Shortcut.W8.CapDescent
public import Shortcut.W8.Compress

@[expose] public section


/-!
# Lemma 8.38 (eliminate one prime factor)

Paper (windows revision, §8.4, with W1's FIX-2): let `p ≤ r` be primes, `p r ∣ N`, `p ∤ ν` for `ν ∈ ℤ/N`,
`Q = ℤ/(N/r)`, `ν̄ = ν mod N/r`. Then `V_N(ν; d) = V_Q(ν̄; d)` (here for every `d ≥ 0`).

Lean form: `N = r * M` with `p ∣ M`.
* `prodSup_le`: `V_{ℤ/M × ℤ/p}((η,-1)) ≤ V_M(η)` when `p ∣ M`, `p ∤ η`
  (steps 3–4: CRT `M = m p^e`, near-zero deletion, rearrangement of the fibre `ℤ/p^e × ℤ/p` onto `ℤ/p^{e+1}`,
  power drop `UnitST.normalized_prefix_le_quotient_sup`, unit relabelling);
* `layered_le_of_dvd`: every `p`-layered family on `ℤ/M` (`p ∣ M`, `p ∤ η`) has `Φ_p ≤ V_M(η)`
  (grade lift to `ℤ/M × ℤ/p`; no coprimality used);
* `eliminate_prime_le` / `eliminate_prime`: Lemma 8.38 (step 1: compression along the order-`r` kernel,
  step 2: descent from `r` to `p` layers by Lemma 8.32).
-/

set_option autoImplicit false

noncomputable section

open Set
open scoped BigOperators

namespace Shortcut.W8
open Erdos361.Final Erdos361.W0Contract

/-- Multiplication by a unit, as an additive automorphism. -/
def mulUnit {A : Type*} [Ring A] (u : Aˣ) : A ≃+ A :=
  { u.mulLeft with map_add' := fun x y => mul_add (u : A) x y }

/-- `M = m * p^e` with `p ∤ m` and `e ≥ 1`, when `p ∣ M ≠ 0`. -/
theorem exists_ordCompl_decomp {p M : ℕ} (hp : p.Prime) (hM : M ≠ 0) (hpM : p ∣ M) :
    ∃ m e : ℕ, M = m * p ^ e ∧ m.Coprime p ∧ 0 < e := by
  refine ⟨M / p ^ M.factorization p, M.factorization p, ?_, ?_, ?_⟩
  · rw [mul_comm]
    exact (Nat.ordProj_mul_ordCompl_eq_self M p).symm
  · exact (Nat.coprime_comm.mp ((Nat.Prime.coprime_iff_not_dvd hp).mpr
      (Nat.not_dvd_ordCompl hp hM)))
  · exact hp.factorization_pos_of_dvd hM hpM

/-- Steps 3–4 of Lemma 8.38: `V_{ℤ/M × ℤ/p}((η,-1); d) ≤ V_M(η; d)` when `p ∣ M` and `p ∤ η`. -/
theorem prodSup_le {p M : ℕ} [NeZero M] [NeZero p] (hp : p.Prime) (hpM : p ∣ M) {η : ZMod M}
    (hη : ¬ p ∣ η.val) {d : ℝ} (hd : 0 ≤ d) :
    ordinarySup ((η, -1) : ZMod M × ZMod p) d ≤ ordinarySup η d := by
  obtain ⟨m, e, rfl, hcop, he⟩ := exists_ordCompl_decomp hp (NeZero.ne M) hpM
  have hm0 : m ≠ 0 := fun h => NeZero.ne (m * p ^ e) (by simp [h])
  haveI : NeZero m := ⟨hm0⟩
  haveI : NeZero (p ^ e) := ⟨pow_ne_zero _ hp.ne_zero⟩
  haveI : NeZero (p ^ (e + 1)) := ⟨pow_ne_zero _ hp.ne_zero⟩
  let c : ZMod (m * p ^ e) ≃+* ZMod m × ZMod (p ^ e) := ZMod.chineseRemainder (hcop.pow_right e)
  -- the non-cyclic fibre group
  let P := ZMod (p ^ e) × ZMod p
  have hP : Fintype.card P = p ^ (e + 1) := by
    simp only [P, Fintype.card_prod, ZMod.card, pow_succ]
  let E : ZMod (m * p ^ e) × ZMod p ≃+ ZMod m × P :=
    (AddEquiv.prodCongr c.toAddEquiv (AddEquiv.refl _)).trans AddEquiv.prodAssoc
  have hE : E (η, -1) = ((c η).1, ((c η).2, -1)) := rfl
  -- the unit relabelling of the target `ℤ/m × ℤ/p^e`
  have hc2 : (c η).2 = ((η.val : ℕ) : ZMod (p ^ e)) := by
    change (ZMod.cast η : ZMod m × ZMod (p ^ e)).2 = _
    rw [Prod.snd_zmod_cast, ZMod.cast_eq_val]
  obtain ⟨v, hv⟩ := (ZMod.isUnit_natCast_iff_not_dvd_pow hp he).mpr hη
  let u : (ZMod (p ^ e))ˣ := -v⁻¹
  let T : ZMod (m * p ^ e) ≃+ ZMod m × ZMod (p ^ e) :=
    c.toAddEquiv.trans (AddEquiv.prodCongr (AddEquiv.refl _) (mulUnit u))
  have hT : T η = ((c η).1, -1) := by
    apply Prod.ext
    · rfl
    · change (u : ZMod (p ^ e)) * (c η).2 = -1
      rw [hc2, ← hv]
      simp [u]
  have hB : ordinarySup η d = ordinarySup (((c η).1, -1) : ZMod m × ZMod (p ^ e)) d := by
    rw [← hT, ordinarySup_relabel_eq T η hd]
  rw [← ordinarySup_relabel_eq E _ hd, hE, hB]
  refine ordinarySup_le_of_trivial_zero hd (ordinarySup_nonneg _ hd) fun Ω hΩ hzero => ?_
  exact prefix_le_of_pgroup_fibre hp he hP hΩ hzero hd

/-- A `p`-layered family on `ℤ/M` with `p ∣ M` and `p ∤ η` gains nothing over the ordinary supremum. -/
theorem layered_le_of_dvd {p M : ℕ} [NeZero M] (hp : p.Prime) (hpM : p ∣ M) {η : ZMod M}
    (hη : ¬ p ∣ η.val) {D : ℕ → ZMod M → Set ℝ} (hD : Layered (p - 1) η D) {d : ℝ}
    (hd : 0 ≤ d) : layerMass (p - 1) D d ≤ ordinarySup η d := by
  obtain ⟨n, rfl⟩ : ∃ n, p = n + 1 := ⟨p - 1, by have := hp.pos; omega⟩
  haveI : NeZero (n + 1) := ⟨Nat.succ_ne_zero n⟩
  rw [Nat.add_sub_cancel] at hD ⊢
  exact (layerMass_le_gradeSup hD hd).trans (prodSup_le hp hpM hη hd)

/-- **Lemma 8.38**, upper bound: `V_{rM}(ν; d) ≤ V_M(ν mod M; d)` for primes `p ≤ r`, `p ∣ M`, `p ∤ ν`. -/
theorem eliminate_prime_le {p r M : ℕ} [NeZero M] [NeZero (r * M)] (hp : p.Prime) (hr : r.Prime)
    (hpr : p ≤ r) (hpM : p ∣ M) {ν : ZMod (r * M)} (hν : ¬ p ∣ ν.val) {d : ℝ} (hd : 0 ≤ d) :
    ordinarySup ν d ≤ ordinarySup ((ν.val : ℕ) : ZMod M) d := by
  set U := ordinarySup ((ν.val : ℕ) : ZMod M) d with hU
  refine csSup_le ⟨0, Or.inl rfl⟩ ?_
  rintro x (rfl | ⟨Ω, hΩ, rfl⟩)
  · exact ordinarySup_nonneg _ hd
  let π : ZMod (r * M) →+ ZMod M := (ZMod.castHom (dvd_mul_left M r) (ZMod M)).toAddMonoidHom
  have hπ : Function.Surjective π := ZMod.castHom_surjective (dvd_mul_left M r)
  have hK : Nat.card π.ker = r := by
    have h := Counted.card_eq_ker_mul π hπ
    rw [ZMod.card, ZMod.card] at h
    exact (Nat.eq_of_mul_eq_mul_right (Nat.pos_of_ne_zero (NeZero.ne M)) h).symm
  have hπν : π ν = ((ν.val : ℕ) : ZMod M) := by
    change (ZMod.cast ν : ZMod M) = _
    rw [ZMod.cast_eq_val]
  have hC := Counted.compress_layered π (by rw [hK]; exact hr) hΩ
  have hmass := Counted.compress_layerMass π hπ hΩ.closed d
  rw [hK, hπν] at hC
  rw [hK] at hmass
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨D', hD', -, hstep⟩ :=
    CapDescent.telescope_layers (r := p) (p := r) hp.two_le hpr hd hC hε
  have hL : layerMass (p - 1) D' d ≤ U := by
    refine layered_le_of_dvd hp hpM ?_ hD' hd
    rw [ZMod.val_natCast, Nat.dvd_mod_iff hpM]
    exact hν
  rw [hmass] at hstep
  have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast hr.one_lt.le
  have hp0 : (0 : ℝ) ≤ p := Nat.cast_nonneg p
  have h1 : (p : ℝ) * (layerMass (p - 1) D' d - U) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos hp0 (by linarith)
  by_cases hx : prefixMass Ω d - U ≤ 0
  · linarith
  · have hx' := lt_of_not_ge hx
    nlinarith


end Shortcut.W8

#print axioms Shortcut.W8.prodSup_le
#print axioms Shortcut.W8.layered_le_of_dvd
#print axioms Shortcut.W8.eliminate_prime_le
