module
public import Mathlib.Tactic
public import Mathlib.Tactic.NormNum.Prime
public import Mathlib.Tactic.NormNum.Parity
public import Mathlib.Data.Nat.Factorization.Basic
public import Shortcut.WIN.Ray.KneserTools

@[expose] public section

-- Shortcut.WIN.Ray.PrimePow
section
/-! # WIN ray-price lemma: hitting a target of order `p` in `ZMod (p^e)`

In `ZMod (p^e)`, if `p^(e-1) ∣ γ.val` (γ of order `p`) and `z ≠ 0`, then `t • z = γ` for some
`1 ≤ t ≤ (p-1)·(o/p)` where `o = addOrderOf z ∣ p^e`, `p ∣ o`; and `o ∣ p^(e-1)` when `p ∣ z.val`. -/

set_option autoImplicit false
namespace Shortcut.WIN.Ray

theorem hit_target {p e : ℕ} (hp : p.Prime) (he : 1 ≤ e) (z γ : ZMod (p ^ e)) (hz : z ≠ 0)
    (hγ : γ ≠ 0) (hγp : p ^ (e - 1) ∣ γ.val) :
    ∃ t o : ℕ, 1 ≤ t ∧ t • z = γ ∧ o ∣ p ^ e ∧ p ∣ o ∧ t ≤ (p - 1) * (o / p) ∧
      (p ∣ z.val → o ∣ p ^ (e - 1)) := by
  have hp1 := hp.one_lt
  haveI hNZ : NeZero (p ^ e) := ⟨pow_ne_zero _ hp.ne_zero⟩
  set o := addOrderOf z with ho
  have hodvd : o ∣ p ^ e := by
    have := addOrderOf_dvd_card (x := z)
    simpa [ZMod.card] using this
  obtain ⟨j, hje, hoj⟩ := (Nat.dvd_prime_pow hp).mp hodvd
  have hj : 1 ≤ j := by
    by_contra h
    have : j = 0 := by omega
    rw [this, pow_zero] at hoj
    exact hz (AddMonoid.addOrderOf_eq_one_iff.mp hoj)
  set x := p ^ (j - 1) • z with hx
  have hx0 : x ≠ 0 := by
    intro h
    have := addOrderOf_dvd_of_nsmul_eq_zero h
    rw [← ho, hoj] at this
    have := Nat.pow_dvd_pow_iff_le_right hp1 |>.mp this
    omega
  have hpx : p • x = 0 := by
    rw [hx, smul_smul, ← pow_succ', show j - 1 + 1 = j by omega, ← hoj, ho]
    exact addOrderOf_nsmul_eq_zero z
  set M := p ^ (e - 1) with hM
  have hpe : p ^ e = M * p := by rw [hM, ← pow_succ, show e - 1 + 1 = e by omega]
  have hMx : M ∣ x.val := by
    have h1 : ((p * x.val : ℕ) : ZMod (p ^ e)) = 0 := by
      rw [Nat.cast_mul, ZMod.natCast_zmod_val, ← nsmul_eq_mul, hpx]
    rw [ZMod.natCast_eq_zero_iff] at h1
    have h2 : M * p ∣ x.val * p := by rw [← hpe, mul_comm]; exact h1
    exact Nat.dvd_of_mul_dvd_mul_right hp.pos h2
  obtain ⟨i, hi⟩ := hMx
  obtain ⟨s, hs⟩ := hγp
  have hMpos : 0 < M := by positivity
  have hilt : i < p := by
    have := ZMod.val_lt x
    rw [hi, hpe] at this
    exact Nat.lt_of_mul_lt_mul_left this
  have hslt : s < p := by
    have := ZMod.val_lt γ
    rw [hs, hpe] at this
    exact Nat.lt_of_mul_lt_mul_left this
  have hi0 : i ≠ 0 := by
    intro h; apply hx0
    rw [← ZMod.val_eq_zero, hi, h, mul_zero]
  have hs0 : s ≠ 0 := by
    intro h; apply hγ
    rw [← ZMod.val_eq_zero, hs, h, mul_zero]
  haveI hF : Fact p.Prime := ⟨hp⟩
  have hip : (i : ZMod p) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]
    intro h; exact hi0 (Nat.eq_zero_of_dvd_of_lt h hilt)
  set c := ((s : ZMod p) * (i : ZMod p)⁻¹).val with hc
  have hcp : c < p := ZMod.val_lt _
  have hcis : c * i ≡ s [MOD p] := by
    rw [← ZMod.natCast_eq_natCast_iff, Nat.cast_mul, hc, ZMod.natCast_zmod_val, mul_assoc,
      inv_mul_cancel₀ hip, mul_one]
  have hc0 : c ≠ 0 := by
    intro h
    rw [h, zero_mul] at hcis
    have := (Nat.modEq_zero_iff_dvd.mp hcis.symm)
    exact hs0 (Nat.eq_zero_of_dvd_of_lt this hslt)
  refine ⟨c * p ^ (j - 1), o, ?_, ?_, hodvd, ?_, ?_, ?_⟩
  · exact Nat.mul_pos (Nat.pos_of_ne_zero hc0) (by positivity)
  · rw [mul_smul, ← hx]
    rw [← ZMod.natCast_zmod_val x, ← ZMod.natCast_zmod_val γ, nsmul_eq_mul, ← Nat.cast_mul,
      ZMod.natCast_eq_natCast_iff, hi, hs, hpe]
    have := Nat.ModEq.mul_left' M hcis
    calc c * (M * i) = M * (c * i) := by ring
      _ ≡ M * s [MOD M * p] := this
  · rw [hoj]; exact dvd_pow_self p (by omega)
  · rw [hoj, show p ^ j = p ^ (j - 1) * p by rw [← pow_succ, show j - 1 + 1 = j by omega],
      Nat.mul_div_cancel _ hp.pos]
    exact Nat.mul_le_mul_right _ (by omega)
  · intro hzp
    apply addOrderOf_dvd_of_nsmul_eq_zero
    rw [← ZMod.natCast_zmod_val z, nsmul_eq_mul, ← Nat.cast_mul, ZMod.natCast_eq_zero_iff]
    have : M * p ∣ M * z.val := Nat.mul_dvd_mul_left M hzp
    rwa [← hpe] at this

end Shortcut.WIN.Ray
end

-- Shortcut.WIN.Ray.RankBase
section
/-! # WIN ray-price lemma: rank classification, common part

The quotient `C = G/U` is replaced by `ZMod m`; the data of §2 (after the quotient selection and
the coset averaging) are bundled in `Setup`. -/

set_option autoImplicit false
open scoped Pointwise
namespace Shortcut.WIN.Ray
open Finset

/-- Smallest divisor of `m` not dividing `g`: a prime power `p^e`, `e ≥ 2`, at least `n+2`. -/
theorem min_avoid {m g n : ℕ} (hm : 0 < m) (hg : ¬ m ∣ g)
    (hrad : ∀ p, p.Prime → p ∣ m → p ∣ g) (hdiv : ∀ k, k ∣ m → ¬ k ∣ g → n + 2 ≤ k) :
    ∃ p e : ℕ, p.Prime ∧ 2 ≤ e ∧ p ^ e ∣ m ∧ ¬ p ^ e ∣ g ∧ n + 2 ≤ p ^ e ∧
      ∀ k, k ∣ m → k < p ^ e → k ∣ g := by
  classical
  have hex : ∃ k, k ∣ m ∧ ¬ k ∣ g := ⟨m, dvd_rfl, hg⟩
  set k0 := Nat.find hex with hk0
  have hk0s : k0 ∣ m ∧ ¬ k0 ∣ g := Nat.find_spec hex
  have hmin : ∀ k, k ∣ m → k < k0 → k ∣ g := by
    intro k hk hlt
    by_contra h
    exact Nat.find_min hex hlt ⟨hk, h⟩
  have hk0pos : 0 < k0 := Nat.pos_of_dvd_of_pos hk0s.1 hm
  have hk01 : k0 ≠ 1 := by
    intro h; apply hk0s.2; rw [h]; exact one_dvd _
  set p := k0.minFac with hp
  have hpp : p.Prime := Nat.minFac_prime hk01
  obtain ⟨e, u, hpu, hk⟩ := Nat.exists_eq_pow_mul_and_not_dvd hk0pos.ne' p hpp.ne_one
  have hu0 : 0 < u := by
    rcases Nat.eq_zero_or_pos u with h | h
    · rw [h, mul_zero] at hk; omega
    · exact h
  have he1 : 1 ≤ e := by
    by_contra h
    have : e = 0 := by omega
    rw [this, pow_zero, one_mul] at hk
    exact hpu (hk ▸ Nat.minFac_dvd k0)
  have hpe1 : 1 < p ^ e := Nat.one_lt_pow (by omega) hpp.one_lt
  have hu1 : u = 1 := by
    by_contra hu
    have hu2 : 1 < u := by omega
    have h1 : p ^ e ∣ g := hmin _ (Dvd.dvd.trans ⟨u, hk⟩ hk0s.1) (by
      rw [hk]; exact lt_mul_of_one_lt_right (by positivity) hu2)
    have h2 : u ∣ g := hmin _ (Dvd.dvd.trans ⟨p ^ e, by rw [hk, mul_comm]⟩ hk0s.1) (by
      rw [hk]; exact lt_mul_of_one_lt_left hu0 hpe1)
    have hcop : Nat.Coprime (p ^ e) u :=
      Nat.Coprime.pow_left _ ((Nat.Prime.coprime_iff_not_dvd hpp).mpr hpu)
    exact hk0s.2 (hk ▸ hcop.mul_dvd_of_dvd_of_dvd h1 h2)
  rw [hu1, mul_one] at hk
  have he2 : 2 ≤ e := by
    by_contra h
    have : e = 1 := by omega
    rw [this, pow_one] at hk
    exact hk0s.2 (hk ▸ hrad p hpp (hk ▸ hk0s.1))
  refine ⟨p, e, hpp, he2, hk ▸ hk0s.1, hk ▸ hk0s.2, hk ▸ hdiv _ hk0s.1 hk0s.2, ?_⟩
  rw [← hk]; exact hmin

/-- All data of the rank classification. -/
structure Setup (m n : ℕ) [NeZero m] (h B : ℝ) (γ : ZMod m) (A : Finset (ZMod m))
    (a : ZMod m → ℝ) : Prop where
  n6 : 6 ≤ n
  hh : (n : ℝ) ≤ h
  B1 : 1 / ((n : ℝ) + 3) ≤ B
  B2 : 1 - h / ((n : ℝ) + 1) ≤ B
  γ0 : γ ≠ 0
  rad : ∀ p, p.Prime → p ∣ m → p ∣ γ.val
  div : ∀ k, k ∣ m → ¬ k ∣ γ.val → n + 2 ≤ k ∧ 1 / (k : ℝ) ≤ B
  zero : (0 : ZMod m) ∈ A
  avoid : γ ∉ n • A
  stab : (n • A).addStab = 0
  low : n * (A.card - 1) + 2 ≤ m
  high : 2 * B * m < A.card + 1
  a0 : ∀ z, 0 ≤ a z
  off : ∀ z, z ∉ A → a z = 0
  H4 : ∀ z (t : ℕ), 2 ≤ t → t • z = γ → a z ≤ max (1 / 2) (1 - h / t)
  H5 : ∀ L : List (ZMod m), L ≠ [] → (∀ y ∈ L, y ∈ A) → L.sum = γ →
    ∃ z ∈ L, a 0 + a z ≤ 1 + max 0 (1 - h / L.length)

namespace Setup
variable {m n : ℕ} [NeZero m] {h B : ℝ} {γ : ZMod m} {A : Finset (ZMod m)} {a : ZMod m → ℝ}

theorem not_dvd (S : Setup m n h B γ A a) : ¬ m ∣ γ.val := by
  intro hd
  apply S.γ0
  rw [← ZMod.val_eq_zero]
  exact Nat.eq_zero_of_dvd_of_lt hd (ZMod.val_lt γ)

theorem Bm (S : Setup m n h B γ A a) : 1 ≤ (m : ℝ) * B := by
  have := (S.div m dvd_rfl S.not_dvd).2
  have hm : (0 : ℝ) < m := by exact_mod_cast NeZero.pos m
  rw [div_le_iff₀ hm] at this; linarith


theorem h0 (S : Setup m n h B γ A a) : 0 ≤ h := by
  have := S.hh; have : (0 : ℝ) ≤ n := by positivity
  linarith

theorem card2 (S : Setup m n h B γ A a) : 2 ≤ A.card := by
  have h1 := S.Bm; have h2 := S.high
  have : (1 : ℝ) < A.card := by linarith
  exact_mod_cast this

/-- `2m < (r+1)(n+3)`. -/
theorem high' (S : Setup m n h B γ A a) : 2 * m < (A.card + 1) * (n + 3) := by
  have h1 := S.B1; have h2 := S.high
  have hn : (0 : ℝ) < (n : ℝ) + 3 := by positivity
  rw [div_le_iff₀ hn] at h1
  have hm : (0 : ℝ) ≤ m := by positivity
  have : (2 * m : ℝ) < (A.card + 1) * (n + 3) := by nlinarith
  exact_mod_cast this

theorem sum_eq (S : Setup m n h B γ A a) : ∑ z, a z = ∑ z ∈ A, a z := by
  symm
  apply Finset.sum_subset (Finset.subset_univ _)
  intro z _ hz; exact S.off z hz

/-- A multiple `t • z` of an element of `A` with `t ≤ n` is not the target. -/
theorem steps (S : Setup m n h B γ A a) {z : ZMod m} (hz : z ∈ A) {t : ℕ} (ht : t • z = γ) :
    n + 1 ≤ t := by
  by_contra hlt
  exact S.avoid (ht ▸ nsmul_elem_mem S.zero hz (by omega))

/-- The total over `A` is the zero class, one chosen nonzero class and the rest. -/
theorem split (S : Setup m n h B γ A a) {zs : ZMod m} (hzs : zs ∈ A.erase 0) {M : ℝ}
    (hM : ∀ z ∈ A.erase 0, z ≠ zs → a z ≤ M) :
    ∑ z ∈ A, a z ≤ a 0 + a zs + ((A.card : ℝ) - 2) * M := by
  rw [← Finset.add_sum_erase A a S.zero, ← Finset.add_sum_erase _ a hzs]
  have hc : ((A.erase 0).erase zs).card = A.card - 2 := by
    rw [Finset.card_erase_of_mem hzs, Finset.card_erase_of_mem S.zero]; omega
  have h2 := S.card2
  have : ∑ z ∈ (A.erase 0).erase zs, a z ≤ ∑ _z ∈ (A.erase 0).erase zs, M :=
    Finset.sum_le_sum (fun z hz => hM z (Finset.mem_of_mem_erase hz) (Finset.ne_of_mem_erase hz))
  rw [Finset.sum_const, hc, nsmul_eq_mul, Nat.cast_sub h2] at this
  push_cast at this
  linarith

theorem sum_filter_ne_zero (L : List (ZMod m)) : (L.filter (· ≠ 0)).sum = L.sum := by
  induction L with
  | nil => rfl
  | cons x L ih =>
    by_cases hx : x = 0 <;> simp_all [List.filter_cons]

/-- (5) for a target in `T • A`, with the zero letters removed. -/
theorem word (S : Setup m n h B γ A a) {T : ℕ} (hT : 1 ≤ T) (hγT : γ ∈ T • A) :
    ∃ zs ∈ A.erase 0, a 0 + a zs ≤ 1 + max 0 (1 - h / T) := by
  obtain ⟨L, hL, hLA, hLs⟩ := mem_nsmul_word T hγT
  set L' := L.filter (· ≠ 0)
  have hs : L'.sum = γ := by rw [sum_filter_ne_zero, hLs]
  have hne : L' ≠ [] := by intro h; apply S.γ0; rw [← hs, h]; rfl
  have hlen : L'.length ≤ T := (List.length_filter_le _ _).trans hL.le
  have hlen1 : 1 ≤ L'.length := List.length_pos_iff.mpr hne
  obtain ⟨z, hz, hb⟩ := S.H5 L' hne (fun y hy => hLA y (List.mem_of_mem_filter hy)) hs
  have hz0 : z ≠ 0 := by simpa using (List.mem_filter.mp hz).2
  refine ⟨z, Finset.mem_erase.mpr ⟨hz0, hLA z (List.mem_of_mem_filter hz)⟩, hb.trans ?_⟩
  have hl : (0 : ℝ) < L'.length := by exact_mod_cast hlen1
  have : h / T ≤ h / L'.length :=
    div_le_div_of_nonneg_left S.h0 hl (by exact_mod_cast hlen)
  have := max_le_max (le_refl (0 : ℝ)) (show 1 - h / L'.length ≤ 1 - h / T by linarith)
  linarith

end Setup

/-- Elements of the stabiliser: multiples stay in the stabiliser. -/
theorem nsmul_mem_addStab {C : Type*} [AddCommGroup C] [DecidableEq C] {s : Finset C}
    (hs : s.Nonempty) {x : C} (hx : x ∈ s.addStab) : ∀ k : ℕ, k • x ∈ s.addStab
  | 0 => by rw [zero_nsmul]; exact Finset.zero_mem_addStab.mpr hs
  | k + 1 => by
    have ih := nsmul_mem_addStab hs hx k
    rw [Finset.mem_addStab hs] at hx ih ⊢
    rw [succ_nsmul, add_vadd, hx, ih]

/-- A unit of `ZMod (p^e)` generates. -/
theorem gen_of_coprime {p e : ℕ} (hp : p.Prime) (he : 1 ≤ e) {z : ZMod (p ^ e)}
    (hz : ¬ p ∣ z.val) (w : ZMod (p ^ e)) : ∃ i : ℕ, i • z = w := by
  haveI : NeZero (p ^ e) := ⟨pow_ne_zero _ hp.ne_zero⟩
  have hc : Nat.Coprime z.val (p ^ e) :=
    Nat.Coprime.pow_right _ ((Nat.coprime_comm.mp ((Nat.Prime.coprime_iff_not_dvd hp).mpr hz)))
  set u := ZMod.unitOfCoprime z.val hc
  refine ⟨(w * (u⁻¹ : (ZMod (p ^ e))ˣ)).val, ?_⟩
  rw [nsmul_eq_mul, ZMod.natCast_zmod_val, mul_assoc]
  have : ((u⁻¹ : (ZMod (p ^ e))ˣ) : ZMod (p ^ e)) * z = 1 := by
    have hu : (u : ZMod (p ^ e)) = z := by simp [u]
    rw [← hu]; exact Units.inv_mul u
  rw [this, mul_one]

/-- If `T • A` has a nontrivial stabiliser and `A ∋ 0` contains a generator of `ZMod (p^e)`,
`p^(e-1) ≤ T + 1`, then `T • A` is everything. -/
theorem fill {p e : ℕ} [NeZero (p ^ e)] (hp : p.Prime) (he : 1 ≤ e) {A : Finset (ZMod (p ^ e))}
    (h0 : (0 : ZMod (p ^ e)) ∈ A) {z : ZMod (p ^ e)} (hzA : z ∈ A) (hz : ¬ p ∣ z.val) {T : ℕ}
    (hT : p ^ (e - 1) ≤ T + 1) (hst : (T • A).addStab ≠ 0) : T • A = Finset.univ := by
  have hne : (T • A).Nonempty := ⟨0, zero_mem_nsmul h0 T⟩
  obtain ⟨x, hx, hx0⟩ : ∃ x ∈ (T • A).addStab, x ≠ 0 := by
    by_contra hc
    push_neg at hc
    apply hst
    ext y
    rw [Finset.mem_zero]
    exact ⟨hc y, fun h => h ▸ Finset.zero_mem_addStab.mpr hne⟩
  set M := p ^ (e - 1) with hM
  have hMpos : 0 < M := pow_pos hp.pos _
  have hpe : p ^ e = M * p := by rw [hM, ← pow_succ, show e - 1 + 1 = e by omega]
  have hMlt : M < p ^ e := by rw [hpe]; exact lt_mul_of_one_lt_right hMpos hp.one_lt
  set y : ZMod (p ^ e) := (M : ZMod (p ^ e)) with hy
  have hyv : y.val = M := by rw [hy, ZMod.val_natCast, Nat.mod_eq_of_lt hMlt]
  have hy0 : y ≠ 0 := by
    intro h; rw [h, ZMod.val_zero] at hyv
    omega
  obtain ⟨t, o, -, ht, -⟩ := hit_target hp he x y hx0 hy0 (by rw [hyv])
  have hyS : y ∈ (T • A).addStab := ht ▸ nsmul_mem_addStab hne hx t
  apply Finset.eq_univ_of_forall
  intro w
  obtain ⟨i, rfl⟩ := gen_of_coprime hp he hz w
  have hdecomp : i • z = (i % M) • z + ((i / M) * z.val) • y := by
    rw [← ZMod.natCast_zmod_val z]
    simp only [nsmul_eq_mul, hy, ZMod.natCast_val, ZMod.cast_id', id]
    push_cast
    have : (i : ZMod (p ^ e)) = ((i % M : ℕ) : ZMod (p ^ e)) + ((i / M : ℕ) : ZMod (p ^ e)) * M := by
      conv_lhs => rw [← Nat.mod_add_div i M]
      push_cast; ring
    rw [this, ZMod.natCast_zmod_val]; ring
  rw [hdecomp]
  have h1 : (i % M) • z ∈ T • A := nsmul_elem_mem h0 hzA (by
    have := Nat.mod_lt i hMpos; omega)
  have h2 := nsmul_mem_addStab hne hyS ((i / M) * z.val)
  rw [Finset.mem_addStab hne] at h2
  rw [add_comm, ← h2]
  exact Finset.vadd_mem_vadd_finset h1

end Shortcut.WIN.Ray
end
