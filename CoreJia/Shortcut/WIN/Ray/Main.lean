module
public import Shortcut.WIN.Ray.RankBase
public import Shortcut.WIN.MixedRayArithmetic
public import Shortcut.WIN.MixedRayCore
public import Shortcut.WIN.Ray.KneserTools
public import Mathlib.Data.Fin.Tuple.Sort
public import Mathlib.Data.Real.Archimedean

@[expose] public section

-- Shortcut.WIN.Ray.Rank
section
/-! # WIN ray-price lemma: exclusion of the ranks (§2 "排除各秩")

`Setup.classify`: under `Setup`, `∑ a ≤ m B`. -/

set_option autoImplicit false
open scoped Pointwise
namespace Shortcut.WIN.Ray
open Finset

theorem rank4_arith (n r m k : ℕ) (hn : 6 ≤ n) (hr : 4 ≤ r) (hlow : n * (r - 1) + 2 ≤ m)
    (hhigh : 2 * m < (r + 1) * (n + 3))
    (hk : k = 4 ∨ k = 8 ∨ k = 9 ∨ k = 16 ∨ k = 25 ∨ k = 27 ∨ k = 32)
    (hkm : k ∣ m) (hkn : n + 2 ≤ k) :
    (n = 8 ∧ r = 4 ∧ m = 27 ∧ k = 27) ∨ (n = 10 ∧ r = 4 ∧ m = 32) := by
  obtain ⟨r', rfl⟩ : ∃ r', r = r' + 4 := ⟨r - 4, by omega⟩
  obtain ⟨n', rfl⟩ : ∃ n', n = n' + 6 := ⟨n - 6, by omega⟩
  have e1 : (n' + 6) * (r' + 4 - 1) = (n' + 6) * (r' + 3) := by congr 1
  rw [e1] at hlow
  have hb : (n' + 3) * (r' + 1) < 8 := by nlinarith
  have hn' : n' ≤ 4 := by nlinarith
  have hr' : r' ≤ 1 := by nlinarith
  interval_cases n' <;> interval_cases r' <;> rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> omega

theorem pp_small {p e : ℕ} (hp : p.Prime) (he : 2 ≤ e) (hle : p ^ e ≤ 39) :
    p ^ e = 4 ∨ p ^ e = 8 ∨ p ^ e = 9 ∨ p ^ e = 16 ∨ p ^ e = 25 ∨ p ^ e = 27 ∨ p ^ e = 32 := by
  have h2 := hp.two_le
  have hp6 : p ≤ 6 := by
    have : p ^ 2 ≤ p ^ e := Nat.pow_le_pow_right (by omega) he
    nlinarith
  have he5 : e ≤ 5 := by
    have : 2 ^ e ≤ p ^ e := Nat.pow_le_pow_left h2 e
    by_contra hc
    have : 2 ^ 6 ≤ 2 ^ e := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  interval_cases p <;> interval_cases e <;> revert hp hle <;> norm_num

theorem pe1_ge3 {p e : ℕ} (hp : p.Prime) (he : 2 ≤ e) (h8 : 8 ≤ p ^ e) : 3 ≤ p ^ (e - 1) := by
  by_contra hc
  have h1 : p ≤ p ^ (e - 1) := Nat.le_self_pow (by omega) p
  have hp2 : p = 2 := by have := hp.two_le; omega
  subst hp2
  have : e - 1 ≤ 1 := by
    by_contra h
    have : 2 ^ 2 ≤ 2 ^ (e - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  have : e = 2 := by omega
  subst this; norm_num at h8

namespace Setup
variable {m n : ℕ} [NeZero m] {h B : ℝ} {γ : ZMod m} {A : Finset (ZMod m)} {a : ZMod m → ℝ}

/-- For ranks two and three the quotient order is a prime power and `γ` has order `p`. -/
theorem prime_pow (S : Setup m n h B γ A a) (hr : A.card ≤ 3) :
    ∃ p e : ℕ, p.Prime ∧ 2 ≤ e ∧ m = p ^ e ∧ p ^ (e - 1) ∣ γ.val ∧ n + 2 ≤ m := by
  obtain ⟨p, e, hp, he, hdvd, hnd, hn2, hmin⟩ := min_avoid (NeZero.pos m) S.not_dvd S.rad
    (fun k hk hnk => (S.div k hk hnk).1)
  have hB := (S.div _ hdvd hnd).2
  have hk0 : (0 : ℝ) < (p ^ e : ℕ) := by exact_mod_cast pow_pos hp.pos e
  rw [div_le_iff₀ hk0] at hB
  have hhigh := S.high
  have hr' : ((A.card : ℝ)) ≤ 3 := by exact_mod_cast hr
  have hlt : m < 2 * p ^ e := by
    have : (m : ℝ) < 2 * (p ^ e : ℕ) := by
      have hm0 : (0 : ℝ) ≤ m := by positivity
      nlinarith
    exact_mod_cast this
  obtain ⟨j, hj⟩ := hdvd
  have hj1 : j = 1 := by
    have hj0 : j ≠ 0 := by intro h0; rw [h0, mul_zero] at hj; exact NeZero.ne m hj
    rcases Nat.lt_or_ge j 2 with h | h
    · omega
    · have : p ^ e * 2 ≤ p ^ e * j := Nat.mul_le_mul_left _ h
      omega
  rw [hj1, mul_one] at hj
  refine ⟨p, e, hp, he, hj, hmin _ ?_ ?_, hj ▸ hn2⟩
  · rw [hj]; exact pow_dvd_pow p (by omega)
  · exact Nat.pow_lt_pow_right hp.one_lt (by omega)

end Setup

namespace SetupPP
variable {p e n : ℕ} [NeZero (p ^ e)] {h B : ℝ} {γ : ZMod (p ^ e)} {A : Finset (ZMod (p ^ e))}
  {a : ZMod (p ^ e) → ℝ}

/-- Steps to the target from a nonzero class, in `ZMod (p^e)` with `γ` of order `p`. -/
theorem hit (hp : p.Prime) (he : 2 ≤ e) (hγ : γ ≠ 0) (hγp : p ^ (e - 1) ∣ γ.val)
    {z : ZMod (p ^ e)} (hz : z ≠ 0) :
    ∃ t : ℕ, 1 ≤ t ∧ t • z = γ ∧ t ≤ (p - 1) * p ^ (e - 1) ∧
      (p ∣ z.val → t ≤ (p - 1) * p ^ (e - 2)) := by
  obtain ⟨t, o, ht1, ht, ho, hpo, hto, hzo⟩ := hit_target hp (by omega) z γ hz hγ hγp
  refine ⟨t, ht1, ht, hto.trans (Nat.mul_le_mul_left _ ?_), fun hzp => hto.trans
    (Nat.mul_le_mul_left _ ?_)⟩
  · calc o / p ≤ p ^ e / p := Nat.div_le_div_right (Nat.le_of_dvd (pow_pos hp.pos e) ho)
      _ = p ^ (e - 1) := by
          rw [show p ^ e = p ^ (e - 1) * p by rw [← pow_succ, show e - 1 + 1 = e by omega],
            Nat.mul_div_cancel _ hp.pos]
  · calc o / p ≤ p ^ (e - 1) / p :=
          Nat.div_le_div_right (Nat.le_of_dvd (pow_pos hp.pos _) (hzo hzp))
      _ = p ^ (e - 2) := by
          rw [show p ^ (e - 1) = p ^ (e - 2) * p by rw [← pow_succ, show e - 2 + 1 = e - 1 by omega],
            Nat.mul_div_cancel _ hp.pos]

theorem other (S : Setup (p ^ e) n h B γ A a) (hp : p.Prime) (he : 2 ≤ e)
    (hγp : p ^ (e - 1) ∣ γ.val) {z : ZMod (p ^ e)} (hz : z ∈ A.erase 0) :
    ∃ t : ℕ, n + 1 ≤ t ∧ t ≤ (p - 1) * p ^ (e - 1) ∧ a z ≤ max (1 / 2) (1 - h / t) := by
  obtain ⟨t, ht1, ht, htle, -⟩ := hit hp he S.γ0 hγp (Finset.ne_of_mem_erase hz)
  have hn := S.steps (Finset.mem_of_mem_erase hz) ht
  exact ⟨t, hn, htle, S.H4 z t (by have := S.n6; omega) ht⟩

/-- In ranks two and three, `(p-1) p^(e-1) ≤ p^e - 3` as reals. -/
theorem tbound (hp : p.Prime) (he : 2 ≤ e) (h8 : 8 ≤ p ^ e) {t : ℕ}
    (ht : t ≤ (p - 1) * p ^ (e - 1)) : (t : ℝ) ≤ ((p ^ e : ℕ) : ℝ) - 3 := by
  have h3 := pe1_ge3 hp he h8
  have hpe : p ^ e = p * p ^ (e - 1) := by rw [← pow_succ', show e - 1 + 1 = e by omega]
  have : t + 3 ≤ p ^ e := by
    rw [hpe]
    have : (p - 1) * p ^ (e - 1) + p ^ (e - 1) = p * p ^ (e - 1) := by
      rw [← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel hp.one_lt.le]
    omega
  have : ((t + 3 : ℕ) : ℝ) ≤ ((p ^ e : ℕ) : ℝ) := by exact_mod_cast this
  push_cast at this ⊢; linarith

theorem rank2 (S : Setup (p ^ e) n h B γ A a) (hp : p.Prime) (he : 2 ≤ e)
    (hγp : p ^ (e - 1) ∣ γ.val) (hn2 : n + 2 ≤ p ^ e) (hr : A.card = 2) :
    ∑ z, a z ≤ ((p ^ e : ℕ) : ℝ) * B := by
  have hc1 : (A.erase 0).card = 1 := by rw [Finset.card_erase_of_mem S.zero, hr]
  obtain ⟨z, hz⟩ := Finset.card_eq_one.mp hc1
  have hzA : z ∈ A.erase 0 := by rw [hz]; exact Finset.mem_singleton_self z
  obtain ⟨t, ht1, ht, htle, -⟩ := hit hp he S.γ0 hγp (Finset.ne_of_mem_erase hzA)
  have hL : (List.replicate t z).sum = γ := by rw [List.sum_replicate, ht]
  obtain ⟨z', hz', hb⟩ := S.H5 (List.replicate t z) (by
      intro h0; rw [List.replicate_eq_nil_iff] at h0; omega)
    (fun y hy => by rw [(List.mem_replicate.mp hy).2]; exact Finset.mem_of_mem_erase hzA) hL
  rw [(List.mem_replicate.mp hz').2, List.length_replicate] at hb
  have h6 := S.n6
  have h8 : 8 ≤ p ^ e := by omega
  have htm := tbound hp he h8 htle
  set M : ℝ := ((p ^ e : ℕ) : ℝ)
  have hnM : (n : ℝ) + 2 ≤ M := by simp only [M]; exact_mod_cast hn2
  have hn6 : (6 : ℝ) ≤ n := by exact_mod_cast h6
  have ht0 : (0 : ℝ) < t := by exact_mod_cast ht1
  have hdiv : h / (M - 3) ≤ h / t := div_le_div_of_nonneg_left S.h0 ht0 htm
  have hmax : max 0 (1 - h / t) ≤ max 0 (1 - h / (M - 3)) :=
    max_le_max (le_refl _) (by linarith)
  have hB1 := S.B1; have hB2 := S.B2; have hh := S.hh
  have hn3 : (0 : ℝ) < n + 3 := by linarith
  have hn1 : (0 : ℝ) < n + 1 := by linarith
  rw [div_le_iff₀ hn3] at hB1
  have hl : (n : ℝ) + 1 ≤ (n + 1) * B + h := by
    have := hB2; rw [sub_le_iff_le_add] at this
    have h2 : 1 ≤ B + h / (n + 1) := by linarith
    have : (n + 1) * 1 ≤ (n + 1) * (B + h / (n + 1)) := mul_le_mul_of_nonneg_left h2 hn1.le
    rw [mul_add, mul_div_cancel₀ _ hn1.ne'] at this; linarith
  have key := Shortcut.WIN.MixedRay.rank_two (m := M) (n := (n : ℝ)) (h := h) (B := B) hn6 hnM
    (by simpa [M] using Shortcut.WIN.MixedRay.adjacent (p ^ e) n) S.Bm (by linarith) hl
  rw [S.sum_eq]
  have hsp := S.split hzA (M := 0) (fun y hy hyz => by
    exfalso; rw [hz] at hy; exact hyz (Finset.mem_singleton.mp hy))
  rw [hr] at hsp; norm_num at hsp
  linarith

/-- `T • A` is everything, when Kneser with trivial stabiliser already gives `m` points. -/
theorem fill_or_kneser (hp : p.Prime) (he : 1 ≤ e) {A : Finset (ZMod (p ^ e))}
    (h0 : (0 : ZMod (p ^ e)) ∈ A) {z : ZMod (p ^ e)} (hzA : z ∈ A) (hz : ¬ p ∣ z.val) {T : ℕ}
    (hT : p ^ (e - 1) ≤ T + 1) (hK : p ^ e + T ≤ T * A.card + 1) : T • A = Finset.univ := by
  by_cases hst : (T • A).addStab = 0
  · have hk := kneser_nsmul ⟨0, h0⟩ T hst
    apply Finset.eq_univ_of_card
    have hle := Finset.card_le_univ (T • A)
    rw [ZMod.card] at hle ⊢
    omega
  · exact fill hp he h0 hzA hz hT hst

theorem gen_exists (S : Setup (p ^ e) n h B γ A a) (hp : p.Prime) (he : 2 ≤ e)
    (hγp : p ^ (e - 1) ∣ γ.val) (hsmall : (p - 1) * p ^ (e - 2) ≤ n)
    {z : ZMod (p ^ e)} (hz : z ∈ A.erase 0) : ¬ p ∣ z.val := by
  intro hzp
  obtain ⟨t, -, ht, -, ht2⟩ := hit hp he S.γ0 hγp (Finset.ne_of_mem_erase hz)
  have := S.steps (Finset.mem_of_mem_erase hz) ht
  have := ht2 hzp
  omega

theorem rank3_small_arith {n p Q : ℕ} (hp : 2 ≤ p) (hn : 6 ≤ n) (hm : p * p * Q ≤ 2 * n + 5) :
    (p - 1) * Q ≤ n := by
  obtain ⟨q, rfl⟩ : ∃ q, p = q + 1 := ⟨p - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  nlinarith

theorem rank3_large_num {n M h B T : ℝ} (hn : 9 ≤ n) (hM : 2 * n + 2 ≤ M) (hh : n ≤ h)
    (hB : 1 / (n + 3) ≤ B) (hT0 : 0 < T) (hT : 2 * T ≤ M) {x : ℝ}
    (hx : x ≤ 1 + max 0 (1 - h / T) + (n + 2) / (2 * n + 2)) : x ≤ M * B := by
  have hn3 : 0 < n + 3 := by linarith
  have hM0 : 0 < M := by linarith
  have h1 : max 0 (1 - h / T) ≤ 1 - 2 * n / M := by
    apply max_le
    · rw [sub_nonneg, div_le_one hM0]; linarith
    · have : 2 * n / M ≤ h / T := by
        rw [div_le_div_iff₀ hM0 hT0]; nlinarith
      linarith
  have h2 := Shortcut.WIN.MixedRay.rank_three hn hM
  have h3 : M / (n + 3) ≤ M * B := by
    rw [div_eq_mul_one_div]; exact mul_le_mul_of_nonneg_left hB hM0.le
  linarith

theorem rank3_16_num {n h B : ℝ} (hn : n = 6 ∨ n = 7) (hh : n ≤ h)
    (hB1 : 1 / (n + 3) ≤ B) (hB2 : 1 - h / (n + 1) ≤ B) {x : ℝ}
    (hx : x ≤ 1 + max 0 (1 - h / 8) + 1 / 2) : x ≤ 16 * B := by
  rcases hn with rfl | rfl
  · norm_num at hB1
    have : max 0 (1 - h / 8) ≤ 1 / 4 := max_le (by norm_num) (by linarith)
    linarith
  · norm_num at hB1 hB2
    rcases le_total (1 - h / 8) 0 with h0 | h0
    · rw [max_eq_left h0] at hx; linarith
    · rw [max_eq_right h0] at hx
      have : (1 : ℝ) - h / 8 = 1 - h * (1 / 8) := by ring
      by_cases hc : 1 / 10 ≤ 1 - h / 8
      · nlinarith
      · linarith

theorem rank3 (S : Setup (p ^ e) n h B γ A a) (hp : p.Prime) (he : 2 ≤ e)
    (hγp : p ^ (e - 1) ∣ γ.val) (hr : A.card = 3) :
    ∑ z, a z ≤ ((p ^ e : ℕ) : ℝ) * B := by
  have h6 := S.n6
  have hlow := S.low
  have hhigh := S.high'
  rw [hr] at hlow hhigh
  have hm1 : 2 * n + 2 ≤ p ^ e := by omega
  have hm2 : p ^ e ≤ 2 * n + 5 := by omega
  have hp2 := hp.two_le
  have hpe2 : p ^ e = p * p * p ^ (e - 2) := by
    rw [mul_assoc, ← pow_succ', ← pow_succ', show e - 2 + 1 + 1 = e by omega]
  have hsmall : (p - 1) * p ^ (e - 2) ≤ n := rank3_small_arith hp2 h6 (hpe2 ▸ hm2)
  have hc2 : (A.erase 0).card = 2 := by rw [Finset.card_erase_of_mem S.zero, hr]
  obtain ⟨z1, hz1⟩ : (A.erase 0).Nonempty := by rw [← Finset.card_pos, hc2]; norm_num
  set T := p ^ e / 2 with hT
  have hpe1 : p ^ e = p * p ^ (e - 1) := by rw [← pow_succ', show e - 1 + 1 = e by omega]
  have hTp : p ^ (e - 1) ≤ T + 1 := by
    have : p ^ (e - 1) * 2 ≤ p ^ e := by rw [hpe1, mul_comm]; exact Nat.mul_le_mul_right _ hp2
    have := (Nat.le_div_iff_mul_le (by norm_num : 0 < 2)).mpr this
    omega
  have hfill : T • A = Finset.univ := fill_or_kneser hp (by omega) S.zero
    (Finset.mem_of_mem_erase hz1) (gen_exists S hp he hγp hsmall hz1) hTp (by rw [hr]; omega)
  have hT1 : 1 ≤ T := by omega
  obtain ⟨zs, hzs, hb⟩ := S.word hT1 (by rw [hfill]; exact Finset.mem_univ γ)
  have hh := S.hh
  have h8 : 8 ≤ p ^ e := by omega
  rw [S.sum_eq]
  have hn6 : (6 : ℝ) ≤ n := by exact_mod_cast h6
  by_cases hn9 : 9 ≤ n
  · have hsp := S.split hzs (M := ((n : ℝ) + 2) / (2 * n + 2)) (fun z hz hzz => by
      obtain ⟨t, ht1, ht2, hz⟩ := other S hp he hγp hz
      refine hz.trans (max_le ?_ ?_)
      · rw [le_div_iff₀ (by positivity)]; linarith
      · have htm := tbound hp he h8 ht2
        have hmr : ((p ^ e : ℕ) : ℝ) ≤ 2 * n + 5 := by exact_mod_cast hm2
        have ht0 : (0 : ℝ) < t := by have : 1 ≤ t := by omega
                                     exact_mod_cast this
        have : (n : ℝ) / (2 * n + 2) ≤ h / t := by
          rw [div_le_div_iff₀ (by positivity) ht0]; nlinarith
        have e2 : ((n : ℝ) + 2) / (2 * n + 2) = 1 - n / (2 * n + 2) := by
          field_simp; ring
        rw [e2]; linarith)
    rw [hr] at hsp; norm_num at hsp
    have hT0 : (0 : ℝ) < T := by exact_mod_cast hT1
    have h2T : 2 * (T : ℝ) ≤ ((p ^ e : ℕ) : ℝ) := by
      have : 2 * T ≤ p ^ e := Nat.mul_div_le (p ^ e) 2
      exact_mod_cast this
    exact rank3_large_num (by exact_mod_cast hn9) (by exact_mod_cast hm1) hh S.B1 hT0 h2T
      (by linarith)
  · have h16 : p ^ e = 16 := by
      rcases pp_small hp he (by omega) with h | h | h | h | h | h | h <;> omega
    have hp2' : p = 2 := by
      have : p ∣ 2 ^ 4 := by rw [show (2 : ℕ) ^ 4 = 16 by norm_num, ← h16]; exact dvd_pow_self p (by omega)
      exact (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (hp.dvd_of_dvd_pow this)
    subst hp2'
    have he4 : e = 4 := Nat.pow_right_injective le_rfl (h16.trans (by norm_num))
    subst he4
    have hT8 : T = 8 := by rw [hT]; norm_num
    rw [hT8] at hb
    have hn67 : (n : ℝ) = 6 ∨ (n : ℝ) = 7 := by
      have : n = 6 ∨ n = 7 := by omega
      rcases this with h | h <;> simp [h]
    have hsp := S.split hzs (M := 1 / 2) (fun z hz hzz => by
      obtain ⟨t, ht1, ht2, hz⟩ := other S hp he hγp hz
      refine hz.trans (max_le le_rfl ?_)
      have ht8 : (t : ℝ) ≤ 8 := by norm_num at ht2; exact_mod_cast ht2
      have ht0 : (0 : ℝ) < t := by have : 1 ≤ t := by omega
                                   exact_mod_cast this
      have : (6 : ℝ) / 8 ≤ h / t := by
        rw [div_le_div_iff₀ (by norm_num) ht0]; nlinarith
      linarith)
    rw [hr] at hsp; norm_num at hsp
    have := rank3_16_num hn67 hh S.B1 S.B2 (x := ∑ z ∈ A, a z) (by push_cast at hb; linarith)
    norm_num; linarith

end SetupPP

namespace Special

theorem halves32 : ∀ γ : ZMod 32, 2 ∣ γ.val →
    ((γ.val / 2 : ℕ) : ZMod 32) + ((γ.val / 2 : ℕ) : ZMod 32) = γ := by decide

/-- The case `(n, r, m) = (8, 4, 27)`. -/
theorem rank4_27 {h B : ℝ} {γ : ZMod (3 ^ 3)} {A : Finset (ZMod (3 ^ 3))} {a : ZMod (3 ^ 3) → ℝ}
    (S : Setup (3 ^ 3) 8 h B γ A a) (hγp : 3 ^ (3 - 1) ∣ γ.val) (hr : A.card = 4) :
    ∑ z, a z ≤ ((3 ^ 3 : ℕ) : ℝ) * B := by
  have hp : Nat.Prime 3 := Nat.prime_three
  have hc3 : (A.erase 0).card = 3 := by rw [Finset.card_erase_of_mem S.zero, hr]
  obtain ⟨z0, hz0⟩ : (A.erase 0).Nonempty := by rw [← Finset.card_pos, hc3]; norm_num
  -- a generator: otherwise every nonzero class reaches the target in `≤ 6 ≤ n` steps
  obtain ⟨z1, hz1, hg⟩ : ∃ z1 ∈ A.erase 0, ¬ 3 ∣ z1.val := by
    by_contra hc
    push_neg at hc
    obtain ⟨t, -, ht, -, ht2⟩ := SetupPP.hit hp (by norm_num) S.γ0 hγp (Finset.ne_of_mem_erase hz0)
    have := S.steps (Finset.mem_of_mem_erase hz0) ht
    have := ht2 (hc z0 hz0)
    norm_num at this; omega
  have hfill : 9 • A = Finset.univ := SetupPP.fill_or_kneser hp (by norm_num) S.zero
    (Finset.mem_of_mem_erase hz1) hg (by norm_num) (by rw [hr]; norm_num)
  obtain ⟨zs, hzs, hb⟩ := S.word (T := 9) (by norm_num) (by rw [hfill]; exact Finset.mem_univ γ)
  have hh := S.hh
  have hsp := S.split hzs (M := 5 / 9) (fun z hz hzz => by
    obtain ⟨t, ht1, ht2, hz⟩ := SetupPP.other S hp (by norm_num) hγp hz
    refine hz.trans (max_le (by norm_num) ?_)
    have ht8 : (t : ℝ) ≤ 18 := by norm_num at ht2; exact_mod_cast ht2
    have ht0 : (0 : ℝ) < t := by have : 1 ≤ t := by omega
                                 exact_mod_cast this
    have : (8 : ℝ) / 18 ≤ h / t := by
      rw [div_le_div_iff₀ (by norm_num) ht0]; push_cast at hh; nlinarith
    linarith)
  rw [hr] at hsp; norm_num at hsp
  have hB1 := S.B1; norm_num at hB1
  have : max 0 (1 - h / 9) ≤ 1 / 9 := max_le (by norm_num) (by push_cast at hh; linarith)
  have hfin : ∑ z ∈ A, a z ≤ 27 * B := by
    push_cast at hb
    have : (27 : ℝ) / 11 ≤ 27 * B := by linarith
    linarith
  rw [S.sum_eq]; push_cast; norm_num; exact hfin


/-- The case `(n, r, m) = (10, 4, 32)`: `|5A'| ≤ 15` against Kneser's `16`. -/
theorem rank4_32 {h B : ℝ} {γ : ZMod 32} {A : Finset (ZMod 32)} {a : ZMod 32 → ℝ}
    (S : Setup 32 10 h B γ A a) (hr : A.card = 4) : False := by
  have h2 : 2 ∣ γ.val := S.rad 2 Nat.prime_two (by norm_num)
  set x1 : ZMod 32 := ((γ.val / 2 : ℕ) : ZMod 32)
  have hx1 : x1 + x1 = γ := halves32 γ h2
  set x2 : ZMod 32 := x1 + 16
  have hx2 : x2 + x2 = γ := by
    rw [show x2 + x2 = x1 + x1 + 32 by simp only [x2]; ring, hx1]
    have : (32 : ZMod 32) = 0 := by decide
    rw [this, add_zero]
  have hx12 : x1 ≠ x2 := by
    intro h; have : (16 : ZMod 32) = 0 := by
      have := congrArg (fun y => y - x1) h; simpa [x2] using this.symm
    exact absurd this (by decide)
  set P := 5 • A
  have hPP : 10 • A = P + P := by rw [show (10 : ℕ) = 5 + 5 by rfl, add_nsmul]
  have hne : P.Nonempty := ⟨0, zero_mem_nsmul S.zero 5⟩
  have hstP : P.addStab = 0 := stab_right_triv hne (hPP ▸ S.stab)
  have hk : 5 * 4 + 1 ≤ P.card + 5 := by
    have := kneser_nsmul ⟨0, S.zero⟩ 5 hstP
    rwa [hr] at this
  have hnot : ∀ y ∈ P, ∀ y' ∈ P, y + y' ≠ γ := by
    intro y hy y' hy' he
    exact S.avoid (by rw [hPP, ← he]; exact Finset.add_mem_add hy hy')
  set Q := P.image (fun y => γ - y)
  have hQ : Q.card = P.card := Finset.card_image_of_injective _ (sub_right_injective)
  have hd1 : Disjoint P Q := by
    rw [Finset.disjoint_left]
    intro y hy hyQ
    obtain ⟨y', hy', rfl⟩ := Finset.mem_image.mp hyQ
    exact hnot _ hy _ hy' (by abel)
  have hd2 : Disjoint (P ∪ Q) {x1, x2} := by
    rw [Finset.disjoint_right]
    intro x hx hxPQ
    have hxx : x + x = γ := by
      rcases Finset.mem_insert.mp hx with rfl | hx
      · exact hx1
      · rw [Finset.mem_singleton.mp hx]; exact hx2
    rcases Finset.mem_union.mp hxPQ with hP | hQ'
    · exact hnot _ hP _ hP hxx
    · obtain ⟨y', hy', hyx⟩ := Finset.mem_image.mp hQ'
      have : y' = x := by
        have h1 : y' = γ - x := by rw [← hyx]; abel
        rw [h1, ← hxx]; abel
      exact hnot _ hy' _ hy' (by rw [this]; exact hxx)
  have hcard := Finset.card_le_univ ((P ∪ Q) ∪ {x1, x2})
  rw [Finset.card_union_of_disjoint hd2, Finset.card_union_of_disjoint hd1, hQ,
    Finset.card_pair hx12, ZMod.card] at hcard
  omega

end Special

namespace Setup
variable {m n : ℕ} [NeZero m] {h B : ℝ} {γ : ZMod m} {A : Finset (ZMod m)} {a : ZMod m → ℝ}

theorem rank4_bound {n r m : ℕ} (hn : 6 ≤ n) (hr : 4 ≤ r) (hlow : n * (r - 1) + 2 ≤ m)
    (hhigh : 2 * m < (r + 1) * (n + 3)) : m ≤ 38 := by
  obtain ⟨r', rfl⟩ : ∃ r', r = r' + 4 := ⟨r - 4, by omega⟩
  obtain ⟨n', rfl⟩ : ∃ n', n = n' + 6 := ⟨n - 6, by omega⟩
  have e1 : (n' + 6) * (r' + 4 - 1) = (n' + 6) * (r' + 3) := by congr 1
  rw [e1] at hlow
  have hb : (n' + 3) * (r' + 1) < 8 := by nlinarith
  have hn' : n' ≤ 4 := by nlinarith
  have hr' : r' ≤ 1 := by nlinarith
  interval_cases n' <;> interval_cases r' <;> omega

/-- **Rank classification**: `∑ a ≤ m B`. -/
theorem classify (S : Setup m n h B γ A a) : ∑ z, a z ≤ (m : ℝ) * B := by
  have h2 := S.card2
  rcases Nat.lt_or_ge A.card 4 with hr | hr
  · obtain ⟨p, e, hp, he, hm, hγp, hn2⟩ := S.prime_pow (by omega)
    subst hm
    rcases (show A.card = 2 ∨ A.card = 3 by omega) with h2' | h3'
    · exact SetupPP.rank2 S hp he hγp hn2 h2'
    · exact SetupPP.rank3 S hp he hγp h3'
  · obtain ⟨p, e, hp, he, hdvd, hnd, hn2, hmin⟩ := min_avoid (NeZero.pos m) S.not_dvd S.rad
      (fun k hk hnk => (S.div k hk hnk).1)
    have hm38 := rank4_bound S.n6 hr S.low S.high'
    have hk38 : p ^ e ≤ 38 := (Nat.le_of_dvd (NeZero.pos m) hdvd).trans hm38
    rcases rank4_arith n A.card m (p ^ e) S.n6 hr S.low S.high' (pp_small hp he (by omega)) hdvd hn2
      with ⟨hn8, hr4, hm27, hk27⟩ | ⟨hn10, hr4, hm32⟩
    · have hm : m = p ^ e := hm27.trans hk27.symm
      subst hm
      have hp3 : p = 3 := by
        have : p ∣ 3 ^ 3 := by rw [show (3 : ℕ) ^ 3 = 27 by norm_num, ← hk27]; exact dvd_pow_self p (by omega)
        exact (Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp (hp.dvd_of_dvd_pow this)
      subst hp3
      have he3 : e = 3 := Nat.pow_right_injective (by norm_num : 2 ≤ 3) (hk27.trans (by norm_num))
      subst he3 hn8
      have hγp : 3 ^ (3 - 1) ∣ γ.val := hmin _ (pow_dvd_pow 3 (by norm_num)) (by norm_num)
      exact Special.rank4_27 S hγp hr4
    · subst hm32 hn10
      exact (Special.rank4_32 S hr4).elim

end Setup
end Shortcut.WIN.Ray
end

-- Shortcut.WIN.Ray.Select
section
/-! # WIN ray-price lemma: choice of `X, Y` without integration (§2 "有限和写法")

Sort `A` by cost, apply `MixedRay.two_prefixes`, add the origin to both prefixes. -/

set_option autoImplicit false
namespace Shortcut.WIN.Ray
open Finset

theorem select {G : Type*} [DecidableEq G] [Zero G] (A : Finset G) (w : G → ℝ)
    (h0 : (0 : G) ∈ A) (hw0 : w 0 = 0) (hnn : ∀ x ∈ A, 0 ≤ w x) (hlt : ∀ x ∈ A, w x < 1)
    {K : ℝ} (hK0 : 0 ≤ K) (hK : K < 2 * ∑ x ∈ A, (1 - w x)) :
    ∃ X Y : Finset G, X ⊆ A ∧ Y ⊆ A ∧ (0 : G) ∈ X ∧ (0 : G) ∈ Y ∧
      (∀ x ∈ X, ∀ y ∈ Y, w x + w y < 1) ∧ K < (X.card : ℝ) + Y.card := by
  set R := A.card with hR
  let f : Fin R → ℝ := fun i => w (A.equivFin.symm i)
  let σ := Tuple.sort f
  have hmono : Monotone (f ∘ σ) := Tuple.monotone_sort f
  let elt : ℕ → G := fun i => if hi : i < R then (A.equivFin.symm (σ ⟨i, hi⟩) : G) else 0
  let v : ℕ → ℝ := fun i => w (elt i)
  have hvi : ∀ i (hi : i < R), v i = (f ∘ σ) ⟨i, hi⟩ := by
    intro i hi; simp [v, elt, hi, f]
  have heltA : ∀ i, i < R → elt i ∈ A := by
    intro i hi; simp only [elt, hi, dite_true]; exact Finset.coe_mem _
  have hinj : Set.InjOn elt (Finset.range R : Set ℕ) := by
    intro i hi j hj hij
    simp only [Finset.coe_range, Set.mem_Iio] at hi hj
    simp only [elt, hi, hj, dite_true] at hij
    have := σ.injective (A.equivFin.symm.injective (Subtype.ext hij))
    simpa using this
  have hRpos : 0 < R := Finset.card_pos.mpr ⟨0, h0⟩
  -- the cost sum
  have hsum : ∑ i ∈ range R, v i = ∑ x ∈ A, w x := by
    rw [Finset.sum_range (fun i => v i)]
    have : ∀ i : Fin R, v i = f (σ i) := fun i => hvi i i.isLt
    simp_rw [this]
    rw [Equiv.sum_comp σ f]
    show ∑ i : Fin R, w (A.equivFin.symm i) = _
    rw [Equiv.sum_comp A.equivFin.symm (fun x : A => w x)]
    exact Finset.sum_coe_sort A w
  -- v 0 = 0
  have hv0 : v 0 = 0 := by
    obtain ⟨j, hj⟩ : ∃ j : Fin R, (A.equivFin.symm (σ j) : G) = 0 := by
      refine ⟨σ.symm (A.equivFin ⟨0, h0⟩), ?_⟩
      simp
    have hle := hmono (show (⟨0, hRpos⟩ : Fin R) ≤ j from Nat.zero_le _)
    rw [hvi 0 hRpos]
    have : (f ∘ σ) j = 0 := by simp [f, hj, hw0]
    have hnn0 : 0 ≤ v 0 := hnn _ (heltA 0 hRpos)
    rw [hvi 0 hRpos] at hnn0
    linarith
  set k := ⌊K⌋₊
  have hk1 : K < k + 1 := Nat.lt_floor_add_one K
  have hkK : (k : ℝ) ≤ K := Nat.floor_le hK0
  have he : (k : ℝ) < 2 * ((R : ℝ) - ∑ i ∈ range R, v i) := by
    rw [hsum, Finset.sum_sub_distrib] at *
    simp only [Finset.sum_const, nsmul_eq_mul, mul_one] at hK
    linarith
  obtain ⟨x, y, hx0, hy0, hxR, hyR, hkxy, hxy⟩ := Shortcut.WIN.MixedRay.two_prefixes (v := v) (k := k)
    (r := R) (fun i hi => hnn _ (heltA i hi)) hv0 (fun i hi => hlt _ (heltA i hi))
    (fun i j hij hjR => by
      have hiR : i < R := by omega
      rw [hvi i hiR, hvi j hjR]; exact hmono (show (⟨i, hiR⟩ : Fin R) ≤ ⟨j, hjR⟩ from hij))
    he
  refine ⟨insert 0 ((range x).image elt), insert 0 ((range y).image elt), ?_, ?_,
    mem_insert_self _ _, mem_insert_self _ _, ?_, ?_⟩
  · intro z hz
    rcases mem_insert.mp hz with rfl | hz
    · exact h0
    · obtain ⟨i, hi, rfl⟩ := mem_image.mp hz; exact heltA i (by simp at hi; omega)
  · intro z hz
    rcases mem_insert.mp hz with rfl | hz
    · exact h0
    · obtain ⟨i, hi, rfl⟩ := mem_image.mp hz; exact heltA i (by simp at hi; omega)
  · intro a ha b hb
    rcases mem_insert.mp ha with rfl | ha
    · rw [hw0, zero_add]
      rcases mem_insert.mp hb with rfl | hb
      · rw [hw0]; norm_num
      · obtain ⟨j, hj, rfl⟩ := mem_image.mp hb; exact hlt _ (heltA j (by simp at hj; omega))
    · obtain ⟨i, hi, rfl⟩ := mem_image.mp ha
      rcases mem_insert.mp hb with rfl | hb
      · rw [hw0, add_zero]; exact hlt _ (heltA i (by simp at hi; omega))
      · obtain ⟨j, hj, rfl⟩ := mem_image.mp hb
        exact hxy i (by simpa using hi) j (by simpa using hj)
  · have hcx : ((range x).image elt).card = x := by
      rw [card_image_of_injOn (hinj.mono (by simp; omega)), card_range]
    have hcy : ((range y).image elt).card = y := by
      rw [card_image_of_injOn (hinj.mono (by simp; omega)), card_range]
    have h1 := card_le_card (subset_insert 0 ((range x).image elt))
    have h2 := card_le_card (subset_insert 0 ((range y).image elt))
    rw [hcx] at h1; rw [hcy] at h2
    have : k + 1 ≤ (insert 0 ((range x).image elt)).card + (insert 0 ((range y).image elt)).card := by
      omega
    have : ((k + 1 : ℕ) : ℝ) ≤ (((insert 0 ((range x).image elt)).card +
        (insert 0 ((range y).image elt)).card : ℕ) : ℝ) := by exact_mod_cast this
    push_cast at this
    linarith

end Shortcut.WIN.Ray
end

-- Shortcut.WIN.Ray.Lift
section
/-! # WIN ray-price lemma: coset averages and lifts (§2 "陪集平均", (4), (5))

`φ : G →+ D` surjective; `a z` = average of `(1-w)_+` over the fibre of `z`. -/

set_option autoImplicit false
namespace Shortcut.WIN.Ray
open Finset

variable {G D : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
  [AddCommGroup D] [Fintype D] [DecidableEq D]

namespace Avg
variable (φ : G →+ D) (w : G → ℝ)

def fib (z : D) : Finset G := univ.filter (fun x => φ x = z)

def F (x : G) : ℝ := max 0 (1 - w x)

def N : ℕ := (fib φ 0).card

noncomputable def a (z : D) : ℝ := (∑ x ∈ fib φ z, F w x) / N φ

variable {φ w}

theorem mem_fib {z : D} {x : G} : x ∈ fib φ z ↔ φ x = z := by simp [fib]

theorem fib_card (hφ : Function.Surjective φ) (z : D) : (fib φ z).card = N φ := by
  obtain ⟨x0, hx0⟩ := hφ z
  refine Finset.card_nbij' (fun x => x - x0) (fun x => x + x0) ?_ ?_ ?_ ?_
  · intro x hx; simp only [coe_fib, mem_coe, mem_fib] at *; rw [map_sub, hx, hx0, sub_self]
  · intro x hx; simp only [mem_coe, mem_fib] at *; rw [map_add, hx, hx0, zero_add]
  · intro x _; simp
  · intro x _; simp
where coe_fib : True := trivial

theorem N_pos : 0 < N φ := Finset.card_pos.mpr ⟨0, mem_fib.mpr (map_zero φ)⟩

theorem F_nonneg (x : G) : 0 ≤ F w x := le_max_left _ _

theorem F_le_one (hw : ∀ x, 0 ≤ w x) (x : G) : F w x ≤ 1 :=
  max_le (by norm_num) (by linarith [hw x])

theorem total (hφ : Function.Surjective φ) :
    ∑ x, F w x = (N φ : ℝ) * ∑ z, a φ w z := by
  rw [Finset.mul_sum]
  have hN : (0 : ℝ) < N φ := by exact_mod_cast (N_pos (φ := φ))
  simp only [a, mul_div_cancel₀ _ hN.ne']
  rw [← Finset.sum_fiberwise (s := univ) (g := φ) (f := F w)]
  rfl

theorem a_nonneg (z : D) : 0 ≤ a φ w z :=
  div_nonneg (sum_nonneg fun x _ => F_nonneg x) (Nat.cast_nonneg _)

theorem a_le_one (hφ : Function.Surjective φ) (hw : ∀ x, 0 ≤ w x) (z : D) : a φ w z ≤ 1 := by
  have hN : (0 : ℝ) < N φ := by exact_mod_cast (N_pos (φ := φ))
  rw [a, div_le_one hN]
  calc ∑ x ∈ fib φ z, F w x ≤ ∑ _x ∈ fib φ z, (1 : ℝ) := sum_le_sum fun x _ => F_le_one hw x
    _ = N φ := by rw [sum_const, fib_card hφ]; simp

theorem a_off {z : D} (h : ∀ x, φ x = z → 1 ≤ w x) : a φ w z = 0 := by
  have : ∑ x ∈ fib φ z, F w x = 0 :=
    sum_eq_zero fun x hx => max_eq_left (by linarith [h x (mem_fib.mp hx)])
  rw [a, this, zero_div]

theorem active_of_pos {z : D} (h : 0 < a φ w z) : ∃ x, φ x = z ∧ w x < 1 := by
  by_contra hc
  push_neg at hc
  rw [a_off hc] at h; exact lt_irrefl _ h

/-- A lift of cost at most `1 - a z`. -/
theorem lift (hφ : Function.Surjective φ) {z : D} (hz : ∃ x, φ x = z ∧ w x < 1) :
    ∃ x, φ x = z ∧ w x ≤ 1 - a φ w z := by
  obtain ⟨x0, hx0, hw0⟩ := hz
  have hne : (fib φ z).Nonempty := ⟨x0, mem_fib.mpr hx0⟩
  obtain ⟨x, hx, hmax⟩ := Finset.exists_max_image (fib φ z) (F w) hne
  have hN : (0 : ℝ) < N φ := by exact_mod_cast (N_pos (φ := φ))
  have havg : a φ w z ≤ F w x := by
    rw [a, div_le_iff₀ hN]
    calc ∑ y ∈ fib φ z, F w y ≤ ∑ _y ∈ fib φ z, F w x := sum_le_sum fun y hy => hmax y hy
      _ = F w x * N φ := by rw [sum_const, fib_card hφ, nsmul_eq_mul, mul_comm]
  have hpos : 0 < F w x := lt_of_lt_of_le (lt_max_of_lt_right (by linarith)) (hmax x0 (mem_fib.mpr hx0))
  have hF : F w x = 1 - w x := by
    rcases le_total (1 - w x) 0 with h | h
    · exfalso; have : F w x = 0 := max_eq_left h
      linarith
    · exact max_eq_right h
  exact ⟨x, mem_fib.mp hx, by linarith⟩

/-- The paired lift of a given lift `s` of `y + z` (cf. `MixedRay.paired_lift`). -/
theorem pair (hφ : Function.Surjective φ) (hw : ∀ x, 0 ≤ w x) {y z : D}
    (hyz : 1 < a φ w y + a φ w z) {s : G} (hs : φ s = y + z) :
    ∃ x1 x2, x1 + x2 = s ∧ φ x1 = y ∧ φ x2 = z ∧ w x1 + w x2 ≤ 2 - a φ w y - a φ w z := by
  have hN : (0 : ℝ) < N φ := by exact_mod_cast (N_pos (φ := φ))
  have hA : ∑ x ∈ fib φ y, F w x = N φ * a φ w y := by rw [a, mul_div_cancel₀ _ hN.ne']
  have hB : ∑ x ∈ fib φ y, F w (s - x) = N φ * a φ w z := by
    rw [a, mul_div_cancel₀ _ hN.ne']
    refine Finset.sum_nbij' (fun x => s - x) (fun x => s - x) ?_ ?_ ?_ ?_ ?_
    · intro x hx; simp only [mem_coe, mem_fib] at *; rw [map_sub, hs, hx]; abel
    · intro x hx; simp only [mem_coe, mem_fib] at *; rw [map_sub, hs, hx]; abel
    · intro x _; simp
    · intro x _; simp
    · intro x _; rfl
  obtain ⟨y0, hy0⟩ := hφ y
  have hne : (fib φ y).Nonempty := ⟨y0, mem_fib.mpr hy0⟩
  obtain ⟨x, hx, hge⟩ : ∃ x ∈ fib φ y, a φ w y + a φ w z ≤ F w x + F w (s - x) := by
    by_contra hc
    push_neg at hc
    have hlt := Finset.sum_lt_sum_of_nonempty hne hc
    rw [sum_add_distrib, hA, hB, sum_const, fib_card hφ, nsmul_eq_mul] at hlt
    linarith
  have h1 := F_le_one hw x
  have h2 := F_le_one hw (s - x)
  have hF1 : F w x = 1 - w x := by
    rcases le_total (1 - w x) 0 with h | h
    · exfalso; have : F w x = 0 := max_eq_left h
      linarith
    · exact max_eq_right h
  have hF2 : F w (s - x) = 1 - w (s - x) := by
    rcases le_total (1 - w (s - x)) 0 with h | h
    · exfalso; have : F w (s - x) = 0 := max_eq_left h
      linarith
    · exact max_eq_right h
  refine ⟨x, s - x, by abel, mem_fib.mp hx, ?_, by linarith⟩
  rw [map_sub, hs, mem_fib.mp hx]; abel

theorem w_nsmul (hw0 : w 0 = 0) (hsub : ∀ x y, w (x + y) ≤ w x + w y) (x : G) :
    ∀ k : ℕ, w (k • x) ≤ k * w x
  | 0 => by simp [hw0]
  | k + 1 => by
    rw [succ_nsmul]
    have := w_nsmul hw0 hsub x k
    have := hsub (k • x) x
    push_cast; linarith

theorem list_lift (hw0 : w 0 = 0) (hsub : ∀ x y, w (x + y) ≤ w x + w y) {c : ℝ} :
    ∀ L : List D, (∀ y ∈ L, ∃ x, φ x = y ∧ w x ≤ c) → ∃ R, φ R = L.sum ∧ w R ≤ L.length * c
  | [], _ => ⟨0, by simp, by simp [hw0]⟩
  | y :: L, hL => by
    obtain ⟨x, hx, hwx⟩ := hL y (by simp)
    obtain ⟨R, hR, hwR⟩ := list_lift hw0 hsub L (fun y' hy' => hL y' (List.mem_cons_of_mem _ hy'))
    refine ⟨x + R, by rw [map_add, hx, hR, List.sum_cons], ?_⟩
    have := hsub x R
    simp only [List.length_cons]; push_cast; linarith

/-- **(4)**: a class whose `t`-fold is the target. -/
theorem H4 (hφ : Function.Surjective φ) (hw : ∀ x, 0 ≤ w x) (hw0 : w 0 = 0)
    (hsub : ∀ x y, w (x + y) ≤ w x + w y) {ν : G} {h : ℝ} (hwν : h ≤ w ν) :
    ∀ z (t : ℕ), 2 ≤ t → t • z = φ ν → a φ w z ≤ max (1 / 2) (1 - h / t) := by
  intro z t ht htz
  have ht0 : (0 : ℝ) < t := by exact_mod_cast (show 0 < t by omega)
  refine Shortcut.WIN.MixedRay.self_pair ht0 (fun hzz => ?_)
  have hpos : 0 < a φ w z := by linarith
  obtain ⟨x, hx, hwx⟩ := lift hφ (active_of_pos hpos)
  set s := ν - (t - 2) • x
  have hs : φ s = z + z := by
    simp only [s, map_sub, map_nsmul, hx, ← htz]
    rw [show t = (t - 2) + 2 by omega, add_nsmul]
    simp only [show t - 2 + 2 - 2 = t - 2 by omega]
    rw [two_nsmul]; abel
  obtain ⟨x1, x2, h12, -, -, hw12⟩ := pair hφ hw hzz hs
  have hν : ν = (t - 2) • x + (x1 + x2) := by rw [h12]; simp [s]
  have h1 := hsub ((t - 2) • x) (x1 + x2)
  have h2 := hsub x1 x2
  have h3 := w_nsmul hw0 hsub x (t - 2)
  have hcast : ((t - 2 : ℕ) : ℝ) = t - 2 := by rw [Nat.cast_sub ht]; norm_num
  rw [hcast] at h3
  have h4 : ((t : ℝ) - 2) * w x ≤ ((t : ℝ) - 2) * (1 - a φ w z) :=
    mul_le_mul_of_nonneg_left hwx (by have : (2 : ℝ) ≤ t := by exact_mod_cast ht
                                      linarith)
  rw [← hν] at h1
  nlinarith

/-- **(5)**: a target word in active classes; the cheapest letter pays with the zero class. -/
theorem H5 (hφ : Function.Surjective φ) (hw : ∀ x, 0 ≤ w x) (hw0 : w 0 = 0)
    (hsub : ∀ x y, w (x + y) ≤ w x + w y) {ν : G} {h : ℝ} (hwν : h ≤ w ν) :
    ∀ L : List D, L ≠ [] → (∀ y ∈ L, ∃ x, φ x = y ∧ w x < 1) → L.sum = φ ν →
      ∃ z ∈ L, a φ w 0 + a φ w z ≤ 1 + max 0 (1 - h / L.length) := by
  intro L hL hact hsum
  have hne : L.toFinset.Nonempty := by
    obtain ⟨y, hy⟩ := List.exists_mem_of_ne_nil L hL
    exact ⟨y, List.mem_toFinset.mpr hy⟩
  obtain ⟨z, hzL, hmin⟩ := Finset.exists_min_image L.toFinset (a φ w) hne
  rw [List.mem_toFinset] at hzL
  refine ⟨z, hzL, ?_⟩
  set rest := L.erase z
  have hlen : rest.length = L.length - 1 := List.length_erase_of_mem hzL
  have hlen1 : 1 ≤ L.length := List.length_pos_iff.mpr hL
  obtain ⟨R, hR, hwR⟩ := list_lift hw0 hsub (c := 1 - a φ w z) rest (fun y hy => by
    have hyL := List.mem_of_mem_erase hy
    obtain ⟨x, hx, hwx⟩ := lift hφ (hact y hyL)
    exact ⟨x, hx, by linarith [hmin y (List.mem_toFinset.mpr hyL)]⟩)
  have ht0 : (0 : ℝ) < L.length := by exact_mod_cast hlen1
  refine Shortcut.WIN.MixedRay.zero_pair ht0 (a_le_one hφ hw 0) (fun h1 => ?_)
    (by exact_mod_cast hlen1)
  have hs : φ (ν - R) = 0 + z := by
    rw [map_sub, hR, ← hsum, ← List.sum_erase hzL]; abel
  obtain ⟨x1, x2, h12, -, -, hw12⟩ := pair hφ hw h1 hs
  have hν : ν = R + (x1 + x2) := by rw [h12]; abel
  have e1 := hsub R (x1 + x2)
  have e2 := hsub x1 x2
  rw [← hν] at e1
  rw [hlen] at hwR
  have hc : ((L.length - 1 : ℕ) : ℝ) = L.length - 1 := by rw [Nat.cast_sub hlen1]; norm_num
  rw [hc] at hwR
  nlinarith [a_le_one hφ hw z, a_nonneg (φ := φ) (w := w) z]

end Avg
end Shortcut.WIN.Ray
end

-- Shortcut.WIN.Ray.Main
section
/-! # WIN: the finite-group ray-price lemma (E361_Window §2, (1))

`ray_price`: `G` finite cyclic, `0 ≠ ν ∈ pG` for every prime `p ∣ |G|`, `n ≥ 6`, every
subgroup avoiding `ν` has index `≥ n+2`, `h ≥ n`,
`B ≥ max{1/(n+3), 1-h/(n+1), 1/[G:L] (ν ∉ L)}`; `w ≥ 0` subadditive, `w 0 = 0`, `w ν ≥ h`. Then
`∑ (1-w)_+ ≤ B |G|`. -/

set_option autoImplicit false
open scoped Pointwise
namespace Shortcut.WIN.Ray
open Finset

/-- The quotient by `U` as `ZMod [G:U]`. -/
theorem exists_quot_zmod' {G : Type*} [AddCommGroup G] [IsAddCyclic G] (U : AddSubgroup G) :
    ∃ φ : G →+ ZMod U.index, Function.Surjective φ ∧ φ.ker = U := by
  have hc : IsAddCyclic (G ⧸ U) :=
    isAddCyclic_of_surjective (QuotientAddGroup.mk' U) (QuotientAddGroup.mk'_surjective U)
  let e : ZMod (Nat.card (G ⧸ U)) ≃+ G ⧸ U := zmodAddCyclicAddEquiv hc
  refine ⟨e.symm.toAddMonoidHom.comp (QuotientAddGroup.mk' U), ?_, ?_⟩
  · exact e.symm.surjective.comp (QuotientAddGroup.mk'_surjective U)
  · ext x
    show e.symm (QuotientAddGroup.mk' U x) = 0 ↔ x ∈ U
    rw [AddEquiv.map_eq_zero_iff, QuotientAddGroup.mk'_apply, QuotientAddGroup.eq_zero_iff]

theorem exists_quot_zmod {G : Type*} [AddCommGroup G] [IsAddCyclic G] (U : AddSubgroup G) :
    ∃ (m : ℕ) (φ : G →+ ZMod m), m = U.index ∧ Function.Surjective φ ∧ φ.ker = U :=
  let ⟨φ, h1, h2⟩ := exists_quot_zmod' U
  ⟨U.index, φ, rfl, h1, h2⟩

theorem image_nsmul {G D : Type*} [AddCommGroup G] [DecidableEq G] [AddCommGroup D]
    [DecidableEq D] (φ : G →+ D) (s : Finset G) : ∀ k : ℕ, (k • s).image φ = k • (s.image φ)
  | 0 => by simp; rfl
  | k + 1 => by rw [succ_nsmul, succ_nsmul, Finset.image_add, image_nsmul φ s k]

/-- The case `c ≤ r` of (2): only `(n, m) = (6, 13)`. -/
theorem small_case (n r c m : ℕ) (hn : 6 ≤ n) (hc3 : 3 ≤ c) (hcr : c ≤ r)
    (hlow : (n - 1) * (r - 1) + c ≤ m) (hhigh : 2 * m < c * (n + 3)) : n = 6 ∧ m = 13 := by
  obtain ⟨n', rfl⟩ : ∃ n', n = n' + 6 := ⟨n - 6, by omega⟩
  obtain ⟨r', rfl⟩ : ∃ r', r = r' + 3 := ⟨r - 3, by omega⟩
  have e1 : (n' + 6 - 1) * (r' + 3 - 1) = (n' + 5) * (r' + 2) := by congr 1
  rw [e1] at hlow
  have h1 : 2 * ((n' + 5) * (r' + 2)) < c * (n' + 7) := by nlinarith
  have h2 : 2 * ((n' + 5) * (r' + 2)) < (r' + 3) * (n' + 7) := by nlinarith
  have hn' : n' = 0 := by nlinarith
  have hr' : r' = 0 := by subst hn'; nlinarith
  subst hn' hr'
  omega

/-- Values of `w` on `(k+1) • A` stay below `k+1`. -/
theorem w_lt_on_nsmul {G : Type*} [AddCommGroup G] [DecidableEq G] {w : G → ℝ}
    (hsub : ∀ x y, w (x + y) ≤ w x + w y) {A : Finset G} (hA : ∀ x ∈ A, w x < 1) :
    ∀ k : ℕ, ∀ s ∈ (k + 1) • A, w s < k + 1
  | 0, s, hs => by simpa using hA s (by simpa using hs)
  | k + 1, s, hs => by
    rw [succ_nsmul, Finset.mem_add] at hs
    obtain ⟨u, hu, v, hv, rfl⟩ := hs
    have := w_lt_on_nsmul hsub hA k u hu
    have := hA v hv
    have := hsub u v
    push_cast; linarith

/-- `(p • y).val` is divisible by `p` when `p ∣ m`. -/
theorem dvd_val_nsmul {m p : ℕ} [NeZero m] (hp : p ∣ m) (y : ZMod m) : p ∣ (p • y).val := by
  rw [nsmul_eq_mul, ZMod.val_mul, ZMod.val_natCast]
  exact (Nat.dvd_mod_iff hp).2 (Dvd.dvd.mul_right ((Nat.dvd_mod_iff hp).2 dvd_rfl) _)

/-- The subgroup `{x : k ∣ (φ x).val}` has index `k`. -/
theorem index_dvd_sub {G : Type*} [AddCommGroup G] {m k : ℕ} [NeZero m] (φ : G →+ ZMod m)
    (hφ : Function.Surjective φ) (hk : k ∣ m) :
    ∃ L : AddSubgroup G, L.index = k ∧ ∀ x, x ∈ L ↔ k ∣ (φ x).val := by
  haveI : NeZero k := ⟨fun h => by subst h; exact NeZero.ne m (Nat.eq_zero_of_zero_dvd hk)⟩
  set ψ : G →+ ZMod k := (ZMod.castHom hk (ZMod k)).toAddMonoidHom.comp φ
  have hψ : Function.Surjective ψ := (ZMod.castHom_surjective hk).comp hφ
  refine ⟨ψ.ker, ?_, ?_⟩
  · rw [AddSubgroup.index_ker, AddMonoidHom.range_eq_top.mpr hψ]
    simp [Nat.card_eq_fintype_card, ZMod.card]
  · intro x
    rw [AddMonoidHom.mem_ker]
    show ZMod.castHom hk (ZMod k) (φ x) = 0 ↔ _
    rw [ZMod.castHom_apply, ZMod.cast_eq_val, ZMod.natCast_eq_zero_iff]

/-- **The ray-price lemma (1).** -/
theorem ray_price {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G] [IsAddCyclic G]
    {ν : G} (hν : ν ≠ 0) (hrad : ∀ p : ℕ, p.Prime → p ∣ Fintype.card G → ∃ x : G, p • x = ν)
    {n : ℕ} (hn : 6 ≤ n) (hidx : ∀ L : AddSubgroup G, ν ∉ L → n + 2 ≤ L.index)
    {h B : ℝ} (hh : (n : ℝ) ≤ h) (hB1 : 1 / ((n : ℝ) + 3) ≤ B) (hB2 : 1 - h / ((n : ℝ) + 1) ≤ B)
    (hBL : ∀ L : AddSubgroup G, ν ∉ L → 1 / (L.index : ℝ) ≤ B)
    {w : G → ℝ} (hw : ∀ x, 0 ≤ w x) (hw0 : w 0 = 0) (hsub : ∀ x y, w (x + y) ≤ w x + w y)
    (hwν : h ≤ w ν) :
    ∑ x, max 0 (1 - w x) ≤ B * Fintype.card G := by
  classical
  by_contra hcon
  push_neg at hcon
  have hn0 : (0 : ℝ) ≤ n := by positivity
  have hB0 : 0 < B := lt_of_lt_of_le (by positivity) hB1
  -- the cheap labels
  set A := univ.filter (fun x => w x < 1) with hAdef
  have hAw : ∀ x ∈ A, w x < 1 := fun x hx => (mem_filter.mp hx).2
  have h0A : (0 : G) ∈ A := mem_filter.mpr ⟨mem_univ _, by rw [hw0]; norm_num⟩
  have hsumA : ∑ x, max 0 (1 - w x) = ∑ x ∈ A, (1 - w x) := by
    rw [hAdef, Finset.sum_filter]
    refine Finset.sum_congr rfl fun x _ => ?_
    split_ifs with hx
    · exact max_eq_right (by linarith)
    · exact max_eq_left (by push_neg at hx; linarith)
  -- choice of X, Y
  obtain ⟨X, Y, hXA, hYA, hX0, hY0, hXY, hcard⟩ := select A w h0A hw0 (fun x _ => hw x) hAw
    (K := 2 * B * Fintype.card G) (by positivity) (by rw [← hsumA]; linarith)
  have hXYA : X + Y ⊆ A := by
    intro s hs
    obtain ⟨x, hx, y, hy, rfl⟩ := Finset.mem_add.mp hs
    exact mem_filter.mpr ⟨mem_univ _, lt_of_le_of_lt (hsub x y) (hXY x hx y hy)⟩
  -- the sumset S ⊆ nA
  set S := (n - 1) • A + (X + Y) with hSdef
  have hn1 : n = (n - 1) + 1 := by omega
  have hSn : S ⊆ n • A := by
    intro s hs
    obtain ⟨u, hu, v, hv, rfl⟩ := Finset.mem_add.mp hs
    rw [hn1, succ_nsmul]
    exact Finset.add_mem_add hu (hXYA hv)
  have hSw : ∀ s ∈ S, w s < n := by
    intro s hs
    have := w_lt_on_nsmul hsub hAw (n - 1) s (by rw [← hn1]; exact hSn hs)
    have hc : ((n - 1 : ℕ) : ℝ) + 1 = n := by
      rw [Nat.cast_sub (by omega)]; push_cast; ring
    linarith
  have hνS : ν ∉ S := fun hs => by linarith [hSw ν hs]
  have hS0 : (0 : G) ∈ S := by
    have := Finset.add_mem_add (zero_mem_nsmul (C := G) h0A (n - 1)) (Finset.add_mem_add hX0 hY0)
    simpa using this
  -- the stabiliser U and the quotient map φ
  set U := AddAction.stabilizer G (S : Set G) with hU
  have hmemU : ∀ g, g ∈ U ↔ g +ᵥ (S : Set G) = S := fun g => AddAction.mem_stabilizer_iff
  have hνU : ν ∉ U := by
    intro hν'
    apply hνS
    have : ν + 0 ∈ (ν +ᵥ (S : Set G)) := Set.vadd_mem_vadd_set hS0
    rw [(hmemU ν).mp hν', add_zero] at this
    exact this
  obtain ⟨m, φ, hm, hφ, hker⟩ := exists_quot_zmod U
  haveI : NeZero m := ⟨hm ▸ U.index_ne_zero_of_finite⟩
  have hkerU : ∀ x, φ x = 0 ↔ x ∈ U := fun x => by rw [← hker]; exact AddMonoidHom.mem_ker.symm
  -- S is saturated
  have hsat : ∀ x s, s ∈ S → φ x = φ s → x ∈ S := by
    intro x s hs hxs
    have hU' : x - s ∈ U := (hkerU _).mp (by rw [map_sub, hxs, sub_self])
    have : (x - s) + s ∈ ((x - s) +ᵥ (S : Set G)) := Set.vadd_mem_vadd_set hs
    rw [(hmemU _).mp hU', sub_add_cancel] at this
    exact this
  -- images
  set A' := A.image φ
  set X' := X.image φ
  set Y' := Y.image φ
  set S' := S.image φ
  have hS' : S' = (n - 1) • A' + (X' + Y') := by
    simp only [S', A', X', Y', hSdef, Finset.image_add, image_nsmul]
  have hA'ne : A'.Nonempty := ⟨0, mem_image.mpr ⟨0, h0A, map_zero φ⟩⟩
  have hXY'ne : (X' + Y').Nonempty := ⟨0, by
    have := Finset.add_mem_add (mem_image_of_mem φ hX0) (mem_image_of_mem φ hY0)
    simpa using this⟩
  have hS'ne : S'.Nonempty := ⟨0, mem_image.mpr ⟨0, hS0, map_zero φ⟩⟩
  -- trivial stabiliser of S'
  have hstab : S'.addStab = 0 := by
    ext c
    rw [Finset.mem_zero]
    constructor
    · intro hc
      rw [Finset.mem_addStab hS'ne] at hc
      obtain ⟨g, rfl⟩ := hφ c
      have hgS : ∀ s ∈ S, g + s ∈ S := by
        intro s hs
        have : φ g + φ s ∈ φ g +ᵥ S' := Finset.vadd_mem_vadd_finset (mem_image_of_mem φ hs)
        rw [hc] at this
        obtain ⟨s', hs', he⟩ := mem_image.mp this
        exact hsat _ s' hs' (by rw [map_add, he])
      have hgS' : g +ᵥ S = S := by
        apply Finset.eq_of_subset_of_card_le
        · intro y hy
          obtain ⟨s, hs, rfl⟩ := Finset.mem_vadd_finset.mp hy
          exact hgS s hs
        · rw [Finset.card_vadd_finset]
      have : g ∈ U := by
        rw [hmemU, ← Finset.coe_vadd_finset, hgS']
      exact (hkerU g).mpr this
    · intro hc; rw [hc]; exact Finset.zero_mem_addStab.mpr hS'ne
  -- the target
  set γ := φ ν
  have hγ0 : γ ≠ 0 := fun h0 => hνU ((hkerU ν).mp h0)
  have hγS' : γ ∉ S' := by
    intro hγ
    obtain ⟨s, hs, he⟩ := mem_image.mp hγ
    exact hνS (hsat ν s hs he.symm)
  -- Kneser
  have k1 := kneser_iter hA'ne hXY'ne (n - 1) (by rw [← hS']; exact hstab)
  rw [← hS'] at k1
  have hstXY : (X' + Y').addStab = 0 := by
    apply stab_right_triv (P := (n - 1) • A') ⟨0, zero_mem_nsmul (mem_image.mpr ⟨0, h0A, map_zero φ⟩) _⟩
    rw [← hS']; exact hstab
  have k2 := kneser_triv hstXY
  have hXY'A' : X' + Y' ⊆ A' := by
    rw [show X' + Y' = (X + Y).image φ by simp [X', Y', Finset.image_add]]
    exact Finset.image_subset_image hXYA
  have k3 := Finset.card_le_card hXY'A'
  have k4 : S'.card + 1 ≤ m := by
    have h1 : S' ⊆ univ.erase γ := fun x hx => mem_erase.mpr ⟨fun h => hγS' (h ▸ hx), mem_univ _⟩
    have := Finset.card_le_card h1
    rw [card_erase_of_mem (mem_univ _), card_univ, ZMod.card] at this
    have : 0 < m := NeZero.pos m
    omega
  -- fibres: |G| = N m, |X| ≤ N |X'|
  set N := Avg.N φ
  have hNpos : 0 < N := Avg.N_pos
  have hGN : Fintype.card G = m * N := by
    rw [← Finset.card_univ, Finset.card_eq_sum_card_fiberwise (f := φ) (t := univ)
      (fun x _ => mem_coe.mpr (mem_univ _))]
    rw [Finset.sum_congr rfl (fun z _ => show (univ.filter fun a => φ a = z).card = N from
      Avg.fib_card hφ z), sum_const, card_univ, ZMod.card, smul_eq_mul]
  have hfib : ∀ T : Finset G, T.card ≤ N * (T.image φ).card := by
    intro T
    apply Finset.card_le_mul_card_image
    intro z _
    calc _ ≤ (Avg.fib φ z).card := by
          apply Finset.card_le_card
          intro x hx
          exact Avg.mem_fib.mpr (mem_filter.mp hx).2
      _ = N := Avg.fib_card hφ z
  have hcX := hfib X
  have hcY := hfib Y
  set c := X'.card + Y'.card with hc
  set r := A'.card with hr
  have hNR : (0 : ℝ) < N := by exact_mod_cast hNpos
  have hmR : (0 : ℝ) < m := by exact_mod_cast NeZero.pos m
  have hc2 : 2 * B * m < c := by
    have h1 : ((X.card + Y.card : ℕ) : ℝ) ≤ ((N * c : ℕ) : ℝ) := by
      exact_mod_cast (show X.card + Y.card ≤ N * c by rw [hc]; nlinarith)
    push_cast at h1
    rw [hGN] at hcard; push_cast at hcard
    have : (N : ℝ) * (2 * B * m) < N * c := by nlinarith
    exact lt_of_mul_lt_mul_left this hNR.le
  have hBm : 1 ≤ B * m := by
    have := hBL U hνU
    rw [← hm, div_le_iff₀ hmR] at this; linarith
  have hc3 : 3 ≤ c := by
    have : (2 : ℝ) < c := by linarith
    have : 2 < c := by exact_mod_cast this
    omega
  have hhigh : 2 * m < c * (n + 3) := by
    have h1 := hB1
    rw [div_le_iff₀ (by positivity)] at h1
    have : (2 * m : ℝ) < c * (n + 3) := by nlinarith
    exact_mod_cast this
  have hlow : (n - 1) * (r - 1) + c ≤ m := by
    have hr1 : 1 ≤ r := Finset.card_pos.mpr hA'ne
    have e1 : (n - 1) * r = (n - 1) * (r - 1) + (n - 1) := by
      conv_lhs => rw [show r = (r - 1) + 1 by omega]
      ring
    rw [e1] at k1
    omega
  -- c = r + 1
  have hcr : c = r + 1 := by
    by_contra hne
    have hle : c ≤ r := by omega
    obtain ⟨-, h13⟩ := small_case n r c m hn hc3 hle hlow hhigh
    have hm13 : m ∣ Fintype.card G := ⟨N, hGN⟩
    obtain ⟨x, hx⟩ := hrad 13 (by norm_num) (h13 ▸ hm13)
    apply hγ0
    simp only [γ]
    rw [← hx, map_nsmul]
    subst h13
    rw [nsmul_eq_mul, ZMod.natCast_self, zero_mul]
  have hXYeq : X' + Y' = A' := Finset.eq_of_subset_of_card_le hXY'A' (by omega)
  have hnA : n • A' = S' := by
    rw [hS', hXYeq, hn1, succ_nsmul, ← hn1]
  -- the rank classification
  have S0 : Setup m n h B γ A' (Avg.a φ w) := {
    n6 := hn
    hh := hh
    B1 := hB1
    B2 := hB2
    γ0 := hγ0
    rad := by
      intro p hp hpm
      have hpG : p ∣ Fintype.card G := hpm.trans ⟨N, hGN⟩
      obtain ⟨x, hx⟩ := hrad p hp hpG
      simp only [γ]; rw [← hx, map_nsmul]
      exact dvd_val_nsmul hpm (φ x)
    div := by
      intro k hk hnk
      obtain ⟨L, hLi, hL⟩ := index_dvd_sub φ hφ hk
      have hνL : ν ∉ L := fun h' => hnk ((hL ν).mp h')
      exact ⟨hLi ▸ hidx L hνL, hLi ▸ hBL L hνL⟩
    zero := mem_image.mpr ⟨0, h0A, map_zero φ⟩
    avoid := by rw [hnA]; exact hγS'
    stab := by rw [hnA]; exact hstab
    low := by
      show n * (r - 1) + 2 ≤ m
      have hr1 : 1 ≤ r := Finset.card_pos.mpr hA'ne
      have e1 : (n - 1) * (r - 1) + (r - 1) = n * (r - 1) := by
        conv_rhs => rw [hn1]
        ring
      omega
    high := by
      have : ((r : ℕ) : ℝ) + 1 = (c : ℝ) := by rw [hcr]; push_cast; ring
      rw [← hr, this]; exact hc2
    a0 := fun z => Avg.a_nonneg z
    off := by
      intro z hz
      apply Avg.a_off
      intro x hx
      by_contra hlt
      push_neg at hlt
      exact hz (mem_image.mpr ⟨x, mem_filter.mpr ⟨mem_univ _, hlt⟩, hx⟩)
    H4 := Avg.H4 hφ hw hw0 hsub hwν
    H5 := fun L hL hLA hLs => Avg.H5 hφ hw hw0 hsub hwν L hL (fun y hy => by
      obtain ⟨x, hx, rfl⟩ := mem_image.mp (hLA y hy)
      exact ⟨x, rfl, hAw x hx⟩) hLs }
  have hcl := S0.classify
  have htot := Avg.total (φ := φ) (w := w) hφ
  have : ∑ x, Avg.F w x = ∑ x, max 0 (1 - w x) := rfl
  rw [this] at htot
  rw [hGN] at hcon
  push_cast at hcon
  have : (N : ℝ) * ∑ z, Avg.a φ w z ≤ N * (m * B) := mul_le_mul_of_nonneg_left hcl hNR.le
  linarith

end Shortcut.WIN.Ray
end
