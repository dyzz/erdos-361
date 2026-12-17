module
public import Shortcut.W8LOW.Low.Reflect

@[expose] public section


/-! # W8LOW: the `P_j` window bound of prop:cj-unirec (before taking the supremum over indices)

`window_Pj`: if `ν ∈ 2Q`, `j ≥ 1`, `t ≥ 0`, `j t ≤ 1 + a` and `w(t) > 1/j`, there is `H ∋ σ`, `ν ∉ H`, index `I`,
with `w(t) ≤ r/I` and `j r + 2 + 2·1_{2∣j, 2∣I} ≤ I + j` where `r = r_H(t)`, i.e. `R_H(t) = r/I ≤ f_j(I)`
(`f_j(I) = (1 + ⌊(I-2-2·1_{2∣I,2∣j})/j⌋)/I`). If moreover no `H`-class is half-full and `0 < t ≤ d`,
`w(t) ≤ r/(2I)` (`wq_le_cls_half`); so `w(t) ≤ ψ_I(f_j(I))` as in the paper. -/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

open scoped Pointwise Classical

namespace Shortcut.W8LOW.Low

open Erdos361.Final

variable {Q : Type*} [Fintype Q] [AddCommGroup Q] {Ω : Q → Set ℝ} {a : ℝ} {σ ν : Q}

/-- **the `P_j` window bound** -/
theorem window_Pj (hΩ : TargetAdmissible Ω ν) (ha : 0 < a) (hσ : a ∈ Ω σ) {μ : Q} (hμ : ν = μ + μ)
    {j : ℕ} (hj : 1 ≤ j) {t : ℝ} (ht : 0 ≤ t) (hjt : j * t ≤ 1 + a) (hw : 1 / (j : ℝ) < wq Ω a t) :
    ∃ H : AddSubgroup Q, σ ∈ H ∧ ν ∉ H ∧ wq Ω a t ≤ (cls Ω t H).card / H.index ∧
      j * (cls Ω t H).card + 2 + (if 2 ∣ j ∧ 2 ∣ H.index then 2 else 0) ≤ H.index + j := by
  have hjpos : (0 : ℝ) < j := by exact_mod_cast hj
  have hw' : 1 < (j : ℝ) * wq Ω a t := by
    rw [div_lt_iff₀ hjpos] at hw; linarith
  by_cases hev : 2 ∣ j
  · obtain ⟨m, rfl⟩ := hev
    obtain ⟨H, h1, h2, h3⟩ := window_even' hΩ ha hσ hμ (List.replicate m t)
      (fun s hs => (List.eq_of_mem_replicate hs) ▸ ht) (by simp; push_cast at hjt; linarith)
      (by simp; push_cast at hw'; linarith)
    refine ⟨H, h1, h2, wq_le_cls hΩ ha H t, ?_⟩
    simp only [List.map_replicate, List.sum_replicate, smul_eq_mul, List.length_replicate] at h3
    have e : 2 * m * (cls Ω t H).card = 2 * (m * (cls Ω t H).card) := by ring
    by_cases hI : 2 ∣ H.index
    · rw [if_pos hI] at h3; rw [if_pos ⟨dvd_mul_right 2 m, hI⟩]; omega
    · rw [if_neg hI] at h3; rw [if_neg (fun h => hI h.2)]; omega
  · obtain ⟨H, h1, h2, h3⟩ := window_rep hΩ ha hσ ht hjt hw'
    refine ⟨H, h1, h2, wq_le_cls hΩ ha H t, ?_⟩
    rw [if_neg (fun h => hev h.1)]
    omega

theorem one_le_cls (hΩ : TargetAdmissible Ω ν) (H : AddSubgroup Q) {t : ℝ} (ht : 0 ≤ t) :
    1 ≤ (cls Ω t H).card :=
  Finset.card_pos.2 ⟨_, mem_img.2 ⟨0, Finset.mem_filter.2 ⟨Finset.mem_univ _, 0, hΩ.origin, le_rfl, ht⟩, rfl⟩⟩

/-- **the pair bound `Z_I`**: two times with multiplicities `m, n ≥ 1`, `m t + n s ≤ 1 + a`,
`m w(t) + n w(s) > 1` ⇒ ∃ `H ∋ σ`, `ν ∉ H` with
`m r_H(t) + n r_H(s) ≤ (m+n) + g⌊(I-2-2·1_{2∣g,2∣I})/g⌋`, `g = gcd(m,n)` -/
theorem window_pair_Z (hΩ : TargetAdmissible Ω ν) (ha : 0 < a) (hσ : a ∈ Ω σ) {μ : Q} (hμ : ν = μ + μ)
    {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) {t s : ℝ} (ht : 0 ≤ t) (hs : 0 ≤ s)
    (hkt : m * t + n * s ≤ 1 + a) (hw : 1 < m * wq Ω a t + n * wq Ω a s) :
    ∃ H : AddSubgroup Q, σ ∈ H ∧ ν ∉ H ∧
      m * (cls Ω t H).card + n * (cls Ω s H).card ≤
        (m + n) + Nat.gcd m n * ((H.index - 2 - (if 2 ∣ Nat.gcd m n ∧ 2 ∣ H.index then 2 else 0)) /
          Nat.gcd m n) := by
  set g := Nat.gcd m n with hg
  have hgpos : 0 < g := Nat.gcd_pos_of_pos_left _ hm
  -- the basic inequality `m(r₁-1) + n(r₂-1) + 2 + e ≤ I`
  have key : ∃ H : AddSubgroup Q, σ ∈ H ∧ ν ∉ H ∧
      m * (cls Ω t H).card + n * (cls Ω s H).card + 2 + (if 2 ∣ g ∧ 2 ∣ H.index then 2 else 0) ≤
        H.index + m + n := by
    by_cases hev : 2 ∣ g
    · obtain ⟨m', rfl⟩ : 2 ∣ m := hev.trans (Nat.gcd_dvd_left m n)
      obtain ⟨n', rfl⟩ : 2 ∣ n := hev.trans (Nat.gcd_dvd_right _ n)
      obtain ⟨H, h1, h2, h3⟩ := window_even' hΩ ha hσ hμ (List.replicate m' t ++ List.replicate n' s)
        (fun x hx => by
          rcases List.mem_append.1 hx with h | h
          · exact (List.eq_of_mem_replicate h) ▸ ht
          · exact (List.eq_of_mem_replicate h) ▸ hs)
        (by simp; push_cast at hkt; linarith) (by simp; push_cast at hw; linarith)
      refine ⟨H, h1, h2, ?_⟩
      simp only [List.map_append, List.map_replicate, List.sum_append, List.sum_replicate, smul_eq_mul,
        List.length_append, List.length_replicate] at h3
      have e1 : 2 * m' * (cls Ω t H).card = 2 * (m' * (cls Ω t H).card) := by ring
      have e2 : 2 * n' * (cls Ω s H).card = 2 * (n' * (cls Ω s H).card) := by ring
      by_cases hI : 2 ∣ H.index
      · rw [if_pos hI] at h3; rw [if_pos ⟨hev, hI⟩]; omega
      · rw [if_neg hI] at h3; rw [if_neg (fun h => hI h.2)]; omega
    · obtain ⟨H, h1, h2, h3⟩ := window_pair hΩ ha hσ ht hs hkt hw
      exact ⟨H, h1, h2, by rw [if_neg (fun h => hev h.1)]; omega⟩
  obtain ⟨H, h1, h2, h3⟩ := key
  refine ⟨H, h1, h2, ?_⟩
  obtain ⟨r1, hr1⟩ : ∃ r, (cls Ω t H).card = r + 1 :=
    ⟨_, (Nat.succ_pred_eq_of_pos (one_le_cls hΩ H (t := t) ht)).symm⟩
  obtain ⟨r2, hr2⟩ : ∃ r, (cls Ω s H).card = r + 1 :=
    ⟨_, (Nat.succ_pred_eq_of_pos (one_le_cls hΩ H (t := s) hs)).symm⟩
  rw [hr1, hr2] at h3 ⊢
  set e := if 2 ∣ g ∧ 2 ∣ H.index then 2 else 0
  rw [mul_add, mul_add, mul_one, mul_one] at h3 ⊢
  have hXg : g ∣ m * r1 + n * r2 := Nat.dvd_add (Dvd.dvd.mul_right (Nat.gcd_dvd_left m n) _)
    (Dvd.dvd.mul_right (Nat.gcd_dvd_right m n) _)
  have hXle : m * r1 + n * r2 ≤ H.index - 2 - e := by omega
  obtain ⟨c, hc⟩ := hXg
  have hcle : c ≤ (H.index - 2 - e) / g := by
    rw [Nat.le_div_iff_mul_le hgpos]; rw [hc] at hXle; linarith [mul_comm g c]
  have := Nat.mul_le_mul_left g hcle
  omega

end Shortcut.W8LOW.Low

#print axioms Shortcut.W8LOW.Low.window_Pj
#print axioms Shortcut.W8LOW.Low.window_pair_Z
