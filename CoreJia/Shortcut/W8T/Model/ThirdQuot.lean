module
public import Shortcut.W8T.Model.ThirdTime
public import Shortcut.W8T.Model.ThirdCoef

@[expose] public section


/-! # The quotient `QD` of a legal word with window sum `> 1` (`prop:cj-third-large`, `ℓ > 7`) -/

set_option autoImplicit false

noncomputable section
open Finset
open scoped Classical

namespace Shortcut.W8T.Model
open Erdos361.Final Erdos361.W0Contract Shortcut.W8LOW.Low Shortcut.W8LOW.P8 Shortcut.W8T.R8All

variable {Q : Type*} [Fintype Q] [AddCommGroup Q]

/-- the hypotheses of `prop:cj-third-large` (`ℓ > 7`) on an admissible family, in the normalisation
`p = 12/67`, `h_* = 220/67` -/
structure TH (Ω : Q → Set ℝ) (a d : ℝ) (σ ν μ : Q) (U : ℝ) : Prop where
  adm : TargetAdmissible Ω ν
  ha : 0 < a
  hσ : a ∈ Ω σ
  least : ∀ g x, x ∈ Ω g → 0 < x → a ≤ x
  hμ : ν = μ + μ
  had : 2 * a < d
  hd3 : 3 * d ≤ 1
  hX : IdxHyp Ω a d σ ν 23 11 3
  hmin : ∀ K : AddSubgroup Q, σ ∈ K → ν ∉ K → K.index < 24 → ∀ k : Q ⧸ K, ¬ HalfFull Ω a d K k
  hfam : ∀ (j : ℕ) (t : ℝ), 0 ≤ t → (j + 2) * t ≤ 1 + a → FamAvoid Ω σ ν j t
  hU : d / a ≤ U
  relax : ∀ k : ℕ, 4 ≤ k → ((k : ℝ) - 1 / d) * (d / a) ≤ ((k : ℝ) - hst) * U
  big : 12 / 67 * U < prefixMass Ω d / a

variable {Ω : Q → Set ℝ} {a d : ℝ} {σ ν μ : Q} {U : ℝ}

/-- `2T/V - (1-2/V)/24` is below the prefix-rank bound at any smaller time `x` -/
theorem rank_real {x V T R : ℝ} (hx : 0 < x) (hxV : x ≤ V) (hV : 2 ≤ V) (hT : 0 ≤ T)
    (h : 2 * T / x - max 0 (1 - 2 / x) / 24 ≤ R) : 2 / V * T - (1 - 2 / V) / 24 ≤ R := by
  refine le_trans ?_ h
  have hV0 : 0 < V := by linarith
  have h1 : T / V ≤ T / x := div_le_div_of_nonneg_left hT hx hxV
  have e1 : 2 / V * T = 2 * (T / V) := by ring
  have e2 : 2 * T / x = 2 * (T / x) := by ring
  rw [e1, e2]
  have h2 : max 0 (1 - 2 / x) ≤ 1 - 2 / V := by
    apply max_le
    · rw [sub_nonneg, div_le_one hV0]; exact hV
    · have : 2 / V ≤ 2 / x := div_le_div_of_nonneg_left (by norm_num) hx hxV
      linarith
  linarith

namespace TH
variable (T : TH Ω a d σ ν μ U)
include T

theorem hd : 0 < d := by have := T.ha; have := T.had; linarith
theorem hu2 : 2 < d / a := by rw [lt_div_iff₀ T.ha]; exact T.had
theorem floor_lt : d / a < ⌊U⌋₊ + 1 := T.hU.trans_lt (Nat.lt_floor_add_one U)
theorem floor_le : (⌊U⌋₊ : ℝ) ≤ U := Nat.floor_le (by have := T.hu2; have := T.hU; linarith)

theorem idx_le {j : ℕ} (hj : j < ⌊U⌋₊) : (j : ℝ) ≤ U :=
  le_trans (by exact_mod_cast hj.le) T.floor_le

theorem times {W : List ℕ} (hW : ∀ j ∈ W, j < ⌊U⌋₊)
    (hl : W.length ≤ 3 ∨ ((W.length : ℝ) - hst) * U - 1 ≤ ((W.sum : ℕ) : ℝ)) :
    (W.map (tm a (d / a))).sum ≤ 1 + a :=
  legal_times T.ha T.hd T.hd3 T.hU T.relax (fun j hj => T.idx_le (hW j hj)) hl

/-- the support facts of any `H ∋ σ`, `ν ∉ H` -/
theorem rank_facts {H : AddSubgroup Q} (hσH : σ ∈ H) (hνH : ν ∉ H) {j : ℕ} (hj : j < ⌊U⌋₊) {V : ℝ}
    (hV : 2 ≤ V) (hjV : d / a - j ≤ V) :
    2 / V * ∑ i ∈ Ico j ⌊U⌋₊, wq Ω a (a * (d / a - i)) - (1 - 2 / V) / 24 ≤
      ((cls Ω (tm a (d / a) j) H).card : ℝ) / H.index := by
  have ha := T.ha
  rw [tail_sum T.adm ha T.least T.floor_lt hj.le]
  have hR : (0 : ℝ) ≤ ((cls Ω (tm a (d / a) j) H).card : ℝ) / H.index := by positivity
  rcases le_or_gt (d / a - j) 0 with h | h
  · have e : tm a (d / a) j = 0 := by unfold tm; rw [max_eq_left h, mul_zero]
    have e0 : prefixMass Ω (tm a (d / a) j) = 0 := by
      rw [e]; exact (field_zero T.adm ha T.least ha.le).2
    rw [e0, zero_div, mul_zero]
    have : 2 / V ≤ 1 := by rw [div_le_one (by linarith)]; exact hV
    linarith
  · have e : tm a (d / a) j = a * (d / a - j) := by unfold tm; rw [max_eq_right h.le]
    have hv : 0 < tm a (d / a) j := by rw [e]; positivity
    have hvd := tm_le ha T.hd.le j
    have hp := prefix_rank_F T.adm ha T.hσ T.least hv hvd (by linarith [T.hd3]) hσH hνH 24 (by norm_num) T.hmin
    refine rank_real h hjV hV (div_nonneg (F_nonneg _) ha.le) ?_
    have e1 : 2 * (prefixMass Ω (tm a (d / a) j) / a) / (d / a - j) =
        2 * prefixMass Ω (tm a (d / a) j) / tm a (d / a) j := by
      generalize prefixMass Ω (tm a (d / a) j) = F
      rw [e]; generalize d / a - (j : ℝ) = x at h
      field_simp
    have e2 : 2 / (d / a - j) = 2 * a / tm a (d / a) j := by
      rw [e]; generalize d / a - (j : ℝ) = x at h
      field_simp
    rw [e1, e2]
    exact_mod_cast hp

/-- the strict bound `r_0 > L` -/
theorem rank_zero {H : AddSubgroup Q} (hσH : σ ∈ H) (hνH : ν ∉ H) {V : ℝ} (hV : U ≤ V) :
    24 / 67 - (1 - 2 / V) / 24 < ((cls Ω (tm a (d / a) 0) H).card : ℝ) / H.index := by
  have hu := T.hu2
  have hUu := T.hU
  have hU0 : 0 < U := by linarith
  have h0 : 0 < ⌊U⌋₊ := Nat.floor_pos.2 (by linarith)
  have h := T.rank_facts hσH hνH h0 (V := U) (by linarith) (by simpa using hUu)
  rw [tail_sum T.adm T.ha T.least T.floor_lt (Nat.zero_le _)] at h
  have e : tm a (d / a) 0 = d := by
    have := T.ha
    unfold tm; rw [Nat.cast_zero, sub_zero, max_eq_right (by linarith)]; field_simp
  rw [e] at h ⊢
  refine lt_of_lt_of_le ?_ h
  have h1 := mul_lt_mul_of_pos_left T.big (show 0 < 2 / U by positivity)
  have e1 : 2 / U * (12 / 67 * U) = 24 / 67 := by field_simp; norm_num
  rw [e1] at h1
  have h2 : 2 / V ≤ 2 / U := div_le_div_of_nonneg_left (by norm_num) hU0 hV
  linarith

/-- a quotient whose supports satisfy the sumset bound has index `≥ 24`, not prime, `∤ 420` -/
theorem index_facts {H : AddSubgroup Q} (hσH : σ ∈ H) (hνH : ν ∉ H) {W : List ℕ} (h9 : W.length ≤ 9)
    (hs : (W.map fun j => (cls Ω (tm a (d / a) j) H).card).sum + 2 ≤ H.index + W.length)
    (hw : 1 < (W.map fun j => wq Ω a (tm a (d / a) j)).sum) :
    24 ≤ H.index ∧ ¬ H.index.Prime ∧ ¬ H.index ∣ 420 := by
  have hA := T.hX.idx H hσH hνH
  have h7 := allowed_ge7 hA
  have hmain : ¬ ∀ y, ¬ HalfFull Ω a d H y := by
    intro hnh
    have key : ∀ V : List ℕ, (V.map fun j => wq Ω a (tm a (d / a) j)).sum ≤
        (((V.map fun j => (cls Ω (tm a (d / a) j) H).card).sum : ℕ) : ℝ) / (2 * H.index) := by
      intro V
      induction V with
      | nil => simp
      | cons j V ih =>
        have := wq_le_cls_half0 T.adm T.ha H (tm_nonneg T.ha j) (tm_le T.ha T.hd.le j) hnh
        rw [List.map_cons, List.sum_cons, List.map_cons, List.sum_cons, Nat.cast_add, add_div]
        exact add_le_add this ih
    have h1 := hw.trans_le (key W)
    have hI : (0 : ℝ) < H.index := index_pos H
    rw [lt_div_iff₀ (by positivity), one_mul] at h1
    have : 2 * H.index < (W.map fun j => (cls Ω (tm a (d / a) j) H).card).sum := by exact_mod_cast h1
    omega
  refine ⟨?_, ?_, ?_⟩
  · by_contra h; exact hmain (T.hmin H hσH hνH (by omega))
  · intro h
    refine hmain (T.hX.half H hσH hνH (Or.inr ?_))
    simp only [isPrimeI, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
    exact ⟨h.two_le, (Nat.prime_def_minFac.1 h).2⟩
  · intro h
    simp only [allowedI, Bool.and_eq_true, Bool.or_eq_true, bne_iff_ne, ne_eq] at hA
    rcases hA.1.2 with h' | h'
    · exact absurd h' (by decide)
    · exact h' (Nat.mod_eq_zero_of_dvd h)

/-- the sumset bound with the half-word reflection -/
theorem word_quot {W : List ℕ} (h4 : 4 ≤ W.length)
    (hsum : (W.map (tm a (d / a))).sum ≤ 1 + a)
    (hw : 1 < (W.map fun j => wq Ω a (tm a (d / a) j)).sum) :
    ∃ H : AddSubgroup Q, σ ∈ H ∧ ν ∉ H ∧ (W.map fun j => (cls Ω (tm a (d / a) j) H).card).sum + 2 +
      (if evenWord W then Nat.gcd H.index 2 else 0) ≤ H.index + W.length := by
  by_cases hev : evenWord W = true
  · obtain ⟨L, hL⟩ := evenWord_half hev
    have e1 := (hL.map (tm a (d / a))).sum_eq
    have e2 := (hL.map fun j => wq Ω a (tm a (d / a) j)).sum_eq
    rw [List.map_append, List.sum_append] at e1 e2
    obtain ⟨H, h1, h2, h3⟩ := window_even' T.adm T.ha T.hσ T.hμ (L.map (tm a (d / a)))
      (fun t ht => by
        obtain ⟨j, -, rfl⟩ := List.mem_map.1 ht
        exact tm_nonneg T.ha j)
      (by linarith) (by rw [List.map_map]; simp only [Function.comp_def]; linarith)
    refine ⟨H, h1, h2, ?_⟩
    have e3 := (hL.map fun j => (cls Ω (tm a (d / a) j) H).card).sum_eq
    have e4 := hL.length_eq
    rw [List.map_append, List.sum_append] at e3
    rw [List.length_append] at e4
    rw [List.map_map, List.length_map] at h3
    simp only [Function.comp_def] at h3
    rw [if_pos hev, e3, e4]
    have hg : Nat.gcd H.index 2 = if 2 ∣ H.index then 2 else 1 := by
      split_ifs with h
      · exact Nat.gcd_eq_right h
      · exact (Nat.coprime_two_right.2 (Nat.not_even_iff_odd.1 fun h' => h h'.two_dvd))
    rw [hg]; omega
  · obtain ⟨H, h1, h2, h3⟩ := window_list T.adm T.ha T.hσ (W.map (tm a (d / a)))
      (fun t ht => by
        obtain ⟨j, -, rfl⟩ := List.mem_map.1 ht
        exact tm_nonneg T.ha j) hsum (by rw [List.map_map]; exact hw)
    refine ⟨H, h1, h2, ?_⟩
    rw [List.map_map, List.length_map] at h3
    rw [if_neg hev]
    exact h3

/-- **the word dichotomy** -/
theorem word {W : List ℕ} (hW : ∀ j ∈ W, j < ⌊U⌋₊) (h4 : 4 ≤ W.length) (h9 : W.length ≤ 9)
    (hl : ((W.length : ℝ) - hst) * U - 1 ≤ ((W.sum : ℕ) : ℝ)) :
    (W.map fun j : ℕ => wq Ω a (a * (d / a - j))).sum ≤ 1 ∨
      ∃ m r, QD ⌊U⌋₊ (U - ⌊U⌋₊) (fun j => wq Ω a (a * (d / a - j))) W m r := by
  have ew : (fun j : ℕ => wq Ω a (a * (d / a - j))) = fun j => wq Ω a (tm a (d / a) j) :=
    funext fun j => (wq_tm T.adm T.ha T.least (d / a) j).1
  rcases le_or_gt ((W.map fun j : ℕ => wq Ω a (a * (d / a - j))).sum) 1 with h | h
  · exact Or.inl h
  right
  rw [ew] at h
  obtain ⟨H, hσH, hνH, hs⟩ := T.word_quot h4 (T.times hW (Or.inr hl)) h
  obtain ⟨i1, i2, i3⟩ := T.index_facts hσH hνH h9 (by omega) h
  have hUu := T.hU
  refine ⟨H.index, fun j => (cls Ω (tm a (d / a) j) H).card, i1, i2, i3, hs, ?_, ?_, ?_, ?_, ?_⟩
  · exact fun j _ => one_le_cls T.adm H (tm_nonneg T.ha j)
  · intro j _
    rw [congrFun ew j]
    exact wq_le_cls T.adm T.ha H _
  · intro j hj V hV hjV
    exact T.rank_facts hσH hνH hj hV (by linarith)
  · intro j hj
    rw [congrFun ew j]
    refine (wq_le_rank_time T.adm T.ha T.least H _).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    have hjR : (j : ℝ) + 1 = ⌊U⌋₊ := by exact_mod_cast hj
    have hfl := T.floor_le
    have e : tm a (d / a) j / a = max 0 (d / a - j) := by unfold tm; have := T.ha; field_simp
    rw [e]
    refine max_le (by linarith) ?_
    rw [sub_le_iff_le_add]
    exact max_le (by linarith) (by linarith)
  · intro V hV
    exact T.rank_zero hσH hνH (by linarith)

end TH
end Shortcut.W8T.Model

#print axioms Shortcut.W8T.Model.TH.word

#print axioms Shortcut.W8T.Model.TH.rank_zero
