module
public import Shortcut.W8LOW.Low.Fields
public import Shortcut.W8LOW.P8.Sys

@[expose] public section


/-! # W8LOW: the support fields of prop:cj-unirec at model level (`rank_le`, `rank_P0`)

With `R(x,y) = P8.rankR M x y` (the checker's support lower bound, in clock units `x = v/a`, `y ≤ F(v)/a`):
* `rank_bound`: `R(v/a, y) ≤ r_J(v)/[G:J]` for every `J ∋ σ`, `ν ∉ J` (prefix rank + classarea (i));
* `rank_le`: `R ≤ 1`;
* `rank_P0`: a window above `P_j^0` forces `R ≤ P_j` (contrapositive form of (F3b)). -/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

open MeasureTheory Set
open scoped Pointwise Classical

namespace Shortcut.W8LOW.Low

open Erdos361.Final Erdos361.W0Contract Shortcut.W8LOW.P8

variable {Q : Type*} [Fintype Q] [AddCommGroup Q] {Ω : Q → Set ℝ} {a : ℝ} {σ ν : Q}
variable {M L h' : ℕ} {C : Coef}

/-- `F(v) ≤ (v-a)^+ · r_J(v)/I` -/
theorem F_le_rank (hleast : ∀ g x, x ∈ Ω g → 0 < x → a ≤ x) (hΩ : TargetAdmissible Ω ν) (J : AddSubgroup Q)
    (v : ℝ) : (J.index : ℝ) * prefixMass Ω v ≤ (cls Ω v J).card * max 0 (v - a) := by
  rw [← sum_sc_eq J v, ← actSet_eq_cls hΩ]
  exact score_le_rank (fun y _ => classarea_i_a hleast J y v)

/-- **the support lower bound** -/
theorem rank_bound (hΩ : TargetAdmissible Ω ν) (ha : 0 < a) (hσ : a ∈ Ω σ)
    (hleast : ∀ g x, x ∈ Ω g → 0 < x → a ≤ x) {d : ℝ} (hd3 : 3 * d ≤ 1 + 2 * a) (hM : 1 ≤ M)
    (hmin : ∀ K : AddSubgroup Q, σ ∈ K → ν ∉ K → K.index < M → ∀ k : Q ⧸ K, ¬ HalfFull Ω a d K k)
    {J : AddSubgroup Q} (hσJ : σ ∈ J) (hνJ : ν ∉ J) {v : ℝ} (hv : 0 < v) (hvd : v ≤ d) {y : ℝ}
    (hy : y ≤ prefixMass Ω v / a) :
    rankR M (v / a) y ≤ (cls Ω v J).card / (J.index : ℝ) := by
  have hI : (0 : ℝ) < J.index := index_pos J
  have hR0 : (0 : ℝ) ≤ (cls Ω v J).card / (J.index : ℝ) := by positivity
  have hya : y * a ≤ prefixMass Ω v := by rwa [le_div_iff₀ ha] at hy
  have hFr := F_le_rank hleast hΩ J v
  unfold rankR
  split_ifs with hx hy0 hx2
  · exact hR0
  · exfalso
    have hva : v ≤ a := by rwa [div_le_one ha] at hx
    rw [max_eq_left (by linarith)] at hFr
    have : prefixMass Ω v ≤ 0 := by nlinarith
    push Not at hy0
    nlinarith
  · push Not at hx
    have hva : a < v := by rwa [one_lt_div ha] at hx
    refine max_le hR0 (max_le ?_ ?_)
    · have hpr := prefix_rank_F hΩ ha hσ hleast hv hvd (by linarith) hσJ hνJ M hM hmin
      have e1 : 2 * y / (v / a) = 2 * (y * a) / v := by field_simp
      have e2 : 2 / (v / a) = 2 * a / v := by field_simp
      rw [e1, e2]
      have : 2 * (y * a) / v ≤ 2 * prefixMass Ω v / v := by gcongr
      linarith
    · have hva' : 0 < v - a := by linarith
      have e : y / (v / a - 1) = y * a / (v - a) := by field_simp
      rw [e, div_le_div_iff₀ hva' hI]
      rw [max_eq_right hva'.le] at hFr
      nlinarith
  · push Not at hx
    have hva : a < v := by rwa [one_lt_div ha] at hx
    refine max_le hR0 (max_le ?_ hR0)
    · have hpr := prefix_rank_F hΩ ha hσ hleast hv hvd (by linarith) hσJ hνJ M hM hmin
      have e1 : 2 * y / (v / a) = 2 * (y * a) / v := by field_simp
      have e2 : 2 / (v / a) = 2 * a / v := by field_simp
      rw [e1, e2]
      have : 2 * (y * a) / v ≤ 2 * prefixMass Ω v / v := by gcongr
      linarith

/-- `rank_bound` including `v = 0` -/
theorem rank_bound0 (hΩ : TargetAdmissible Ω ν) (ha : 0 < a) (hσ : a ∈ Ω σ)
    (hleast : ∀ g x, x ∈ Ω g → 0 < x → a ≤ x) {d : ℝ} (hd3 : 3 * d ≤ 1 + 2 * a) (hM : 1 ≤ M)
    (hmin : ∀ K : AddSubgroup Q, σ ∈ K → ν ∉ K → K.index < M → ∀ k : Q ⧸ K, ¬ HalfFull Ω a d K k)
    {J : AddSubgroup Q} (hσJ : σ ∈ J) (hνJ : ν ∉ J) {v : ℝ} (hv : 0 ≤ v) (hvd : v ≤ d) {y : ℝ}
    (hy : y ≤ prefixMass Ω v / a) :
    rankR M (v / a) y ≤ (cls Ω v J).card / (J.index : ℝ) := by
  rcases hv.lt_or_eq with hv | rfl
  · exact rank_bound hΩ ha hσ hleast hd3 hM hmin hσJ hνJ hv hvd hy
  have hI : (0 : ℝ) < J.index := index_pos J
  have h1 := F_le_rank hleast hΩ J 0
  rw [max_eq_left (by linarith), mul_zero] at h1
  have hF : prefixMass Ω 0 ≤ 0 := by nlinarith
  have hy0 : y ≤ 0 := hy.trans (div_nonpos_of_nonpos_of_nonneg hF ha.le)
  unfold rankR
  rw [zero_div, if_pos zero_le_one, if_pos hy0]
  positivity

theorem cls_card_le_index (H : AddSubgroup Q) (t : ℝ) : ((cls Ω t H).card : ℝ) ≤ H.index := by
  have : (cls Ω t H).card ≤ Fintype.card (Q ⧸ H) := Finset.card_le_univ _
  rw [← Nat.card_eq_fintype_card, ← AddSubgroup.index_eq_card] at this
  exact_mod_cast this

/-- **(F3a)** supports are at most one -/
theorem rank_le (hΩ : TargetAdmissible Ω ν) (ha : 0 < a) (hσ : a ∈ Ω σ)
    (hleast : ∀ g x, x ∈ Ω g → 0 < x → a ≤ x) {d : ℝ} (hd3 : 3 * d ≤ 1 + 2 * a) (hM : 1 ≤ M)
    (hmin : ∀ K : AddSubgroup Q, σ ∈ K → ν ∉ K → K.index < M → ∀ k : Q ⧸ K, ¬ HalfFull Ω a d K k)
    {J : AddSubgroup Q} (hσJ : σ ∈ J) (hνJ : ν ∉ J) {v : ℝ} (hv : 0 < v) (hvd : v ≤ d) {y : ℝ}
    (hy : y ≤ prefixMass Ω v / a) : rankR M (v / a) y ≤ 1 := by
  refine (rank_bound hΩ ha hσ hleast hd3 hM hmin hσJ hνJ hv hvd hy).trans ?_
  rw [div_le_one (index_pos J)]
  exact cls_card_le_index J v

/-- `f_k(I)/2 ≤ max(1/k, 1/(2I))` -/
theorem fk_half_le {I k : ℕ} (hI : 2 ≤ I) (hk : 1 ≤ k) :
    fk I k / 2 ≤ max (1 / (k : ℚ)) (1 / (2 * I)) := by
  have hIpos : (0 : ℚ) < I := by exact_mod_cast (show 0 < I by omega)
  have hkpos : (0 : ℚ) < k := by exact_mod_cast (show 0 < k by omega)
  by_cases hc : k ≤ I + 2
  · refine le_trans ?_ (le_max_left _ _)
    have h1 := fk_le_tail (i := I) (k := k) hI hk
    have hcast : ((I + k - 2 : ℕ) : ℚ) = (I : ℚ) + k - 2 := by
      rw [Nat.cast_sub (by omega)]; push_cast; ring
    rw [hcast, Nat.cast_mul] at h1
    have hcR : (k : ℚ) ≤ I + 2 := by exact_mod_cast hc
    rw [div_le_div_iff₀ (by norm_num) hkpos]
    have : fk I k * (I * k) ≤ I + k - 2 := by rwa [le_div_iff₀ (by positivity)] at h1
    nlinarith
  · refine le_trans (le_of_eq ?_) (le_max_right _ _)
    unfold fk
    have : (I - 2 - (if evenB I && evenB k then 2 else 0)) / k = 0 := by
      apply Nat.div_eq_of_lt; omega
    rw [this]
    push_cast
    field_simp

/-- **(F3b)** a window above `P_j^0` forces the support down to `P_j` -/
theorem rank_P0 (hΩ : TargetAdmissible Ω ν) (ha : 0 < a) (hσ : a ∈ Ω σ) {μ : Q} (hμ : ν = μ + μ)
    (hleast : ∀ g x, x ∈ Ω g → 0 < x → a ≤ x) {d : ℝ} (hd3 : 3 * d ≤ 1 + 2 * a) (hM : 1 ≤ M)
    (hC : mkCoef M L h' = some C) (hX : IdxHyp Ω a d σ ν M L h') {j : ℕ} (hj3 : 3 ≤ j) (hj60 : j ≤ 60)
    {s : ℝ} (hs : 0 < s) (hsd : s ≤ d) (hjs : j * s ≤ 1 + a) {y : ℝ} (hy : y ≤ prefixMass Ω s / a)
    (hlt : (C.p j : ℝ) < rankR M (s / a) y) : wq Ω a s ≤ (C.f j : ℝ) := by
  obtain ⟨hpj, -, hfj, hfI, hall⟩ := (mkCoef_sound hC).1 j hj3 hj60
  by_contra hw
  push Not at hw
  have hw' : 1 / (j : ℝ) < wq Ω a s := by
    refine lt_of_le_of_lt ?_ hw
    have := (Rat.cast_le (K := ℝ)).2 hfj; push_cast at this; exact this
  obtain ⟨H, hσH, hνH, hwr, hr⟩ := window_Pj hΩ ha hσ hμ (by omega : 1 ≤ j) hs.le hjs hw'
  set I := H.index
  have hA := hX.idx H hσH hνH
  have hI7 := allowed_ge7 hA
  have hwv := w_le_wval hΩ ha hX hσH hνH (by omega) hs hsd hr
  have hmin : ∀ K : AddSubgroup Q, σ ∈ K → ν ∉ K → K.index < M → ∀ k : Q ⧸ K, ¬ HalfFull Ω a d K k :=
    fun K h1 h2 h3 => hX.half K h1 h2 (Or.inl h3)
  have hrank := rank_bound hΩ ha hσ hleast hd3 hM hmin hσH hνH hs hsd hy
  have hf : (((cls Ω s H).card : ℚ) / I) ≤ fk I j := r_le_fk (by omega) (by omega) hr
  have hfR : ((cls Ω s H).card : ℝ) / I ≤ (fk I j : ℝ) := by
    have := (Rat.cast_le (K := ℝ)).2 hf; push_cast at this; exact this
  by_cases hex : exception M I = true
  · have := (hall I hA).2.2 hex
    have : (wval M I (fk I j) : ℝ) ≤ (C.f j : ℝ) := by exact_mod_cast this
    linarith
  by_cases hw0 : M ≤ I ∧ (!isPrimeI I) = true
  · -- `ψ_I(z) = z`: the support is at most `f_j(I) ≤ P_j`
    have hwf : wval M I (fk I j) = fk I j := by unfold wval; rw [if_neg hex, if_pos hw0]
    have hPj := (hall I hA).1
    rw [hwf] at hPj
    have : (fk I j : ℝ) ≤ (C.p j : ℝ) := by exact_mod_cast hPj
    linarith
  · -- halved window: `f_j(I)/2 ≤ max(1/j, 1/(2I)) ≤ P_j^0`
    have hwf : wval M I (fk I j) = fk I j / 2 := by unfold wval; rw [if_neg hex, if_neg hw0]
    have h1 := fk_half_le (I := I) (k := j) (by omega) (by omega)
    have hIstar : max (if L == 7 then 7 else 8) (h' + 2) ≤ I := by
      simp only [allowedI, Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne, ne_eq, Bool.or_eq_true,
        beq_iff_eq] at hA
      by_cases hL : L = 7
      · simp [hL]; omega
      · have hLb : (L == 7) = false := by simpa using hL
        rw [hLb]
        simp only [Bool.false_eq_true, if_false]
        have : I ≠ 7 := by
          intro h7
          have h7' : H.index = 7 := h7
          rw [h7'] at hA
          have := hA.1.2
          simp at this
          exact hL this
        omega
    have h2 : (1 / (2 * I) : ℚ) ≤ 1 / (2 * (max (if L == 7 then 7 else 8) (h' + 2) : ℕ) : ℚ) := by
      apply one_div_le_one_div_of_le (by positivity)
      have : ((max (if L == 7 then 7 else 8) (h' + 2) : ℕ) : ℚ) ≤ I := by exact_mod_cast hIstar
      linarith
    have h3 : fk I j / 2 ≤ C.f j := h1.trans (max_le hfj (h2.trans hfI))
    rw [hwf] at hwv
    have : ((fk I j / 2 : ℚ) : ℝ) ≤ (C.f j : ℝ) := by exact_mod_cast h3
    push_cast at this hwv
    linarith

/-- **(F3c')** if the support-weighted sum exceeds `C_{m,n}`, the window-weighted sum is at most one -/
theorem field_pair1 (hΩ : TargetAdmissible Ω ν) (ha : 0 < a) (hσ : a ∈ Ω σ) {μ : Q} (hμ : ν = μ + μ)
    (hleast : ∀ g x, x ∈ Ω g → 0 < x → a ≤ x) {d : ℝ} (hd3 : 3 * d ≤ 1 + 2 * a) (hM : 1 ≤ M)
    (hC : mkCoef M L h' = some C) (hX : IdxHyp Ω a d σ ν M L h') {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    (hk : m + n ≤ 8 ∨ (m = n ∧ (m = 5 ∨ m = 6) ∧ 7 < L))
    {t s : ℝ} (ht : 0 ≤ t) (htd : t ≤ d) (hs : 0 ≤ s) (hsd : s ≤ d) (hkt : m * t + n * s ≤ 1 + a)
    {y1 y2 : ℝ} (hy1 : y1 ≤ prefixMass Ω t / a) (hy2 : y2 ≤ prefixMass Ω s / a)
    (hlt : (C.bnd M L m n : ℝ) < m * rankR M (t / a) y1 + n * rankR M (s / a) y2) :
    m * wq Ω a t + n * wq Ω a s ≤ 1 := by
  by_contra hw
  push Not at hw
  obtain ⟨H, hσH, hνH, h1, -⟩ := pair_core hΩ ha hσ hμ hC hX hm hn hk ht htd hs hsd hkt hw
  have hmin : ∀ K : AddSubgroup Q, σ ∈ K → ν ∉ K → K.index < M → ∀ k : Q ⧸ K, ¬ HalfFull Ω a d K k :=
    fun K h1 h2 h3 => hX.half K h1 h2 (Or.inl h3)
  have r1 := rank_bound0 hΩ ha hσ hleast hd3 hM hmin hσH hνH ht htd hy1
  have r2 := rank_bound0 hΩ ha hσ hleast hd3 hM hmin hσH hνH hs hsd hy2
  have hmR : (0 : ℝ) ≤ m := Nat.cast_nonneg _
  have hnR : (0 : ℝ) ≤ n := Nat.cast_nonneg _
  have : m * rankR M (t / a) y1 + n * rankR M (s / a) y2 ≤
      ((m : ℝ) * (cls Ω t H).card + n * (cls Ω s H).card) / H.index := by
    have e : ((m : ℝ) * (cls Ω t H).card + n * (cls Ω s H).card) / H.index =
        m * ((cls Ω t H).card / (H.index : ℝ)) + n * ((cls Ω s H).card / (H.index : ℝ)) := by
      have := index_pos H; field_simp
    rw [e]
    exact add_le_add (mul_le_mul_of_nonneg_left r1 hmR) (mul_le_mul_of_nonneg_left r2 hnR)
  linarith

end Shortcut.W8LOW.Low

#print axioms Shortcut.W8LOW.Low.rank_bound
#print axioms Shortcut.W8LOW.Low.rank_bound0
#print axioms Shortcut.W8LOW.Low.rank_le
#print axioms Shortcut.W8LOW.Low.rank_P0
#print axioms Shortcut.W8LOW.Low.field_pair1
