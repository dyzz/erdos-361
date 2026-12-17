module
public import Shortcut.W8LOW.Low.Bridge
public import Shortcut.W8LOW.P8.CoefSound

@[expose] public section


/-! # W8LOW: the window fields of prop:cj-unirec at model level (`capP`, `pairC`)

For a target-admissible `Ω` on a finite Abelian `Q` with clock `0 < a ∈ Ω_σ`, `ν = 2μ`, and a p8final coefficient
table `C = mkCoef M L h'`, under the index hypotheses of the paper:
* `hidx`: every `H ∋ σ` with `ν ∉ H` has an allowed index (`allowedI`; lem:cj-d23-indices + factor rule);
* `hhalf`: such `H` with prime index or index `< Q_0 = M` has no half-full class (lem:cj-primeidx + minimality);
* `hexc`: for the exceptional indices (`M = 24`, `I ∈ {24,25,27}`) at most two classes are half-full;
we get, for `0 < t ≤ d`:
* `field_capP`: `k t ≤ 1 + a` (`2 ≤ k ≤ 60`) ⇒ `w(t) ≤ P_k`;
* `field_pairC`: `m t + n s ≤ 1 + a` ⇒ `m w(t) + n w(s) ≤ C_{m,t}` (for the pairs with `m+n ≤ I_min + 2`,
  in particular `m+n ≤ 8`).
These are the paper's (F1) window cap and (F3c) pair bound. -/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

open MeasureTheory Set
open scoped Pointwise Classical

namespace Shortcut.W8LOW.Low

open Erdos361.Final Shortcut.W8LOW.P8

variable {Q : Type*} [Fintype Q] [AddCommGroup Q] {Ω : Q → Set ℝ} {a : ℝ} {σ ν : Q}

/-- `w(t) ≤ (r + #half-full)/(2I)` for `0 < t ≤ d` -/
theorem wq_le_half_count (hΩ : TargetAdmissible Ω ν) (ha : 0 < a) (H : AddSubgroup Q) {t d : ℝ}
    (ht : 0 < t) (htd : t ≤ d) :
    wq Ω a t ≤ ((cls Ω t H).card + (Finset.univ.filter (HalfFull Ω a d H)).card) / (2 * H.index) := by
  have hI : (0 : ℝ) < H.index := index_pos H
  rw [wq_eq H, div_le_div_iff₀ ha (by positivity)]
  rw [← Finset.sum_subset (Finset.subset_univ (cls Ω t H)) (fun y _ hy => str_eq_zero_of_not_cls hΩ hy)]
  rw [Finset.sum_mul]
  have hbound : ∀ y, str Ω a H y t * (2 * H.index) ≤ a + (if HalfFull Ω a d H y then a else 0) := by
    intro y
    have h1 := str_le_index (Ω := Ω) H y t ha.le
    split_ifs with hy
    · nlinarith
    · unfold HalfFull at hy
      push Not at hy
      have := hy t ht htd
      rw [le_div_iff₀ (by positivity)] at this
      linarith
  calc ∑ y ∈ cls Ω t H, str Ω a H y t * (2 * H.index)
      ≤ ∑ y ∈ cls Ω t H, (a + (if HalfFull Ω a d H y then a else 0)) := Finset.sum_le_sum fun y _ => hbound y
    _ = (cls Ω t H).card * a + ((cls Ω t H).filter (HalfFull Ω a d H)).card * a := by
        rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, Finset.sum_ite, Finset.sum_const_zero,
          add_zero, Finset.sum_const, nsmul_eq_mul]
    _ ≤ (cls Ω t H).card * a + (Finset.univ.filter (HalfFull Ω a d H)).card * a := by
        have hsub : ((cls Ω t H).filter (HalfFull Ω a d H)).card ≤ (Finset.univ.filter (HalfFull Ω a d H)).card :=
          Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_univ _))
        have : (((cls Ω t H).filter (HalfFull Ω a d H)).card : ℝ) ≤ (Finset.univ.filter (HalfFull Ω a d H)).card := by
          exact_mod_cast hsub
        nlinarith
    _ = _ := by ring

theorem evenB_iff (n : ℕ) : evenB n = true ↔ 2 ∣ n := by
  simp [evenB, Nat.dvd_iff_mod_eq_zero]

/-- the cardinality bound gives `r/I ≤ f_k(I)` -/
theorem r_le_fk {r I k : ℕ} (hk : 1 ≤ k) (hI : 2 ≤ I)
    (h : k * r + 2 + (if 2 ∣ k ∧ 2 ∣ I then 2 else 0) ≤ I + k) : ((r : ℚ) / I) ≤ fk I k := by
  unfold fk
  have hIpos : (0 : ℚ) < I := by exact_mod_cast (show 0 < I by omega)
  rw [div_le_div_iff_of_pos_right hIpos]
  have hiff : (evenB I && evenB k) = true ↔ (2 ∣ k ∧ 2 ∣ I) := by
    rw [Bool.and_eq_true, evenB_iff, evenB_iff]; exact and_comm
  have he : (if evenB I && evenB k then 2 else 0) = (if 2 ∣ k ∧ 2 ∣ I then 2 else 0) := by
    by_cases hc : 2 ∣ k ∧ 2 ∣ I
    · rw [if_pos hc, if_pos (hiff.2 hc)]
    · rw [if_neg hc, if_neg (fun h => hc (hiff.1 h))]
  rw [he]
  have : r ≤ 1 + (I - 2 - (if 2 ∣ k ∧ 2 ∣ I then 2 else 0)) / k := by
    rcases Nat.eq_zero_or_pos r with hr | hr
    · rw [hr]; exact Nat.zero_le _
    · have : r - 1 ≤ (I - 2 - (if 2 ∣ k ∧ 2 ∣ I then 2 else 0)) / k := by
        rw [Nat.le_div_iff_mul_le (by omega)]
        have : (r - 1) * k = k * r - k := by rw [Nat.sub_one_mul, mul_comm]
        split_ifs at h ⊢ <;> omega
      omega
  exact_mod_cast this

variable {M L h' : ℕ} {C : Coef}

/-- index hypotheses of `prop:cj-unirec` -/
structure IdxHyp (Ω : Q → Set ℝ) (a d : ℝ) (σ ν : Q) (M L h' : ℕ) : Prop where
  idx : ∀ H : AddSubgroup Q, σ ∈ H → ν ∉ H → allowedI H.index L h' = true
  half : ∀ H : AddSubgroup Q, σ ∈ H → ν ∉ H → (H.index < M ∨ isPrimeI H.index = true) →
    ∀ y, ¬ HalfFull Ω a d H y
  exc : ∀ H : AddSubgroup Q, σ ∈ H → ν ∉ H → exception M H.index = true →
    (Finset.univ.filter (HalfFull Ω a d H)).card ≤ 2

theorem allowed_ge7 {I L h : ℕ} (h : allowedI I L h = true) : 7 ≤ I := by
  simp only [allowedI, Bool.and_eq_true, decide_eq_true_eq] at h; omega

/-- the window of one quotient is at most `wval` -/
theorem w_le_wval (hΩ : TargetAdmissible Ω ν) (ha : 0 < a) {d : ℝ} (hX : IdxHyp Ω a d σ ν M L h')
    {H : AddSubgroup Q} (hσH : σ ∈ H) (hνH : ν ∉ H) {k : ℕ} (hk : 1 ≤ k) {t : ℝ} (ht : 0 < t) (htd : t ≤ d)
    (hr : k * (cls Ω t H).card + 2 + (if 2 ∣ k ∧ 2 ∣ H.index then 2 else 0) ≤ H.index + k) :
    wq Ω a t ≤ (wval M H.index (fk H.index k) : ℝ) := by
  set I := H.index
  set r := (cls Ω t H).card
  have hI7 := allowed_ge7 (hX.idx H hσH hνH)
  have hIpos : (0 : ℝ) < I := by exact_mod_cast (show 0 < I by omega)
  have hf : ((r : ℚ) / I) ≤ fk I k := r_le_fk hk (by omega) hr
  have hfR : (r : ℝ) / I ≤ (fk I k : ℝ) := by
    have := (Rat.cast_le (K := ℝ)).2 hf
    push_cast at this
    exact this
  have hw1 := wq_le_cls hΩ ha H t
  unfold wval
  by_cases hex : exception M I = true
  · rw [if_pos hex]
    push_cast
    refine le_min (hw1.trans hfR) ?_
    have h2 := wq_le_half_count hΩ ha H ht htd
    have hc := hX.exc H hσH hνH hex
    have hcR : ((Finset.univ.filter (HalfFull Ω a d H)).card : ℝ) ≤ 2 := by exact_mod_cast hc
    calc wq Ω a t ≤ (r + 2) / (2 * I) := h2.trans (by gcongr)
      _ = ((r : ℝ) / I + 2 / I) / 2 := by field_simp
      _ ≤ _ := by gcongr
  · rw [if_neg hex]
    by_cases hw0 : M ≤ I ∧ (!isPrimeI I) = true
    · rw [if_pos hw0]; exact hw1.trans hfR
    · rw [if_neg hw0]
      have hnh : ∀ y, ¬ HalfFull Ω a d H y := hX.half H hσH hνH (by
        by_contra hc; push Not at hc
        apply hw0; refine ⟨hc.1, ?_⟩
        simpa using hc.2)
      have := wq_le_cls_half hΩ ha H ht htd hnh
      push_cast
      calc wq Ω a t ≤ r / (2 * I) := this
        _ = ((r : ℝ) / I) / 2 := by field_simp
        _ ≤ _ := by gcongr

/-- **(F1) window cap** `w(t) ≤ P_k` -/
theorem field_capP (hΩ : TargetAdmissible Ω ν) (ha : 0 < a) (hσ : a ∈ Ω σ) {μ : Q} (hμ : ν = μ + μ) {d : ℝ}
    (hC : mkCoef M L h' = some C) (hX : IdxHyp Ω a d σ ν M L h') {k : ℕ} (hk3 : 3 ≤ k) (hk60 : k ≤ 60)
    {t : ℝ} (ht : 0 < t) (htd : t ≤ d) (hkt : k * t ≤ 1 + a) : wq Ω a t ≤ (C.p k : ℝ) := by
  obtain ⟨hpk, -, -, -, hall⟩ := (mkCoef_sound hC).1 k hk3 hk60
  by_cases hw : wq Ω a t ≤ 1 / (k : ℝ)
  · refine hw.trans ?_
    have : ((1 / (k : ℚ) : ℚ) : ℝ) ≤ (C.p k : ℝ) := by exact_mod_cast hpk
    simpa using this
  push Not at hw
  obtain ⟨H, hσH, hνH, -, hr⟩ := window_Pj hΩ ha hσ hμ (by omega : 1 ≤ k) ht.le hkt hw
  have h1 := w_le_wval hΩ ha hX hσH hνH (by omega) ht htd hr
  have h2 := (hall H.index (hX.idx H hσH hνH)).1
  exact h1.trans (by exact_mod_cast h2)


theorem zval_le_crude {m n I : ℕ} (hI : 2 ≤ I) (hm : 1 ≤ m) :
    zval m n I ≤ ((m + n : ℕ) + (I : ℚ) - 2) / I := by
  unfold zval
  have hIpos : (0 : ℚ) < I := by exact_mod_cast (show 0 < I by omega)
  rw [div_le_div_iff_of_pos_right hIpos]
  set g := Nat.gcd m n
  have hnum : g * ((I - 2 - (if evenB I && evenB g then 2 else 0)) / g) ≤ I - 2 := by
    calc g * ((I - 2 - (if evenB I && evenB g then 2 else 0)) / g)
        ≤ I - 2 - (if evenB I && evenB g then 2 else 0) := by rw [mul_comm]; exact Nat.div_mul_le_self _ _
      _ ≤ I - 2 := Nat.sub_le _ _
  have : g * ((I - 2 - (if evenB I && evenB g then 2 else 0)) / g) + (m + n) ≤ (m + n) + (I - 2) := by omega
  have h' : (((m + n) + (I - 2) : ℕ) : ℚ) = ((m + n : ℕ) : ℚ) + I - 2 := by
    rw [Nat.cast_add, Nat.cast_sub hI]; push_cast; ring
  calc _ ≤ (((m + n) + (I - 2) : ℕ) : ℚ) := by exact_mod_cast this
    _ = _ := h'

/-- `Z_I ≤ 2` for the pairs used by the paper -/
theorem zval_le_two {m n I : ℕ} (hm : 1 ≤ m) (hI : 7 ≤ I)
    (hk : m + n ≤ 8 ∨ (m = n ∧ (m = 5 ∨ m = 6) ∧ 8 ≤ I)) : zval m n I ≤ 2 := by
  have hIpos : (0 : ℚ) < I := by exact_mod_cast (show 0 < I by omega)
  by_cases hc : m + n ≤ I + 2
  · refine (zval_le_crude (by omega) hm).trans ?_
    rw [div_le_iff₀ hIpos]
    have : ((m + n : ℕ) : ℚ) ≤ I + 2 := by exact_mod_cast hc
    linarith
  · rcases hk with hk | ⟨rfl, hm56, h8⟩
    · omega
    · rcases hm56 with rfl | rfl
      · omega
      · have : I = 8 ∨ I = 9 := by omega
        rcases this with rfl | rfl <;> norm_num [zval, evenB]

theorem bound_ge_one {M L m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) : (1 : ℚ) ≤ bound M L m n := by
  have hb := (foldl_dom
      (fun C i => if isPrimeI i || !allowedI i L 0 then C else
        if exception M i && (zval m n i + 2 * ((m + n : ℕ) : ℚ) / i) / 2 ≤ 1 then C else max C (zval m n i))
      (fun _ => False) (zval m n)
      (fun C i => by
        split_ifs
        · exact le_rfl
        · exact le_rfl
        · exact le_max_left _ _)
      (fun C i hP => hP.elim) (List.range' M (201 - M)) (1 + ((m + n - 2 : ℕ) : ℚ) / 201)).1
  have : bound M L m n = List.foldl (fun C i => if isPrimeI i || !allowedI i L 0 then C else
        if exception M i && (zval m n i + 2 * ((m + n : ℕ) : ℚ) / i) / 2 ≤ 1 then C else max C (zval m n i))
        (1 + ((m + n - 2 : ℕ) : ℚ) / 201) (List.range' M (201 - M)) := rfl
  rw [this]
  refine le_trans ?_ hb
  have : (0 : ℚ) ≤ ((m + n - 2 : ℕ) : ℚ) / 201 := by positivity
  linarith

theorem allowed_mono {I L h : ℕ} (hA : allowedI I L h = true) : allowedI I L 0 = true := by
  simp only [allowedI, Bool.and_eq_true, decide_eq_true_eq] at hA ⊢
  refine ⟨⟨⟨?_, hA.1.1.2⟩, hA.1.2⟩, hA.2⟩
  have := hA.1.1.1; omega

/-- `w(0) = 0` -/
theorem wq_zero (hΩ : TargetAdmissible Ω ν) : wq Ω a 0 = 0 := by
  unfold wq
  have h : ∀ g, volume (win Ω a 0 g) = 0 := fun g =>
    measure_mono_null (fun x hx => by
      have h1 := hΩ.nonnegative _ _ hx.1
      have h2 := hx.2.2
      show x ∈ ({0} : Set ℝ)
      rw [Set.mem_singleton_iff]; linarith) (measure_singleton 0)
  simp [h]

theorem wq_le_cls_half0 (hΩ : TargetAdmissible Ω ν) (ha : 0 < a) (H : AddSubgroup Q) {t d : ℝ}
    (ht : 0 ≤ t) (htd : t ≤ d) (hnh : ∀ y, ¬ HalfFull Ω a d H y) :
    wq Ω a t ≤ (cls Ω t H).card / (2 * H.index) := by
  rcases ht.lt_or_eq with ht | rfl
  · exact wq_le_cls_half hΩ ha H ht htd hnh
  · rw [wq_zero hΩ]; have := index_pos H; positivity

theorem wq_le_half_count0 (hΩ : TargetAdmissible Ω ν) (ha : 0 < a) (H : AddSubgroup Q) {t d : ℝ}
    (ht : 0 ≤ t) (htd : t ≤ d) :
    wq Ω a t ≤ ((cls Ω t H).card + (Finset.univ.filter (HalfFull Ω a d H)).card) / (2 * H.index) := by
  rcases ht.lt_or_eq with ht | rfl
  · exact wq_le_half_count hΩ ha H ht htd
  · rw [wq_zero hΩ]; have := index_pos H; positivity

/-- the quotient behind (F3c): a window sum `> 1` yields `H ∋ σ`, `ν ∉ H` with
`m w(t) + n w(s) ≤ (m r_H(t) + n r_H(s))/I ≤ C_{m,n}` -/
theorem pair_core (hΩ : TargetAdmissible Ω ν) (ha : 0 < a) (hσ : a ∈ Ω σ) {μ : Q} (hμ : ν = μ + μ) {d : ℝ}
    (hC : mkCoef M L h' = some C) (hX : IdxHyp Ω a d σ ν M L h') {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    (hk : m + n ≤ 8 ∨ (m = n ∧ (m = 5 ∨ m = 6) ∧ 7 < L))
    {t s : ℝ} (ht : 0 ≤ t) (htd : t ≤ d) (hs : 0 ≤ s) (hsd : s ≤ d) (hkt : m * t + n * s ≤ 1 + a)
    (hw : 1 < m * wq Ω a t + n * wq Ω a s) :
    ∃ H : AddSubgroup Q, σ ∈ H ∧ ν ∉ H ∧
      ((m : ℝ) * (cls Ω t H).card + n * (cls Ω s H).card) / H.index ≤ (C.bnd M L m n : ℝ) ∧
      m * wq Ω a t + n * wq Ω a s ≤ ((m : ℝ) * (cls Ω t H).card + n * (cls Ω s H).card) / H.index := by
  have hbnd : C.bnd M L m n = bound M L m n := by
    have := (mkCoef_sound hC).2
    unfold mkCoef at hC
    cases hcs : (List.range' 2 59).mapM (coefK M L h') with
    | none => simp [hcs] at hC
    | some cs =>
      simp only [hcs, Option.some.injEq] at hC
      subst hC
      exact bnd_eq _ rfl m n
  rw [hbnd]
  obtain ⟨H, hσH, hνH, hr⟩ := window_pair_Z hΩ ha hσ hμ hm hn ht hs hkt hw
  set I := H.index
  have hA := hX.idx H hσH hνH
  have hI7 := allowed_ge7 hA
  have hIpos : (0 : ℝ) < I := by exact_mod_cast (show 0 < I by omega)
  set r1 := (cls Ω t H).card
  set r2 := (cls Ω s H).card
  -- `(m r₁ + n r₂)/I ≤ Z_I`
  have hZ : ((m : ℝ) * r1 + n * r2) / I ≤ (zval m n I : ℝ) := by
    have hq : (((m * r1 + n * r2 : ℕ) : ℚ)) ≤
        ((Nat.gcd m n * ((I - 2 - (if evenB I && evenB (Nat.gcd m n) then 2 else 0)) / Nat.gcd m n)
          + (m + n) : ℕ) : ℚ) := by
      have hiff : (evenB I && evenB (Nat.gcd m n)) = true ↔ (2 ∣ Nat.gcd m n ∧ 2 ∣ I) := by
        rw [Bool.and_eq_true, evenB_iff, evenB_iff]; exact and_comm
      have he : (if evenB I && evenB (Nat.gcd m n) then 2 else 0) =
          (if 2 ∣ Nat.gcd m n ∧ 2 ∣ I then 2 else 0) := by
        by_cases hc : 2 ∣ Nat.gcd m n ∧ 2 ∣ I
        · rw [if_pos hc, if_pos (hiff.2 hc)]
        · rw [if_neg hc, if_neg (fun h => hc (hiff.1 h))]
      rw [he]
      exact_mod_cast (by omega : m * r1 + n * r2 ≤
        Nat.gcd m n * ((I - 2 - (if 2 ∣ Nat.gcd m n ∧ 2 ∣ I then 2 else 0)) / Nat.gcd m n) + (m + n))
    have hq' := (Rat.cast_le (K := ℝ)).2 (div_le_div_of_nonneg_right hq (by positivity : (0 : ℚ) ≤ I))
    unfold zval
    push_cast at hq' ⊢
    exact hq'
  have hw1 := wq_le_cls hΩ ha H t
  have hw2 := wq_le_cls hΩ ha H s
  have hz2 : zval m n I ≤ 2 := zval_le_two hm hI7 (by
    rcases hk with hk | ⟨h1, h2, h3⟩
    · exact Or.inl hk
    · refine Or.inr ⟨h1, h2, ?_⟩
      by_contra h7
      have hI7' : H.index = 7 := by omega
      rw [hI7'] at hA
      have hL7 : L = 7 := by
        by_contra hL
        have : (L == 7) = false := by simpa using hL
        simp [allowedI, this] at hA
      omega)
  have hz2R : (zval m n I : ℝ) ≤ 2 := by exact_mod_cast hz2
  have hmR : (0 : ℝ) ≤ m := Nat.cast_nonneg _
  have hnR : (0 : ℝ) ≤ n := Nat.cast_nonneg _
  by_cases hsmall : I < M ∨ isPrimeI I = true
  · -- no half-full class: the window sum is at most `Z_I/2 ≤ 1`
    exfalso
    have hnh := hX.half H hσH hνH hsmall
    have a1 := wq_le_cls_half0 hΩ ha H ht htd hnh
    have a2 := wq_le_cls_half0 hΩ ha H hs hsd hnh
    have : m * wq Ω a t + n * wq Ω a s ≤ ((m : ℝ) * r1 + n * r2) / I / 2 := by
      have e : ((m : ℝ) * r1 + n * r2) / I / 2 = m * (r1 / (2 * I)) + n * (r2 / (2 * I)) := by
        field_simp
      rw [e]
      exact add_le_add (mul_le_mul_of_nonneg_left a1 hmR) (mul_le_mul_of_nonneg_left a2 hnR)
    linarith
  push Not at hsmall
  have hnp : isPrimeI I = false := by simpa using hsmall.2
  by_cases hex : exception M I = true ∧ (zval m n I + 2 * ((m + n : ℕ) : ℚ) / I) / 2 ≤ 1
  · -- at most two half-full classes
    exfalso
    have hc := hX.exc H hσH hνH hex.1
    have hcR : ((Finset.univ.filter (HalfFull Ω a d H)).card : ℝ) ≤ 2 := by exact_mod_cast hc
    have a1 := wq_le_half_count0 hΩ ha H ht htd
    have a2 := wq_le_half_count0 hΩ ha H hs hsd
    have b1 : wq Ω a t ≤ (r1 + 2) / (2 * I) := a1.trans (by gcongr)
    have b2 : wq Ω a s ≤ (r2 + 2) / (2 * I) := a2.trans (by gcongr)
    have hexR : ((zval m n I : ℝ) + 2 * ((m : ℝ) + n) / I) / 2 ≤ 1 := by
      have := (Rat.cast_le (K := ℝ)).2 hex.2
      push_cast at this
      exact this
    have : m * wq Ω a t + n * wq Ω a s ≤ (((m : ℝ) * r1 + n * r2) / I + 2 * ((m : ℝ) + n) / I) / 2 := by
      have e : (((m : ℝ) * r1 + n * r2) / I + 2 * ((m : ℝ) + n) / I) / 2 =
          m * ((r1 + 2) / (2 * I)) + n * ((r2 + 2) / (2 * I)) := by field_simp; ring
      rw [e]
      exact add_le_add (mul_le_mul_of_nonneg_left b1 hmR) (mul_le_mul_of_nonneg_left b2 hnR)
    linarith
  · -- the generic case: window sum `≤ (m r₁ + n r₂)/I ≤ Z_I ≤ C_{m,n}`
    have hb := bound_sound (M := M) (L := L) hm hn I hsmall.1 hnp (allowed_mono hA) hex
    have hbR : (zval m n I : ℝ) ≤ (bound M L m n : ℝ) := by exact_mod_cast hb
    have : m * wq Ω a t + n * wq Ω a s ≤ ((m : ℝ) * r1 + n * r2) / I := by
      have e : ((m : ℝ) * r1 + n * r2) / I = m * (r1 / I) + n * (r2 / I) := by field_simp
      rw [e]
      exact add_le_add (mul_le_mul_of_nonneg_left hw1 hmR) (mul_le_mul_of_nonneg_left hw2 hnR)
    exact ⟨H, hσH, hνH, (hZ.trans hbR), this⟩

/-- **(F3c) pair bound** `m w(t) + n w(s) ≤ C_{m,n}` -/
theorem field_pairC (hΩ : TargetAdmissible Ω ν) (ha : 0 < a) (hσ : a ∈ Ω σ) {μ : Q} (hμ : ν = μ + μ) {d : ℝ}
    (hC : mkCoef M L h' = some C) (hX : IdxHyp Ω a d σ ν M L h') {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    (hk : m + n ≤ 8 ∨ (m = n ∧ (m = 5 ∨ m = 6) ∧ 7 < L))
    {t s : ℝ} (ht : 0 ≤ t) (htd : t ≤ d) (hs : 0 ≤ s) (hsd : s ≤ d) (hkt : m * t + n * s ≤ 1 + a) :
    m * wq Ω a t + n * wq Ω a s ≤ (C.bnd M L m n : ℝ) := by
  by_cases hw : m * wq Ω a t + n * wq Ω a s ≤ 1
  · refine hw.trans ?_
    have hb := bound_ge_one (M := M) (L := L) hm hn
    have hbnd : C.bnd M L m n = bound M L m n := by
      unfold mkCoef at hC
      cases hcs : (List.range' 2 59).mapM (coefK M L h') with
      | none => simp [hcs] at hC
      | some cs =>
        simp only [hcs, Option.some.injEq] at hC
        subst hC
        exact bnd_eq _ rfl m n
    rw [hbnd]; exact_mod_cast hb
  push Not at hw
  obtain ⟨H, -, -, h1, h2⟩ := pair_core hΩ ha hσ hμ hC hX hm hn hk ht htd hs hsd hkt hw
  linarith


end Shortcut.W8LOW.Low

#print axioms Shortcut.W8LOW.Low.field_capP
#print axioms Shortcut.W8LOW.Low.wq_zero
#print axioms Shortcut.W8LOW.Low.field_pairC
