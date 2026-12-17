module
public import Leanify.LowDenseUpper.Checker
public import Leanify.LowDenseUpper.Rows

@[expose] public section


/-!
# Soundness of the certificate checker

`checkLeaf_sound`: a passing leaf gives `bd * ∑_{i ≤ I} L i ≤ ba * d + bb` on its whole
real interval `[lo, hi]`, for every row-satisfying mass vector with support `I`.
-/

set_option autoImplicit false
noncomputable section

namespace Leanify.LowDenseUpper

/-! ## Words -/

def letters : Word → List ℕ
  | [] => []
  | p :: w => List.replicate p.2 p.1 ++ letters w

theorem letters_sum (w : Word) : (letters w).sum = wsum w := by
  induction w with
  | nil => rfl
  | cons p w ih => simp [letters, wsum, ih, List.sum_replicate, mul_comm]

theorem letters_length (w : Word) : ((letters w).length : ℝ) = (wlen w : ℝ) := by
  induction w with
  | nil => rfl
  | cons p w ih =>
    simp only [letters, wlen, List.length_append, List.length_replicate, Nat.cast_add] at ih ⊢
    rw [ih]

theorem letters_le {I : ℕ} {w : Word} (h : wletters I w = true) : ∀ a ∈ letters w, a ≤ I := by
  induction w with
  | nil => simp [letters]
  | cons p w ih =>
    simp only [wletters, Bool.and_eq_true, decide_eq_true_eq] at h
    intro a ha
    simp only [letters, List.mem_append, List.mem_replicate] at ha
    rcases ha with ⟨_, rfl⟩ | ha
    · exact h.1
    · exact ih h.2 a ha

theorem sum_ind (I j : ℕ) (L : ℕ → ℝ) :
    ∑ i ∈ Finset.range (I + 1), ((ind i j : ℤ) : ℝ) * L i = if j ≤ I then L j else 0 := by
  simp only [ind]
  have : ∀ i, (((if i = j then 1 else 0 : ℤ)) : ℝ) * L i = if i = j then L j else 0 := by
    intro i; split_ifs with h <;> simp [h]
  simp only [this, Finset.sum_ite_eq', Finset.mem_range]
  by_cases h : j ≤ I
  · simp [h, show j < I + 1 by omega]
  · simp [h, show ¬ j < I + 1 by omega]

theorem sum_wcount {I : ℕ} (L : ℕ → ℝ) {w : Word} (h : wletters I w = true) :
    ∑ i ∈ Finset.range (I + 1), ((wcount w i : ℤ) : ℝ) * L i = ((letters w).map L).sum := by
  induction w with
  | nil => simp [wcount, letters]
  | cons p w ih =>
    simp only [wletters, Bool.and_eq_true, decide_eq_true_eq] at h
    have e : ∀ i, ((wcount (p :: w) i : ℤ) : ℝ) * L i =
        (if i = p.1 then (p.2 : ℝ) * L p.1 else 0) + ((wcount w i : ℤ) : ℝ) * L i := by
      intro i
      simp only [wcount]
      by_cases hi : p.1 = i
      · subst hi; simp; ring
      · simp [hi, Ne.symm hi]
    simp only [e, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_range,
      show p.1 < I + 1 by omega, ite_true, ih h.2, letters, List.map_append, List.sum_append,
      List.map_replicate, List.sum_replicate, nsmul_eq_mul]

/-! ## Rows are valid -/

theorem row_valid {m I : ℕ} {d : ℝ} {L : ℕ → ℝ} (hR : URows m d L) (hS : Supp m I L)
    (r : Row) (hr : rowOK m I r = true) :
    ∑ i ∈ Finset.range (I + 1), ((coef m r i : ℤ) : ℝ) * L i ≤
      ((alpha r : ℤ) : ℝ) * d + ((beta r : ℤ) : ℝ) := by
  have hIm : 2 * I < m := hS.two
  cases r with
  | box j =>
    simp only [rowOK, decide_eq_true_eq] at hr
    simp only [coef, alpha, beta, sum_ind, hr, ite_true]
    push_cast; linarith [hR.le_d j]
  | nest j =>
    simp only [rowOK, decide_eq_true_eq] at hr
    simp only [coef, alpha, beta, Int.cast_sub, sub_mul, Finset.sum_sub_distrib, sum_ind, hr,
      show j ≤ I by omega, ite_true]
    push_cast
    linarith [hR.anti j (j + 1) (by omega) (by omega)]
  | dense =>
    simp only [coef, alpha, beta, Int.cast_mul, mul_assoc, ← Finset.mul_sum, sum_ind,
      Nat.zero_le, ite_true]
    push_cast
    linarith [hR.dense]
  | bm j k =>
    simp only [rowOK, Bool.and_eq_true, decide_eq_true_eq] at hr
    simp only [coef, alpha, beta, Int.cast_sub, Int.cast_add, sub_mul, add_mul,
      Finset.sum_sub_distrib, Finset.sum_add_distrib, sum_ind, hr.1, hr.2, ite_true]
    have h := hR.bm j k (by omega) (by omega) (hS.pos j hr.1) (hS.pos k hr.2)
    push_cast
    split_ifs with hM
    · linarith
    · have : L (min (j + k) m) = 0 := hS.zero _ (by omega) (min_le_right _ _)
      linarith
  | birth w =>
    simp only [rowOK, Bool.and_eq_true, decide_eq_true_eq] at hr
    have hlet := letters_le hr.1
    have h := hR.birth (letters w)
      (fun a ha => ⟨by have := hlet a ha; omega, hS.pos a (hlet a ha)⟩)
      (by rw [letters_sum]; exact hr.2)
    simp only [coef, alpha, beta, Int.cast_add, Int.cast_mul, add_mul, mul_assoc,
      Finset.sum_add_distrib, ← Finset.mul_sum, sum_ind, Nat.zero_le, ite_true,
      sum_wcount L hr.1]
    rw [letters_length] at h
    push_cast
    linarith
  | word w =>
    simp only [rowOK, Bool.and_eq_true, decide_eq_true_eq] at hr
    have hlet := letters_le hr.1
    have h := hR.word (letters w)
      (fun a ha => ⟨by have := hlet a ha; omega, hS.pos a (hlet a ha)⟩)
      (by rw [letters_sum]; exact hr.2)
    simp only [coef, alpha, beta, Int.cast_add, add_mul,
      Finset.sum_add_distrib, sum_ind, Nat.zero_le, ite_true, sum_wcount L hr.1]
    rw [letters_length] at h
    have hlo := hR.d_lo
    have hhi := hR.d_hi
    split_ifs with hl
    · have hl' : (wlen w : ℝ) ≤ 3 := by exact_mod_cast hl
      have : (wlen w : ℝ) * d - 1 ≤ 0 := by nlinarith
      rw [max_eq_left this] at h
      push_cast; linarith
    · have hl' : (4 : ℝ) ≤ wlen w := by exact_mod_cast (by omega : 4 ≤ wlen w)
      have : 0 ≤ (wlen w : ℝ) * d - 1 := by nlinarith
      rw [max_eq_right this] at h
      push_cast; linarith

/-! ## Linear combination -/

theorem comb_valid {m I : ℕ} {d : ℝ} {L : ℕ → ℝ} (hR : URows m d L) (hS : Supp m I L)
    (rs : List (Row × ℕ)) (hok : allRowsOK m I rs = true) :
    ∑ i ∈ Finset.range (I + 1), ((covSum m i rs : ℤ) : ℝ) * L i ≤
      ((alphaSum rs : ℤ) : ℝ) * d + ((betaSum rs : ℤ) : ℝ) := by
  induction rs with
  | nil => simp [covSum, alphaSum, betaSum]
  | cons rw rs ih =>
    simp only [allRowsOK, Bool.and_eq_true] at hok
    have h1 := row_valid hR hS rw.1 hok.1
    have h2 := ih hok.2
    have hw : (0 : ℝ) ≤ (rw.2 : ℝ) := by positivity
    simp only [covSum, alphaSum, betaSum, Int.cast_add, Int.cast_mul, Int.cast_natCast, add_mul,
      Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum]
    have := mul_le_mul_of_nonneg_left h1 hw
    nlinarith

theorem coverOK_spec {m : ℕ} {den : ℤ} {rs : List (Row × ℕ)} :
    ∀ {I : ℕ}, coverOK m den rs I = true → ∀ i, i ≤ I → den ≤ covSum m i rs := by
  intro I
  induction I with
  | zero =>
    intro h i hi
    simp only [coverOK, decide_eq_true_eq] at h
    have : i = 0 := by omega
    subst this; exact h
  | succ I ih =>
    intro h i hi
    simp only [coverOK, Bool.and_eq_true, decide_eq_true_eq] at h
    rcases Nat.lt_or_ge i (I + 1) with hlt | hge
    · exact ih h.2 i (by omega)
    · have : i = I + 1 := by omega
      subst this; exact h.1

def frac (x : ℕ × ℕ) : ℝ := (x.1 : ℝ) / (x.2 : ℝ)

theorem fle_spec {x y : ℕ × ℕ} (hx : 0 < x.2) (hy : 0 < y.2) (h : fle x y = true) :
    frac x ≤ frac y := by
  simp only [fle, decide_eq_true_eq] at h
  unfold frac
  have hx' : (0 : ℝ) < x.2 := by exact_mod_cast hx
  have hy' : (0 : ℝ) < y.2 := by exact_mod_cast hy
  rw [div_le_div_iff₀ hx' hy']
  exact_mod_cast h

theorem endOK_spec {A B : ℤ} {den : ℕ} {b : Budget} {x : ℕ × ℕ} (hx : 0 < x.2)
    (h : endOK A B den b x = true) :
    ((A : ℝ) * frac x + B) * (b.bd : ℝ) ≤ (den : ℝ) * ((b.ba : ℝ) * frac x + b.bb) := by
  simp only [endOK, decide_eq_true_eq] at h
  have hx' : (0 : ℝ) < x.2 := by exact_mod_cast hx
  have h' : ((A : ℝ) * x.1 + B * x.2) * b.bd ≤ (den : ℝ) * (b.ba * x.1 + b.bb * x.2) := by
    exact_mod_cast h
  unfold frac
  have e1 : (A : ℝ) * (x.1 / x.2) + B = (A * x.1 + B * x.2) / x.2 := by field_simp
  have e2 : (b.ba : ℝ) * (x.1 / x.2) + b.bb = (b.ba * x.1 + b.bb * x.2) / x.2 := by field_simp
  rw [e1, e2, div_mul_eq_mul_div, mul_div_assoc', div_le_div_iff_of_pos_right hx']
  exact h'

/-- An affine function nonnegative at both endpoints is nonnegative in between. -/
theorem affine_between {a c lo hi d : ℝ} (hlo : 0 ≤ a * lo + c) (hhi : 0 ≤ a * hi + c)
    (h1 : lo ≤ d) (h2 : d ≤ hi) : 0 ≤ a * d + c := by
  rcases eq_or_lt_of_le (h1.trans h2) with he | hlt
  · have : d = lo := le_antisymm (he ▸ h2) h1
    rw [this]; exact hlo
  · have key : (a * d + c) * (hi - lo) = (a * lo + c) * (hi - d) + (a * hi + c) * (d - lo) := by
      ring
    have : 0 ≤ (a * d + c) * (hi - lo) := by
      rw [key]; exact add_nonneg (mul_nonneg hlo (by linarith)) (mul_nonneg hhi (by linarith))
    exact nonneg_of_mul_nonneg_left this (by linarith)

theorem checkLeaf_sound {m I : ℕ} {lo hi : ℕ × ℕ} {b : Budget} {lf : Leaf}
    (h : checkLeaf m I lo hi b lf = true) (hlo : 0 < lo.2) (hhi : 0 < hi.2)
    {d : ℝ} {L : ℕ → ℝ} (hR : URows m d L) (hS : Supp m I L)
    (hd1 : frac lo ≤ d) (hd2 : d ≤ frac hi) :
    (b.bd : ℝ) * ∑ i ∈ Finset.range (I + 1), L i ≤ (b.ba : ℝ) * d + b.bb := by
  simp only [checkLeaf, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨hden, hrows⟩, hcov⟩, hend1⟩, hend2⟩ := h
  set A := alphaSum lf.rows
  set B := betaSum lf.rows
  have hcomb := comb_valid hR hS lf.rows hrows
  have hc := coverOK_spec hcov
  have hW : (lf.den : ℝ) * ∑ i ∈ Finset.range (I + 1), L i ≤ (A : ℝ) * d + B := by
    refine le_trans ?_ hcomb
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i hi => ?_
    have := hc i (by simp at hi; omega)
    have h' : ((lf.den : ℤ) : ℝ) ≤ ((covSum m i lf.rows : ℤ) : ℝ) := by exact_mod_cast this
    simp only [Int.cast_natCast] at h'
    exact mul_le_mul_of_nonneg_right h' (hR.nonneg i)
  have e1 := endOK_spec hlo hend1
  have e2 := endOK_spec hhi hend2
  -- f(x) = den (ba x + bb) - bd (A x + B) ≥ 0 on [lo,hi]
  have hf := affine_between (a := (lf.den : ℝ) * b.ba - b.bd * A)
    (c := (lf.den : ℝ) * b.bb - b.bd * B) (by nlinarith) (by nlinarith) hd1 hd2
  have hden' : (0 : ℝ) < lf.den := by exact_mod_cast hden
  have hbd : (0 : ℝ) ≤ b.bd := by positivity
  have key : (lf.den : ℝ) * ((b.bd : ℝ) * ∑ i ∈ Finset.range (I + 1), L i) ≤
      (lf.den : ℝ) * ((b.ba : ℝ) * d + b.bb) := by
    have := mul_le_mul_of_nonneg_left hW hbd
    nlinarith
  exact le_of_mul_le_mul_left key hden'

theorem checkLeaves_sound {m : ℕ} {lo hi : ℕ × ℕ} {b : Budget} :
    ∀ (leaves : List Leaf) (I0 : ℕ), checkLeaves m lo hi b I0 leaves = true →
      ∀ I, I0 ≤ I → 2 * I < m → ∃ lf, checkLeaf m I lo hi b lf = true := by
  intro leaves
  induction leaves with
  | nil =>
    intro I0 h I hI h2
    simp only [checkLeaves, decide_eq_true_eq] at h
    omega
  | cons lf rest ih =>
    intro I0 h I hI h2
    simp only [checkLeaves, Bool.and_eq_true] at h
    rcases eq_or_lt_of_le hI with he | hlt
    · subst he; exact ⟨lf, h.1⟩
    · exact ih (I0 + 1) h.2 I (by omega) h2

/-- Segment soundness: the budget at `d` bounds the support sum. -/
theorem checkSeg_sound {m : ℕ} {bud : Code → Option Budget}
    {codeOK : ℕ × ℕ → ℕ × ℕ → Code → Bool} {s : Seg} (h : checkSegWith m bud codeOK s = true)
    {d : ℝ} {L : ℕ → ℝ} (hR : URows m d L) {I : ℕ} (hS : Supp m I L)
    (hd1 : frac s.lo ≤ d) (hd2 : d ≤ frac s.hi) :
    0 < s.lo.2 ∧ 0 < s.hi.2 ∧ codeOK s.lo s.hi s.code = true ∧
      ∃ b, bud s.code = some b ∧ 0 < b.bd ∧
        (b.bd : ℝ) * ∑ i ∈ Finset.range (I + 1), L i ≤ (b.ba : ℝ) * d + b.bb := by
  unfold checkSegWith at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨hlo, hhi⟩, _⟩, hcode⟩, hb⟩ := h
  refine ⟨hlo, hhi, hcode, ?_⟩
  cases hbud : bud s.code with
  | none => rw [hbud] at hb; simp at hb
  | some b =>
    rw [hbud] at hb
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hb
    obtain ⟨lf, hlf⟩ := checkLeaves_sound s.leaves 0 hb.2 I (Nat.zero_le _) hS.two
    exact ⟨b, rfl, hb.1, checkLeaf_sound hlf hlo hhi hR hS hd1 hd2⟩

theorem checkChain_sound {m : ℕ} {bud : Code → Option Budget}
    {codeOK : ℕ × ℕ → ℕ × ℕ → Code → Bool} :
    ∀ (segs : List Seg) (cur : ℕ × ℕ), checkChain m bud codeOK cur segs = true →
      ∀ d : ℝ, frac cur ≤ d → d ≤ 1 / 3 →
        ∃ s ∈ segs, checkSegWith m bud codeOK s = true ∧ frac s.lo ≤ d ∧ d ≤ frac s.hi := by
  intro segs
  induction segs with
  | nil => intro cur h; simp [checkChain] at h
  | cons s rest ih =>
    intro cur h d hd1 hd2
    cases rest with
    | nil =>
      simp only [checkChain, Bool.and_eq_true, beq_iff_eq] at h
      obtain ⟨⟨hl, hh⟩, hs⟩ := h
      refine ⟨s, by simp, hs, by rw [hl]; exact hd1, ?_⟩
      rw [hh]; unfold frac; norm_num; exact hd2
    | cons t rest' =>
      simp only [checkChain, Bool.and_eq_true, beq_iff_eq] at h
      obtain ⟨⟨hl, hs⟩, hc⟩ := h
      by_cases hds : d ≤ frac s.hi
      · exact ⟨s, by simp, hs, by rw [hl]; exact hd1, hds⟩
      · push Not at hds
        obtain ⟨s', hs'mem, hs'⟩ := ih s.hi hc d hds.le hd2
        exact ⟨s', List.mem_cons_of_mem _ hs'mem, hs'⟩

end Leanify.LowDenseUpper
