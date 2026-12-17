module
public import Leanify.LowDenseUpper.Sound
public import Leanify.LowDense.Scalar

@[expose] public section


/-!
# Budget semantics: the six exact pieces of `E` on `[1/4,1/3]` are below the scalar
envelope, and the prime / grid budget codes bound the target functions.
-/

set_option autoImplicit false
noncomputable section

namespace Leanify.LowDenseUpper
open Erdos361.Final Erdos361.W0Contract MeasureTheory Set

theorem sub_gamma (k j : ℕ) {a b : ℝ} (ha : ((j : ℝ) + 1) / ((k : ℝ) + 2) ≤ a)
    (hb : b ≤ ((j : ℝ) + 1) / ((k : ℝ) + 1)) : Ioo a b ⊆ gamma k := by
  intro t ⟨h1, h2⟩
  exact mem_iUnion.mpr ⟨j, lt_of_le_of_lt ha h1, lt_of_lt_of_le h2 hb⟩

/-- Three ordered disjoint open subintervals of `gamma k ∩ [0,d]`. -/
theorem gamma_three (k : ℕ) {d a1 b1 a2 b2 a3 b3 : ℝ} (hd : 0 ≤ d) (h0 : 0 ≤ a1)
    (h1 : a1 ≤ b1) (h12 : b1 ≤ a2) (h2 : a2 ≤ b2) (h23 : b2 ≤ a3) (h3 : a3 ≤ b3)
    (hb3 : b3 ≤ d) (s1 : Ioo a1 b1 ⊆ gamma k) (s2 : Ioo a2 b2 ⊆ gamma k)
    (s3 : Ioo a3 b3 ⊆ gamma k) :
    (b1 - a1) + (b2 - a2) + (b3 - a3) ≤ envelope d := by
  have hle : intervalMass (gamma k) d ≤ envelope d :=
    le_csSup (Erdos361.W0Foundations.envelope_bddAbove d hd) ⟨k, rfl⟩
  refine le_trans ?_ hle
  set S := Ioo a1 b1 ∪ Ioo a2 b2 ∪ Ioo a3 b3
  have hsub : S ⊆ gamma k ∩ Icc 0 d := by
    intro t ht
    rcases ht with (ht | ht) | ht
    · exact ⟨s1 ht, by linarith [ht.1], by linarith [ht.2]⟩
    · exact ⟨s2 ht, by linarith [ht.1], by linarith [ht.2]⟩
    · exact ⟨s3 ht, by linarith [ht.1], by linarith [ht.2]⟩
  have hd12 : Disjoint (Ioo a1 b1) (Ioo a2 b2) :=
    Set.disjoint_left.mpr fun t ht ht' => by linarith [ht.2, ht'.1]
  have hd3 : Disjoint (Ioo a1 b1 ∪ Ioo a2 b2) (Ioo a3 b3) :=
    Set.disjoint_left.mpr fun t ht ht' => by
      rcases ht with ht | ht
      · linarith [ht.2, ht'.1]
      · linarith [ht.2, ht'.1]
  have hvol : volume S = ENNReal.ofReal (b1 - a1) + ENNReal.ofReal (b2 - a2) +
      ENNReal.ofReal (b3 - a3) := by
    simp only [S]
    rw [measure_union hd3 measurableSet_Ioo, measure_union hd12 measurableSet_Ioo]
    simp [Real.volume_Ioo]
  have hm := ENNReal.toReal_mono (Erdos361.W0Foundations.intervalMass_lt_top (gamma k) d).ne
    (measure_mono hsub)
  rw [hvol, ENNReal.toReal_add (by simp) (by simp), ENNReal.toReal_add (by simp) (by simp),
    ENNReal.toReal_ofReal (by linarith), ENNReal.toReal_ofReal (by linarith),
    ENNReal.toReal_ofReal (by linarith)] at hm
  exact hm

theorem Ioo_self_sub (a : ℝ) (S : Set ℝ) : Ioo a a ⊆ S := by
  rw [Ioo_self]; exact empty_subset _

/-- Each exact piece of `E` lies below the envelope (and below `d`). -/
theorem piece_spec {k : ℕ} {pc : Piece} (hk : pieces[k]? = some pc) {d : ℝ}
    (h1 : frac pc.lo ≤ d) (h2 : d ≤ frac pc.hi) :
    0 < pc.lo.2 ∧ 0 < pc.hi.2 ∧ 0 < pc.cd ∧
      (pc.s : ℝ) * d + (pc.cn : ℝ) / pc.cd ≤ envelope d ∧
      (pc.s : ℝ) * d + (pc.cn : ℝ) / pc.cd ≤ d := by
  rcases k with _ | _ | _ | _ | _ | _ | k
  all_goals simp only [pieces, List.getElem?_cons_zero, List.getElem?_cons_succ,
    Option.some.injEq] at hk
  all_goals try (subst hk; simp only [frac] at h1 h2; norm_num at h1 h2 ⊢)
  · -- piece 0: 1/20 via Γ4 = gamma 3
    have := gamma_three 3 (d := d) (a1 := 1/5) (b1 := 1/4) (a2 := 1/4) (b2 := 1/4) (a3 := 1/4)
      (b3 := 1/4) (by linarith) (by norm_num) (by norm_num) le_rfl le_rfl le_rfl le_rfl h1
      (sub_gamma 3 0 (by norm_num) (by norm_num)) (Ioo_self_sub _ _) (Ioo_self_sub _ _)
    first | (constructor <;> linarith) | linarith
  · -- piece 1: d - 13/56 via Γ7 = gamma 6
    have := gamma_three 6 (d := d) (a1 := 1/8) (b1 := 1/7) (a2 := 1/4) (b2 := d) (a3 := d)
      (b3 := d) (by linarith) (by norm_num) (by norm_num) (by norm_num) (by linarith) le_rfl
      le_rfl le_rfl (sub_gamma 6 0 (by norm_num) (by norm_num))
      (sub_gamma 6 1 (by norm_num) (by linarith)) (Ioo_self_sub _ _)
    first | (constructor <;> linarith) | linarith
  · -- piece 2: 3/56 via gamma 6
    have := gamma_three 6 (d := d) (a1 := 1/8) (b1 := 1/7) (a2 := 1/4) (b2 := 2/7) (a3 := 2/7)
      (b3 := 2/7) (by linarith) (by norm_num) (by norm_num) (by norm_num) (by norm_num) le_rfl
      le_rfl h1 (sub_gamma 6 0 (by norm_num) (by norm_num))
      (sub_gamma 6 1 (by norm_num) (by norm_num)) (Ioo_self_sub _ _)
    first | (constructor <;> linarith) | linarith
  · -- piece 3: d - 27/110 via Γ10 = gamma 9
    have := gamma_three 9 (d := d) (a1 := 1/11) (b1 := 1/10) (a2 := 2/11) (b2 := 1/5)
      (a3 := 3/11) (b3 := d) (by linarith) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by linarith) le_rfl
      (sub_gamma 9 0 (by norm_num) (by norm_num)) (sub_gamma 9 1 (by norm_num) (by norm_num))
      (sub_gamma 9 2 (by norm_num) (by linarith))
    first | (constructor <;> linarith) | linarith
  · -- piece 4: 3/55 via gamma 9
    have := gamma_three 9 (d := d) (a1 := 1/11) (b1 := 1/10) (a2 := 2/11) (b2 := 1/5)
      (a3 := 3/11) (b3 := 3/10) (by linarith) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) h1
      (sub_gamma 9 0 (by norm_num) (by norm_num)) (sub_gamma 9 1 (by norm_num) (by norm_num))
      (sub_gamma 9 2 (by norm_num) (by norm_num))
    first | (constructor <;> linarith) | linarith
  · -- piece 5: d - 1/4 via Γ3 = gamma 2
    have := gamma_three 2 (d := d) (a1 := 1/4) (b1 := d) (a2 := d) (b2 := d) (a3 := d)
      (b3 := d) (by linarith) (by norm_num) (by linarith) le_rfl le_rfl le_rfl le_rfl le_rfl
      (sub_gamma 2 0 (by norm_num) (by linarith)) (Ioo_self_sub _ _) (Ioo_self_sub _ _)
    first | (constructor <;> linarith) | linarith
  · simp at hk

theorem inPiece_spec {lo hi : ℕ × ℕ} {pc : Piece} (hlo : 0 < lo.2) (hhi : 0 < hi.2)
    (hpl : 0 < pc.lo.2) (hph : 0 < pc.hi.2) (h : inPiece lo hi pc = true) :
    frac pc.lo ≤ frac lo ∧ frac hi ≤ frac pc.hi := by
  simp only [inPiece, Bool.and_eq_true] at h
  exact ⟨fle_spec hpl hlo h.1, fle_spec hhi hph h.2⟩

/-- Pieces have positive denominators (needed before locating `d`). -/
theorem piece_pos {k : ℕ} {pc : Piece} (hk : pieces[k]? = some pc) :
    0 < pc.lo.2 ∧ 0 < pc.hi.2 ∧ 0 < pc.cd := by
  rcases k with _ | _ | _ | _ | _ | _ | k
  all_goals simp only [pieces, List.getElem?_cons_zero, List.getElem?_cons_succ,
    Option.some.injEq] at hk
  all_goals try (subst hk; norm_num)
  simp at hk

/-! ## Certificate theorems -/

theorem prime_cert_sound {m : ℕ} {segs : List Seg} (h : checkPrime m segs = true) (hm : 1 ≤ m)
    {d : ℝ} {L : ℕ → ℝ} (hR : URows m d L) :
    ∑ i ∈ Finset.range (m + 1), L i ≤ ((m : ℝ) + 1) * max (envelope d) (stair (m + 1) d) := by
  obtain ⟨I, hS⟩ := exists_supp hR
  rw [sum_supp hS]
  have hd14 : frac (1, 4) ≤ d := by unfold frac; norm_num; exact hR.d_lo
  obtain ⟨s, _, hs, hd1, hd2⟩ := checkChain_sound segs (1, 4) h d hd14 hR.d_hi
  obtain ⟨hlo, hhi, hcode, b, hb, hbd, hbound⟩ := checkSeg_sound hs hR hS hd1 hd2
  set T := ∑ i ∈ Finset.range (I + 1), L i
  cases hc : s.code with
  | E k =>
    rw [hc] at hcode hb
    simp only [primeCodeOK] at hcode
    simp only [primeBudget] at hb
    cases hk : pieces[k]? with
    | none => simp [hk] at hcode
    | some pc =>
      try simp only [hk] at hcode hb
      simp only [Option.some.injEq] at hb
      subst hb
      obtain ⟨hpl, hph, hcd⟩ := piece_pos hk
      obtain ⟨i1, i2⟩ := inPiece_spec hlo hhi hpl hph hcode
      obtain ⟨-, -, -, henv, -⟩ := piece_spec hk (i1.trans hd1) (hd2.trans i2)
      have hcd' : (0 : ℝ) < pc.cd := by exact_mod_cast hcd
      simp only at hbound
      push_cast at hbound
      have : T ≤ ((m : ℝ) + 1) * ((pc.s : ℝ) * d + (pc.cn : ℝ) / pc.cd) := by
        have e : ((m : ℝ) + 1) * ((pc.s : ℝ) * d + (pc.cn : ℝ) / pc.cd) =
            (((m : ℝ) + 1) * pc.s * pc.cd * d + ((m : ℝ) + 1) * pc.cn) / pc.cd := by
          field_simp
        rw [e, le_div_iff₀ hcd']
        linarith
      calc T ≤ _ := this
        _ ≤ ((m : ℝ) + 1) * envelope d := by gcongr
        _ ≤ _ := by gcongr; exact le_max_left _ _
  | P J =>
    rw [hc] at hcode hb
    simp only [primeCodeOK, Bool.and_eq_true, decide_eq_true_eq] at hcode
    simp only [primeBudget, Option.some.injEq] at hb
    subst hb
    simp only at hbound
    have hmR : (0 : ℝ) < m := by exact_mod_cast hm
    have hray := Leanify.LowDense.ray_le_stair (I := J - 1) (d := d) hm (by omega) (by linarith [hR.d_lo])
    have hJ : ((J - 1 : ℕ) : ℝ) = (J : ℝ) - 1 := by rw [Nat.cast_sub hcode.1]; simp
    rw [hJ] at hray
    push_cast at hbound
    have : T ≤ (J : ℝ) * d - ((J : ℝ) - 1) * J / (2 * m) := by
      have e : (J : ℝ) * d - ((J : ℝ) - 1) * J / (2 * m) =
          (2 * m * J * d - ((J : ℝ) - 1) * J) / (2 * m) := by field_simp
      rw [e, le_div_iff₀ (by positivity)]
      linarith
    calc T ≤ _ := this
      _ ≤ ((m : ℝ) + 1) * stair (m + 1) d := by
        have e : ((J : ℝ) - 1 + 1) = J := by ring
        rw [e] at hray; linarith
      _ ≤ _ := by gcongr; exact le_max_right _ _

theorem grid_cert_sound {n P0 : ℕ} {segs : List Seg} (h : checkGrid n P0 segs = true)
    (hP0 : 2 ≤ P0) {d : ℝ} {L : ℕ → ℝ} (hR : URows n d L) :
    ∃ e : ℝ, e ≤ envelope d ∧ e ≤ d ∧
      ∑ i ∈ Finset.range (n + 1), L i ≤ (n : ℝ) * ((P0 : ℝ) * e - d) / ((P0 : ℝ) - 1) := by
  obtain ⟨I, hS⟩ := exists_supp hR
  rw [sum_supp hS]
  have hd14 : frac (1, 4) ≤ d := by unfold frac; norm_num; exact hR.d_lo
  obtain ⟨s, _, hs, hd1, hd2⟩ := checkChain_sound segs (1, 4) h d hd14 hR.d_hi
  obtain ⟨hlo, hhi, hcode, b, hb, hbd, hbound⟩ := checkSeg_sound hs hR hS hd1 hd2
  set T := ∑ i ∈ Finset.range (I + 1), L i
  cases hc : s.code with
  | P J => rw [hc] at hcode; simp [gridCodeOK] at hcode
  | E k =>
    rw [hc] at hcode hb
    simp only [gridCodeOK] at hcode
    simp only [gridBudget] at hb
    cases hk : pieces[k]? with
    | none => simp [hk] at hcode
    | some pc =>
      try simp only [hk] at hcode hb
      simp only [Option.some.injEq] at hb
      subst hb
      obtain ⟨hpl, hph, hcd⟩ := piece_pos hk
      obtain ⟨i1, i2⟩ := inPiece_spec hlo hhi hpl hph hcode
      obtain ⟨-, -, -, henv, hed⟩ := piece_spec hk (i1.trans hd1) (hd2.trans i2)
      refine ⟨(pc.s : ℝ) * d + (pc.cn : ℝ) / pc.cd, henv, hed, ?_⟩
      have hcd' : (0 : ℝ) < pc.cd := by exact_mod_cast hcd
      have hP : (0 : ℝ) < (P0 : ℝ) - 1 := by
        have : (2 : ℝ) ≤ P0 := by exact_mod_cast hP0
        linarith
      have hcast : (((P0 - 1 : ℕ) : ℕ) : ℝ) = (P0 : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega)]; simp
      simp only [Nat.cast_mul, hcast] at hbound
      push_cast at hbound
      rw [le_div_iff₀ hP]
      have e : (n : ℝ) * ((P0 : ℝ) * ((pc.s : ℝ) * d + (pc.cn : ℝ) / pc.cd) - d) =
          ((n : ℝ) * ((P0 : ℝ) * pc.s - 1) * pc.cd * d + n * P0 * pc.cn) / pc.cd := by
        field_simp
        ring
      rw [e, le_div_iff₀ hcd']
      nlinarith

end Leanify.LowDenseUpper
