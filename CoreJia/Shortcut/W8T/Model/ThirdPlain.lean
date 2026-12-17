module
public import Shortcut.W8T.Model.ThirdWord

@[expose] public section


/-! # The plain rows of r8checkall (`plainRow`) hold for a strip system -/

set_option autoImplicit false

noncomputable section
open Finset

namespace Shortcut.W8T.Model
open Shortcut.W8T.R8All Shortcut.W8T.Q

/-- the point of the certificates: `y_j = w_j` (`j < n`), `y_n = δ` -/
def yv (n : ℕ) (δ : ℝ) (w : ℕ → ℝ) (j : ℕ) : ℝ := if j < n then w j else if j = n then δ else 0

section
variable {n : ℕ} {δ : ℝ} {w : ℕ → ℝ}

theorem yv_lt {j : ℕ} (h : j < n) : yv n δ w j = w j := if_pos h
theorem yv_n : yv n δ w n = δ := by simp [yv]

theorem TS.yv0 (T : TS n δ w) (j : ℕ) : 0 ≤ yv n δ w j := by
  unfold yv; split_ifs
  · exact T.w0 j
  · exact T.d0
  · exact le_rfl

theorem TS.yv1 (T : TS n δ w) (j : ℕ) : yv n δ w j ≤ 1 := by
  unfold yv; split_ifs
  · exact T.w1 j
  · exact T.d1.le
  · exact zero_le_one

theorem ev_foldl (y : ℕ → ℝ) : ∀ (f acc : Form),
    (f.foldl (fun acc p => merge acc [p]) acc).ev y = acc.ev y + f.ev y
  | [], acc => by simp [Form.ev]
  | p :: f, acc => by
    rw [List.foldl_cons, ev_foldl y f, ev_merge, Form.ev_cons]
    simp [Form.ev]; ring

theorem ev_norm (f : Form) (y : ℕ → ℝ) : (R8All.norm f).ev y = f.ev y := by
  unfold R8All.norm; rw [ev_foldl]; simp [Form.ev]

theorem ev_wordForm (W : List ℕ) (hW : ∀ j ∈ W, j < n) : (wordForm W).ev (yv n δ w) = (W.map w).sum := by
  unfold wordForm
  rw [ev_norm]
  unfold Form.ev
  rw [List.map_map]
  congr 1
  apply List.map_congr_left
  intro j hj
  simp [yv_lt (hW j hj)]

/-- legality at `β ≥ δ` implies legality at `δ` (`k ≥ 4`) -/
theorem legal_down {k : ℝ} (hk : 4 ≤ k) {b : ℚ} (hb : δ ≤ (b : ℝ)) {S : ℝ}
    (h : (k - hst) * (n + b) - 1 ≤ S) : (k - hst) * (n + δ) - 1 ≤ S := by
  have : 0 ≤ k - hst := by unfold hst; linarith
  have := mul_le_mul_of_nonneg_left hb this
  linarith

theorem H_cast : ((H : ℚ) : ℝ) = hst := by unfold H hst; push_cast; ring

theorem legal_iff {b : ℚ} {W : List ℕ} (h : legal n b W = true) (hb : δ ≤ (b : ℝ)) :
    (∀ j ∈ W, j < n) ∧ 4 ≤ W.length ∧ W.length ≤ 9 ∧
      ((W.length : ℝ) - hst) * (n + δ) - 1 ≤ ((W.sum : ℕ) : ℝ) := by
  simp only [legal, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  obtain ⟨⟨⟨h4, h9⟩, hW⟩, hl⟩ := h
  refine ⟨hW, h4, h9, legal_down (by exact_mod_cast h4) hb ?_⟩
  generalize W.sum = S at hl ⊢
  have := (Rat.cast_le (K := ℝ)).2 hl
  rw [← H_cast]
  push_cast at this ⊢
  exact this

theorem pureOK_iff {b : ℚ} {j k : ℕ} (h : pureOK n b j k = true) (hb : δ ≤ (b : ℝ)) :
    j < n ∧ 3 ≤ k ∧ (k = 3 ∨ ((k : ℝ) - hst) * (n + δ) - 1 ≤ k * j) := by
  simp only [pureOK, Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true, beq_iff_eq] at h
  obtain ⟨⟨hj, hk⟩, hl⟩ := h
  refine ⟨hj, hk, ?_⟩
  by_cases h3 : k = 3
  · exact Or.inl h3
  right
  have hl' := hl.resolve_left h3
  refine legal_down (by exact_mod_cast (show 4 ≤ k by omega)) hb ?_
  have := (Rat.cast_le (K := ℝ)).2 hl'
  rw [← H_cast]
  push_cast at this ⊢
  exact this

/-- chord bound for `z ↦ c + D (α z - β)^+` on `[a,b]` -/
theorem chord {a b z c D α β : ℝ} (hD : 0 ≤ D) (h1 : a ≤ z) (h2 : z ≤ b) :
    c + D * max 0 (α * z - β) ≤ c + D * max 0 (α * a - β) +
      (z - a) * ((c + D * max 0 (α * b - β) - (c + D * max 0 (α * a - β))) / (b - a)) := by
  rcases (h1.trans h2).eq_or_lt with h | h
  · have : z = a := by linarith
    subst this; simp
  have hba : 0 < b - a := by linarith
  have e : z = (b - z) / (b - a) * a + (z - a) / (b - a) * b := by field_simp; ring
  have s1 : 0 ≤ (b - z) / (b - a) := div_nonneg (by linarith) hba.le
  have s2 : 0 ≤ (z - a) / (b - a) := div_nonneg (by linarith) hba.le
  have s3 : (b - z) / (b - a) + (z - a) / (b - a) = 1 := by field_simp; ring
  set s := (b - z) / (b - a)
  set t := (z - a) / (b - a)
  have hm : max 0 (α * z - β) ≤ s * max 0 (α * a - β) + t * max 0 (α * b - β) := by
    apply max_le
    · positivity
    · have a1 := mul_le_mul_of_nonneg_left (le_max_right 0 (α * a - β)) s1
      have a2 := mul_le_mul_of_nonneg_left (le_max_right 0 (α * b - β)) s2
      calc α * z - β = s * (α * a - β) + t * (α * b - β) := by
            linear_combination α * e + β * s3
        _ ≤ _ := add_le_add a1 a2
  have e2 : (z - a) * ((c + D * max 0 (α * b - β) - (c + D * max 0 (α * a - β))) / (b - a)) =
      t * (D * max 0 (α * b - β) - D * max 0 (α * a - β)) := by simp only [t]; ring
  rw [e2]
  have := mul_le_mul_of_nonneg_left hm hD
  have e3 : s = 1 - t := by linarith
  rw [e3] at this
  nlinarith

theorem pureT_nonneg {k : ℕ} {PD : ℚ × ℚ} (h : pureT k = some PD) : 0 ≤ PD.1 ∧ 0 ≤ PD.2 := by
  unfold pureT at h
  obtain ⟨e, he, rfl⟩ := Option.map_eq_some_iff.1 h
  have hall : ∀ e ∈ pureTab, 0 ≤ e.2.1 ∧ 0 ≤ e.2.2 := by decide +kernel
  exact hall e (List.mem_of_find?_eq_some he)

/-- **the plain rows hold** -/
theorem TS.plain (T : TS n δ w) (a b : ℚ) (ha : (a : ℝ) ≤ yv n δ w n) (hb : yv n δ w n ≤ (b : ℝ)) (d : Desc)
    (r : Ineq) (hr : plainRow n a b d = some r) : r.Holds (yv n δ w) := by
  rw [yv_n] at ha hb
  unfold Ineq.Holds
  cases d with
  | plus => simp only [plainRow, Option.some.injEq] at hr; subst hr; simpa [Form.ev, yv_n] using hb
  | minus => simp only [plainRow, Option.some.injEq] at hr; subst hr; simpa [Form.ev, yv_n] using ha
  | mono j =>
    simp only [plainRow] at hr
    split_ifs at hr with hj
    simp only [Option.some.injEq] at hr; subst hr
    have := T.mono j hj.1 hj.2
    simp only [Form.ev, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, yv_lt hj.2,
      yv_lt (show j - 1 < n by omega)]
    push_cast; linarith
  | pp j k =>
    simp only [plainRow] at hr
    split_ifs at hr with hj
    obtain ⟨PD, hPD, rfl⟩ := Option.map_eq_some_iff.1 hr
    obtain ⟨h1, h2, h3⟩ := pureOK_iff hj hb
    simpa [Form.ev, yv_lt h1] using T.capP j k PD h1 hPD h3
  | dd j k =>
    simp only [plainRow] at hr
    split_ifs at hr with hj
    simp only [Bool.and_eq_true, beq_iff_eq] at hj
    obtain ⟨PD, hPD, rfl⟩ := Option.map_eq_some_iff.1 hr
    obtain ⟨h1, h2, h3⟩ := pureOK_iff hj.1 hb
    have := T.capD j k PD hj.2 hPD h3
    simp only [Form.ev, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, yv_lt h1, yv_n]
    push_cast; linarith
  | ll j k l =>
    simp only [plainRow] at hr
    split_ifs at hr with hj
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hj
    obtain ⟨h1, h2, h3⟩ := pureOK_iff hj.1 hb
    cases hk : pureT k with
    | none => simp [hk] at hr
    | some PD =>
      cases hl : pureT l with
      | none => simp [hk, hl] at hr
      | some PD' =>
        simp only [hk, hl, Option.some.injEq] at hr
        subst hr
        have t1 := T.trunc j k l PD PD' h1 hk hl hj.2 h3
        have hD : (0 : ℝ) ≤ (PD.2 : ℝ) := by exact_mod_cast (pureT_nonneg hk).2
        have t2 := chord (c := (PD'.1 : ℝ)) (α := 1 - hst / l)
          (β := (j : ℝ) + 1 / l - (1 - hst / l) * n) hD ha hb
        simp only [Form.ev, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, yv_lt h1, yv_n]
        push_cast
        rw [H_cast]
        have e : ∀ z : ℝ, (1 - hst / l) * z - ((j : ℝ) + 1 / l - (1 - hst / l) * n) =
            (1 - hst / l) * (n + z) - j - 1 / l := fun z => by ring
        simp only [e] at t2
        linarith
  | word W =>
    simp only [plainRow] at hr
    split_ifs at hr with hj
    simp only [Option.some.injEq] at hr; subst hr
    obtain ⟨h1, h2, h3, h4⟩ := legal_iff hj hb
    show (wordForm W).ev (yv n δ w) ≤ _
    rw [ev_wordForm W h1]
    exact T.word_le h1 h2 h3 h4
  | z W => simp [plainRow] at hr
  | s W j u => simp [plainRow] at hr
  | r W hi => simp [plainRow] at hr

end
end Shortcut.W8T.Model

#print axioms Shortcut.W8T.Model.TS.plain
