module
public import Mathlib.Tactic.NormNum.Parity
public import Mathlib.Tactic.NormNum.Prime
public import Mathlib.Tactic.NormNum.IsCoprime
public import Mathlib.Tactic.NormNum.GCD
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Data.List.GetD
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Data.Fin.Tuple.Sort
public import Shortcut.W8LOW.W8.Defs
public import Mathlib.Tactic.Abel
public import Mathlib.Tactic.ApplyFun
public import Mathlib.Tactic.ByContra
public import Mathlib.Tactic.Choose
public import Mathlib.Tactic.Convert
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.GCongr
public import Mathlib.Tactic.IntervalCases
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.NthRewrite
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Push
public import Mathlib.Tactic.Rify
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.SimpRw
public import Mathlib.Tactic.SplitIfs
public import Mathlib.Tactic.Tauto
public import Mathlib.Tactic.Zify
public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Order.Floor.Semiring
public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.Nat.Factors
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.List.Sort

@[expose] public section

-- Shortcut.W8LOW.W8.Sound
section
/-! # W8LOW: soundness of the Lemma 8.157 certificate check (rows and forms) -/

set_option autoImplicit false

namespace Shortcut.W8LOW.W8

open Finset

variable {n : ℕ}

/-- evaluation of a form at a valuation -/
def evalF (V : Var → ℝ) (F : Form) : ℝ := (F.map fun t => (t.1 : ℝ) * V t.2).sum

@[simp] theorem evalF_nil (V : Var → ℝ) : evalF V [] = 0 := rfl

@[simp] theorem evalF_cons (V : Var → ℝ) (t : ℤ × Var) (F : Form) :
    evalF V (t :: F) = (t.1 : ℝ) * V t.2 + evalF V F := by
  simp [evalF]

@[simp] theorem evalF_append (V : Var → ℝ) (F G : Form) : evalF V (F ++ G) = evalF V F + evalF V G := by
  simp [evalF]

theorem evalF_smul (V : Var → ℝ) (m : ℤ) (F : Form) : evalF V (Form.smul m F) = m * evalF V F := by
  induction F with
  | nil => simp [Form.smul]
  | cons t F ih =>
    simp only [Form.smul, List.map_cons, evalF_cons] at ih ⊢
    rw [ih]; push_cast; ring

theorem Var.key_inj {a b : Var} (h : a.key = b.key) : a = b := by
  cases a <;> cases b <;> simp [Var.key] at h ⊢ <;> omega

theorem evalF_insertTerm (V : Var → ℝ) (t : ℤ × Var) (F : Form) :
    evalF V (insertTerm t F) = evalF V F + (t.1 : ℝ) * V t.2 := by
  induction F with
  | nil => simp [insertTerm]
  | cons s F ih =>
    unfold insertTerm
    split_ifs with h hz
    · have he : (s.1 : ℝ) + t.1 = 0 := by exact_mod_cast hz
      rw [evalF_cons, Var.key_inj (beq_iff_eq.1 h), show (s.1 : ℝ) = -t.1 by linarith only [he]]
      ring
    · simp only [evalF_cons]; rw [Var.key_inj (beq_iff_eq.1 h)]; push_cast; ring
    · simp only [evalF_cons, ih]; ring

theorem evalF_combine (V : Var → ℝ) (F : Form) : evalF V (combine F) = evalF V F := by
  have key : ∀ (acc : Form) (L : Form), evalF V (L.foldl (fun acc t => insertTerm t acc) acc) =
      evalF V acc + evalF V L := by
    intro acc L
    induction L generalizing acc with
    | nil => simp
    | cons t L ih =>
      simp only [List.foldl_cons, evalF_cons]
      rw [ih, evalF_insertTerm]; ring
  simpa [combine] using key [] F

theorem evalF_nonneg (V : Var → ℝ) (hV : ∀ v, 0 ≤ V v) (F : Form) (hF : ∀ t ∈ F, 0 ≤ t.1) :
    0 ≤ evalF V F := by
  induction F with
  | nil => simp
  | cons t F ih =>
    simp only [evalF_cons]
    have h1 : (0 : ℝ) ≤ t.1 := by exact_mod_cast hF t (by simp)
    have := ih (fun s hs => hF s (by simp [hs]))
    have := hV t.2
    positivity

/-! ## Valuation -/

/-- the valuation of the variables (indices cast into `ZMod n`) -/
def val (h x B : ℝ) (w u f : ZMod n → ℝ) : Var → ℝ
  | .h => h
  | .x => x
  | .B => B
  | .w i => w (i : ZMod n)
  | .u i => u (i : ZMod n)
  | .f i => f (i : ZMod n)
  | .one => 1

/-- the finset of a list of naturals -/
def toFin (n : ℕ) (L : List ℕ) : Finset (ZMod n) := (L.map fun i : ℕ => (i : ZMod n)).toFinset

theorem cast_inj [NeZero n] {a b : ℕ} (ha : a < n) (hb : b < n) (h : (a : ZMod n) = (b : ZMod n)) :
    a = b := by
  have := congrArg ZMod.val h
  rwa [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at this

theorem mem_toFin_iff [NeZero n] {L : List ℕ} (hL : ∀ a ∈ L, a < n) {a : ℕ} (ha : a < n) :
    (a : ZMod n) ∈ toFin n L ↔ a ∈ L := by
  unfold toFin
  rw [List.mem_toFinset, List.mem_map]
  constructor
  · rintro ⟨b, hb, he⟩
    rwa [← cast_inj (hL b hb) ha he]
  · intro h; exact ⟨a, h, rfl⟩

theorem cast_ne_zero [NeZero n] {a : ℕ} (ha : a < n) (h0 : a ≠ 0) : (a : ZMod n) ≠ 0 := by
  intro h
  apply h0
  have := cast_inj ha (Nat.pos_of_neZero n) (h.trans (by simp))
  exact this

theorem val_bvar [NeZero n] {h x B : ℝ} {w u f : ZMod n → ℝ} {i : ℕ} (hi : i < n) :
    val h x B w u f (bvar i) = bv x w (i : ZMod n) := by
  unfold bvar bv
  by_cases h0 : i = 0
  · subst h0; simp [val]
  · simp [h0, val, cast_ne_zero hi h0]

theorem cast_sub3 (c z z' : ℕ) (hz : z < n) (hz' : z' < n) :
    (((c + n - z + n - z') % n : ℕ) : ZMod n) = (c : ZMod n) - z - z' := by
  rw [ZMod.natCast_mod]
  have h1 : z ≤ c + n := by omega
  have h2 : z' ≤ c + n - z + n := by omega
  rw [Nat.cast_sub h2, Nat.cast_add, Nat.cast_sub h1]
  push_cast
  rw [ZMod.natCast_self]
  ring

/-! ## Row soundness -/

theorem row_sound [NeZero n] {c k : ℕ} {As Zs : List ℕ} (hA : ∀ a ∈ As, a < n) (hZ : ∀ z ∈ Zs, z < n)
    {h x B : ℝ} {w u f : ZMod n → ℝ}
    (H : Hyp n (c : ZMod n) k (toFin n As) (toFin n Zs) h x B w u f) (d : Desc) (F : Form)
    (hF : rowForm n c k As Zs d = some F) : evalF (val h x B w u f) F ≤ 0 := by
  cases d with
  | bud i =>
    simp only [rowForm, budForm] at hF
    have b0 := H.b0; have b1 := H.b1; have b2 := H.b2; have b3 := H.b3
    have b4 := H.b4; have b5 := H.b5; have b6 := H.b6
    rcases i with _ | _ | _ | _ | _ | _ | _ | i <;> simp at hF <;> subst hF <;>
      simp [val] <;> push_cast <;> nlinarith
  | sub i j =>
    simp only [rowForm] at hF
    split_ifs at hF with hij
    cases hF
    simp only [evalF_cons, evalF_nil, val]
    have := H.sub (i : ZMod n) j
    rw [ZMod.natCast_mod]; push_cast
    linarith
  | ul z =>
    simp only [rowForm] at hF
    split_ifs at hF with hz
    cases hF
    simp only [evalF_cons, evalF_nil, val]
    have := H.ul (z : ZMod n) ((mem_toFin_iff hZ (hZ z hz)).2 hz)
    push_cast; linarith
  | ub z =>
    simp only [rowForm] at hF
    split_ifs at hF with hz
    cases hF
    simp only [evalF_cons, evalF_nil, val_bvar (hZ z hz)]
    have := H.ub (z : ZMod n) ((mem_toFin_iff hZ (hZ z hz)).2 hz)
    simp only [val]; push_cast; linarith
  | uz z z' =>
    simp only [rowForm] at hF
    split_ifs at hF with hz
    cases hF
    simp only [evalF_cons, evalF_nil, val]
    have := H.uz (z : ZMod n) ((mem_toFin_iff hZ (hZ z hz.1)).2 hz.1) (z' : ZMod n)
      ((mem_toFin_iff hZ (hZ z' hz.2)).2 hz.2)
    rw [cast_sub3 c z z' (hZ z hz.1) (hZ z' hz.2)]
    push_cast; linarith
  | ua z j =>
    simp only [rowForm] at hF
    split_ifs at hF with hz
    cases hF
    obtain ⟨hz1, hj, hn⟩ := hz
    simp only [evalF_cons, evalF_nil, val_bvar (hA j hj)]
    have hnot : (z : ZMod n) + j ∉ toFin n Zs := by
      intro hm
      have hlt : (z + j) % n < n := Nat.mod_lt _ (Nat.pos_of_neZero n)
      have : (((z + j) % n : ℕ) : ZMod n) ∈ toFin n Zs := by rw [ZMod.natCast_mod]; push_cast; exact hm
      exact hn ((mem_toFin_iff hZ hlt).1 this)
    have := H.ua (z : ZMod n) ((mem_toFin_iff hZ (hZ z hz1)).2 hz1) (j : ZMod n)
      ((mem_toFin_iff hA (hA j hj)).2 hj) hnot
    simp only [val]; push_cast; linarith
  | ba i =>
    simp only [rowForm] at hF
    split_ifs at hF with hi
    cases hF
    simp only [evalF_cons, evalF_nil, val]
    have := H.ba (i : ZMod n) ((mem_toFin_iff hA (hA i hi.1)).2 hi.1) (cast_ne_zero (hA i hi.1) hi.2)
    push_cast; linarith
  | bo i =>
    simp only [rowForm] at hF
    split_ifs at hF with hi
    cases hF
    obtain ⟨hin, hnA, h0⟩ := hi
    simp only [evalF_cons, evalF_nil, val]
    have := H.bo (i : ZMod n) (fun hm => hnA ((mem_toFin_iff hA hin).1 hm)) (cast_ne_zero hin h0)
    push_cast; linarith
  | f1 i =>
    simp only [rowForm] at hF
    split_ifs at hF with hi
    cases hF
    simp only [evalF_cons, evalF_nil, val_bvar (hA i hi)]
    have := H.f1 (i : ZMod n) ((mem_toFin_iff hA (hA i hi)).2 hi)
    simp only [val]; push_cast; linarith
  | f2 i =>
    simp only [rowForm] at hF
    split_ifs at hF with hi
    cases hF
    simp only [evalF_cons, evalF_nil, val_bvar (hA i hi)]
    have := H.f2 (i : ZMod n) ((mem_toFin_iff hA (hA i hi)).2 hi)
    have hu : val h x B w u f (uvar' Zs i) = if (i : ZMod n) ∈ toFin n Zs then u i else 1 := by
      unfold uvar'
      by_cases hz : i ∈ Zs
      · simp [hz, val, (mem_toFin_iff hZ (hA i hi)).2 hz]
      · have : (i : ZMod n) ∉ toFin n Zs := fun hm => hz ((mem_toFin_iff hZ (hA i hi)).1 hm)
        simp [hz, val, this]
    rw [hu]; simp only [val]; push_cast; linarith
  | f3 i j z l =>
    simp only [rowForm] at hF
    split_ifs at hF with hi
    cases hF
    obtain ⟨hi, hj, hz, hl, hlA, hc⟩ := hi
    simp only [evalF_cons, evalF_nil, val]
    have hsum : (i : ZMod n) + j + z + (l.map fun a : ℕ => (a : ZMod n)).sum = c := by
      have := congrArg (fun m : ℕ => (m : ZMod n)) hc
      simp only [ZMod.natCast_mod] at this
      push_cast at this
      rw [← this]
    have := H.f3 (i : ZMod n) ((mem_toFin_iff hA (hA i hi)).2 hi) (j : ZMod n)
      ((mem_toFin_iff hA (hA j hj)).2 hj) (z : ZMod n) ((mem_toFin_iff hZ (hZ z hz)).2 hz)
      (l.map fun a : ℕ => (a : ZMod n)) (by simpa using hl)
      (by
        intro a ha
        rw [List.mem_map] at ha
        obtain ⟨b, hb, rfl⟩ := ha
        exact (mem_toFin_iff hA (hA b (hlA b hb))).2 (hlA b hb)) hsum
    push_cast; linarith


theorem scaled_sound [NeZero n] {c k : ℕ} {As Zs : List ℕ} (hA : ∀ a ∈ As, a < n) (hZ : ∀ z ∈ Zs, z < n)
    {h x B : ℝ} {w u f : ZMod n → ℝ}
    (H : Hyp n (c : ZMod n) k (toFin n As) (toFin n Zs) h x B w u f) (R : List (ℕ × Desc)) (F : Form)
    (hF : R.foldr (fun r acc => match rowForm n c k As Zs r.2, acc with
      | some F, some G => some (Form.smul (r.1 : ℤ) F ++ G)
      | _, _ => none) (some []) = some F) : evalF (val h x B w u f) F ≤ 0 := by
  induction R generalizing F with
  | nil => simp at hF; subst hF; simp
  | cons r R ih =>
    simp only [List.foldr_cons] at hF
    split at hF
    · rename_i F1 G hr hG
      cases hF
      rw [evalF_append, evalF_smul]
      have h1 := row_sound hA hZ H r.2 F1 hr
      have h2 := ih G hG
      have h3 : (0 : ℝ) ≤ ((r.1 : ℤ) : ℝ) := by exact_mod_cast Int.natCast_nonneg _
      nlinarith
    · cases hF

theorem val_nonneg {h x B : ℝ} {w u f : ZMod n → ℝ} (H0 : 0 ≤ h) (H1 : 0 ≤ x) (H2 : 0 ≤ B)
    (Hw : ∀ i, 0 ≤ w i) (Hu : ∀ i, 0 ≤ u i) (Hf : ∀ i, 0 ≤ f i) (v : Var) : 0 ≤ val h x B w u f v := by
  cases v <;> simp [val, *]

theorem evalF_goal [NeZero n] {As : List ℕ} (hA : ∀ a ∈ As, a < n) (hnd : As.Nodup)
    {h x B : ℝ} {w u f : ZMod n → ℝ} :
    evalF (val h x B w u f) (goalForm n As) = (∑ i ∈ toFin n As, f i) - n * B := by
  have hnd' : (As.map fun i : ℕ => (i : ZMod n)).Nodup := by
    refine hnd.map_on ?_
    intro a ha b hb he
    exact cast_inj (hA a ha) (hA b hb) he
  have hsum : (∑ i ∈ toFin n As, f i) = (As.map fun i : ℕ => f (i : ZMod n)).sum := by
    unfold toFin
    rw [List.sum_toFinset _ hnd', List.map_map]
    rfl
  rw [hsum]
  unfold goalForm
  rw [evalF_append]
  have : evalF (val h x B w u f) (As.map fun i => ((1 : ℤ), Var.f i)) =
      (As.map fun i : ℕ => f (i : ZMod n)).sum := by
    clear hA hnd hnd' hsum
    induction As with
    | nil => simp
    | cons a As ih => simp [ih, val]
  rw [this]
  simp [val]
  ring

/-- **Soundness of one certificate.** -/
theorem checkEntry_sound [NeZero n] {c : ℕ} {E : Entry} (hE : checkEntry n c E = true)
    {h x B : ℝ} {w u f : ZMod n → ℝ}
    (H : Hyp n (c : ZMod n) E.k (toFin n E.A) (toFin n E.Z) h x B w u f) :
    (∑ i ∈ toFin n E.A, f i) ≤ n * B := by
  unfold checkEntry at hE
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.nodup_iff_count_le_one] at hE
  obtain ⟨⟨⟨⟨hD, hnd⟩, hA⟩, hZ⟩, hrest⟩ := hE
  split at hrest
  · cases hrest
  · rename_i F hF
    rw [List.all_eq_true] at hrest
    have hnd' : E.A.Nodup := by
      rw [List.nodup_iff_count_le_one]; simpa using hnd
    have h1 := scaled_sound hA hZ H E.rows F hF
    have h2 := evalF_nonneg (val h x B w u f) (val_nonneg H.h_nn H.x_nn H.B_nn H.w_nn H.u_nn H.f_nn) _
      (fun t ht => by simpa using hrest t ht)
    rw [evalF_combine, evalF_append, evalF_smul, evalF_goal hA hnd'] at h2
    have hD' : (0 : ℝ) < ((E.D : ℤ) : ℝ) := by exact_mod_cast hD
    push_cast at h2 hD'
    nlinarith

end Shortcut.W8LOW.W8
end

-- Shortcut.W8LOW.W8.Search
section
/-! # W8LOW: completeness of the Lemma 8.157 enumeration, unit transport, and the group theorem -/

set_option autoImplicit false

namespace Shortcut.W8LOW.W8

open Finset

/-! ## The generic search -/

theorem search_sound (allowed : ℕ → List St) (prune : List St → Bool) (leaf : List St → Bool) :
    ∀ (m : ℕ) (p e : List St), search allowed prune leaf m p = true → e.length = m →
      (∀ i (hi : i < e.length), e[i] ∈ allowed (p.length + i)) →
      (∀ j, 1 ≤ j → j ≤ m → prune (p ++ e.take j) = false) → leaf (p ++ e) = true := by
  intro m
  induction m with
  | zero =>
    intro p e hs he _ _
    rw [List.length_eq_zero_iff] at he
    subst he
    simpa [search] using hs
  | succ m ih =>
    intro p e hs he hal hpr
    obtain ⟨s, e', rfl⟩ : ∃ s e', e = s :: e' := by
      cases e with
      | nil => simp at he
      | cons s e' => exact ⟨s, e', rfl⟩
    simp only [List.length_cons, Nat.add_right_cancel_iff] at he
    simp only [search, List.all_eq_true] at hs
    have hs0 := hal 0 (by simp)
    simp only [List.getElem_cons_zero, Nat.add_zero] at hs0
    have h1 := hs s hs0
    have hp1 := hpr 1 le_rfl (by omega)
    simp only [List.take_succ_cons, List.take_zero] at hp1
    rw [hp1, Bool.false_or] at h1
    have := ih (p ++ [s]) e' h1 he (by
      intro i hi
      have := hal (i + 1) (by simp; omega)
      simpa [Nat.add_assoc, Nat.add_comm 1 i] using this) (by
      intro j hj1 hjm
      have := hpr (j + 1) (by omega) (by omega)
      simpa using this)
    simpa using this

/-! ## Unit transport -/

theorem bv_comp {n : ℕ} (x : ℝ) (w : ZMod n → ℝ) (e : ZMod n ≃+ ZMod n) (y : ZMod n) :
    bv x (w ∘ e.symm) y = bv x w (e.symm y) := by
  unfold bv
  simp only [Function.comp_apply]
  congr 1
  apply propext
  constructor
  · intro h; rw [h, map_zero]
  · intro h; simpa using congrArg e h

theorem hyp_map {n : ℕ} {c : ZMod n} {k : ℕ} {A Z : Finset (ZMod n)} {h x B : ℝ} {w u f : ZMod n → ℝ}
    (H : Hyp n c k A Z h x B w u f) (e : ZMod n ≃+ ZMod n) (hc : e c = c) :
    Hyp n c k (A.map e.toEquiv.toEmbedding) (Z.map e.toEquiv.toEmbedding) h x B
      (w ∘ e.symm) (u ∘ e.symm) (f ∘ e.symm) := by
  have hc' : e.symm c = c := by rw [AddEquiv.symm_apply_eq]; exact hc.symm
  have memA : ∀ y, y ∈ A.map e.toEquiv.toEmbedding ↔ e.symm y ∈ A := fun y => by
    rw [Finset.mem_map_equiv]; rfl
  have memZ : ∀ y, y ∈ Z.map e.toEquiv.toEmbedding ↔ e.symm y ∈ Z := fun y => by
    rw [Finset.mem_map_equiv]; rfl
  refine ⟨H.h_nn, H.x_nn, H.B_nn, fun i => H.w_nn _, fun i => H.u_nn _, fun i => H.f_nn _, ?_,
    H.b0, H.b1, H.b2, H.b3, H.b4, H.b5, H.b6, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [H.w0]
  · intro i j; simp only [Function.comp_apply, map_add]; exact H.sub _ _
  · intro z hz; exact H.ul _ ((memZ z).1 hz)
  · intro z hz; rw [bv_comp]; exact H.ub _ ((memZ z).1 hz)
  · intro z hz z' hz'
    have := H.uz _ ((memZ z).1 hz) _ ((memZ z').1 hz')
    simp only [Function.comp_apply, map_sub, hc']; exact this
  · intro z hz j hj hn
    rw [bv_comp]
    refine H.ua _ ((memZ z).1 hz) _ ((memA j).1 hj) ?_
    intro hm; apply hn; rw [memZ]; simpa using hm
  · intro i hi h0
    exact H.ba _ ((memA i).1 hi) (by simpa using h0)
  · intro i hi h0
    exact H.bo _ (fun hm => hi ((memA i).2 hm)) (by simpa using h0)
  · intro i hi; rw [bv_comp]; exact H.f1 _ ((memA i).1 hi)
  · intro i hi
    rw [bv_comp]
    have := H.f2 _ ((memA i).1 hi)
    simp only [Function.comp_apply, memZ]; exact this
  · intro i hi j hj z hz l hl hlA hsum
    have := H.f3 _ ((memA i).1 hi) _ ((memA j).1 hj) _ ((memZ z).1 hz) (l.map e.symm) (by simpa using hl)
      (by
        intro a ha
        rw [List.mem_map] at ha
        obtain ⟨b, hb, rfl⟩ := ha
        exact (memA b).1 (hlA b hb))
      (by
        have := congrArg e.symm hsum
        rw [hc'] at this
        rw [← this]
        simp only [map_add]
        congr 1
        exact (map_list_sum e.symm l).symm)
    simpa using this

/-- multiplication by a unit as an additive automorphism -/
def mulAut {n : ℕ} (U : (ZMod n)ˣ) : ZMod n ≃+ ZMod n where
  toFun x := (U : ZMod n) * x
  invFun x := ((U⁻¹ : (ZMod n)ˣ) : ZMod n) * x
  left_inv x := by simp [← mul_assoc]
  right_inv x := by simp [← mul_assoc]
  map_add' x y := mul_add _ _ _

/-! ## Decoding -/

variable {n : ℕ}

theorem mem_idxsGo (P : St → Bool) (p : List St) (i j : ℕ) :
    j ∈ idxsGo P p i ↔ i ≤ j ∧ ∃ h : j - i < p.length, P p[j - i] = true := by
  induction p generalizing i with
  | nil => simp [idxsGo]
  | cons s p ih =>
    unfold idxsGo
    have key : (i ≤ j ∧ ∃ h : j - i < (s :: p).length, P (s :: p)[j - i] = true) ↔
        (j = i ∧ P s = true) ∨ (i + 1 ≤ j ∧ ∃ h : j - (i + 1) < p.length, P p[j - (i + 1)] = true) := by
      constructor
      · rintro ⟨hij, hl, hP⟩
        rcases Nat.eq_or_lt_of_le hij with rfl | hlt
        · left; simpa using hP
        · right
          refine ⟨hlt, by simp at hl; omega, ?_⟩
          have : j - i = (j - (i + 1)) + 1 := by omega
          simpa [this] using hP
      · rintro (⟨rfl, hP⟩ | ⟨hij, hl, hP⟩)
        · exact ⟨le_rfl, by simp, by simpa using hP⟩
        · refine ⟨by omega, by simp; omega, ?_⟩
          have : j - i = (j - (i + 1)) + 1 := by omega
          simpa [this] using hP
    rw [key]
    split_ifs with hs
    · rw [List.mem_cons, ih]
      constructor
      · rintro (rfl | h); · left; exact ⟨rfl, hs⟩
        · right; exact h
      · rintro (⟨rfl, _⟩ | h); · left; rfl
        · right; exact h
    · rw [ih]
      constructor
      · intro h; right; exact h
      · rintro (⟨rfl, h⟩ | h); · exact absurd h hs
        · exact h

theorem mem_idxs (P : St → Bool) (p : List St) (i : ℕ) :
    i ∈ idxs P p ↔ ∃ h : i < p.length, P p[i] = true := by
  unfold idxs
  rw [mem_idxsGo]
  simp

theorem idxs_lt (P : St → Bool) (p : List St) : ∀ i ∈ idxs P p, i < p.length := by
  intro i hi
  obtain ⟨h, _⟩ := (mem_idxs P p i).1 hi
  exact h

theorem idxsGo_nodup (P : St → Bool) (p : List St) (i : ℕ) : (idxsGo P p i).Nodup := by
  induction p generalizing i with
  | nil => simp [idxsGo]
  | cons s p ih =>
    unfold idxsGo
    split_ifs
    · refine List.nodup_cons.2 ⟨?_, ih _⟩
      intro hm
      have := ((mem_idxsGo P p (i + 1) i).1 hm).1
      omega
    · exact ih _

theorem idxs_nodup (P : St → Bool) (p : List St) : (idxs P p).Nodup := idxsGo_nodup P p 0

theorem idxs_take (P : St → Bool) (p : List St) (j : ℕ) : ∀ i ∈ idxs P (p.take j), i ∈ idxs P p := by
  intro i hi
  obtain ⟨h, hP⟩ := (mem_idxs P _ i).1 hi
  rw [mem_idxs]
  have h' : i < p.length := by simp at h; omega
  refine ⟨h', ?_⟩
  simpa [List.getElem_take] using hP

/-- the state of a class -/
def stOf (A Z : Finset (ZMod n)) (i : ℕ) : St :=
  if (i : ZMod n) ∈ Z then .inZ else if (i : ZMod n) ∈ A then .inA else .out

def path (n : ℕ) (A Z : Finset (ZMod n)) : List St := (List.range n).map (stOf A Z)

theorem path_length (A Z : Finset (ZMod n)) : (path n A Z).length = n := by simp [path]

theorem path_get (A Z : Finset (ZMod n)) (i : ℕ) (hi : i < (path n A Z).length) :
    (path n A Z)[i] = stOf A Z i := by
  simp [path]

theorem toFin_idxs_in [NeZero n] {A Z : Finset (ZMod n)} (hZA : Z ⊆ A) :
    toFin n (idxs isIn (path n A Z)) = A := by
  ext x
  unfold toFin
  rw [List.mem_toFinset, List.mem_map]
  constructor
  · rintro ⟨i, hi, rfl⟩
    obtain ⟨hlt, hP⟩ := (mem_idxs _ _ i).1 hi
    rw [path_get] at hP
    unfold stOf isIn at hP
    split_ifs at hP with h1 h2
    · exact hZA h1
    · exact h2
    · simp at hP
  · intro hx
    refine ⟨x.val, ?_, ZMod.natCast_zmod_val x⟩
    rw [mem_idxs]
    refine ⟨by rw [path_length]; exact ZMod.val_lt x, ?_⟩
    rw [path_get]
    unfold stOf isIn
    simp only [ZMod.natCast_zmod_val]
    split_ifs <;> simp

theorem toFin_idxs_Z [NeZero n] {A Z : Finset (ZMod n)} :
    toFin n (idxs isZ (path n A Z)) = Z := by
  ext x
  unfold toFin
  rw [List.mem_toFinset, List.mem_map]
  constructor
  · rintro ⟨i, hi, rfl⟩
    obtain ⟨hlt, hP⟩ := (mem_idxs _ _ i).1 hi
    rw [path_get] at hP
    unfold stOf isZ at hP
    split_ifs at hP with h1 h2
    · exact h1
    · simp at hP
    · simp at hP
  · intro hx
    refine ⟨x.val, ?_, ZMod.natCast_zmod_val x⟩
    rw [mem_idxs]
    refine ⟨by rw [path_length]; exact ZMod.val_lt x, ?_⟩
    rw [path_get]
    unfold stOf isZ
    simp [hx]

/-! ## Table -/

theorem mkTable_sound (L : List Entry) (P : Entry → Prop) (hP : ∀ E ∈ L, P E)
    (key : ℕ × List ℕ × List ℕ) (E : Entry) (h : (mkTable L).get? key = some E) : P E := by
  have gen : ∀ (L' : List Entry) (m : Table), (∀ E ∈ L', P E) →
      (∀ k E, m.get? k = some E → P E) → ∀ k E, (L'.foldl (fun m E => m.insert (E.k, E.A, E.Z) E) m).get? k
        = some E → P E := by
    intro L'
    induction L' with
    | nil => intro m _ hm; simpa using hm
    | cons E0 L' ih =>
      intro m hL hm
      simp only [List.foldl_cons]
      apply ih _ (fun E hE => hL E (by simp [hE]))
      intro k E hk
      rw [Std.HashMap.get?_insert] at hk
      split_ifs at hk
      · cases hk; exact hL E0 (by simp)
      · exact hm k E hk
  exact gen L {} hP (fun k E hk => by simp at hk) key E h

end Shortcut.W8LOW.W8
end

-- Shortcut.W8LOW.W8.Group
section
/-! # W8LOW: the group theorem of the Lemma 8.157 check

`checkGroup_sound`: if `checkGroup n c L = true`, then for every admissible `(A,Z)` of `ℤ/n` (target `c`,
`k ∈ {4,5}`) the semantic rows `Hyp` force `∑_{i∈A} f_i ≤ nB`. -/

set_option autoImplicit false

namespace Shortcut.W8LOW.W8

open Finset

variable {n : ℕ}

/-! ## The three least elements of `Z` -/

section Least

variable [NeZero n] (Z : Finset (ZMod n)) (hZ : 3 ≤ Z.card)

def Zv : Finset ℕ := Z.image ZMod.val

theorem mem_Zv_lt {i : ℕ} (hi : i ∈ Zv Z) : i < n := by
  unfold Zv at hi
  rw [Finset.mem_image] at hi
  obtain ⟨x, _, rfl⟩ := hi
  exact ZMod.val_lt x

theorem cast_mem_of_Zv {i : ℕ} (hi : i ∈ Zv Z) : (i : ZMod n) ∈ Z := by
  unfold Zv at hi
  rw [Finset.mem_image] at hi
  obtain ⟨x, hx, rfl⟩ := hi
  simpa using hx

omit [NeZero n] in
theorem Zv_of_cast {i : ℕ} (hi : i < n) (h : (i : ZMod n) ∈ Z) : i ∈ Zv Z := by
  unfold Zv
  rw [Finset.mem_image]
  exact ⟨_, h, by rw [ZMod.val_natCast, Nat.mod_eq_of_lt hi]⟩

include hZ

theorem Zv_card : 3 ≤ (Zv Z).card := by
  unfold Zv
  rwa [Finset.card_image_of_injective _ (ZMod.val_injective n)]

theorem Zv_ne : (Zv Z).Nonempty := Finset.card_pos.1 (by have := Zv_card Z hZ; omega)
def z1 : ℕ := (Zv Z).min' (Zv_ne Z hZ)
theorem z1_mem : z1 Z hZ ∈ Zv Z := Finset.min'_mem _ _
theorem Zv1_ne : ((Zv Z).erase (z1 Z hZ)).Nonempty := by
  apply Finset.card_pos.1
  rw [Finset.card_erase_of_mem (z1_mem Z hZ)]
  have := Zv_card Z hZ; omega
def z2 : ℕ := ((Zv Z).erase (z1 Z hZ)).min' (Zv1_ne Z hZ)
theorem z2_mem' : z2 Z hZ ∈ (Zv Z).erase (z1 Z hZ) := Finset.min'_mem _ _
theorem Zv2_ne : (((Zv Z).erase (z1 Z hZ)).erase (z2 Z hZ)).Nonempty := by
  apply Finset.card_pos.1
  rw [Finset.card_erase_of_mem (z2_mem' Z hZ), Finset.card_erase_of_mem (z1_mem Z hZ)]
  have := Zv_card Z hZ; omega
def z3 : ℕ := (((Zv Z).erase (z1 Z hZ)).erase (z2 Z hZ)).min' (Zv2_ne Z hZ)

theorem z3_mem' : z3 Z hZ ∈ ((Zv Z).erase (z1 Z hZ)).erase (z2 Z hZ) := Finset.min'_mem _ _

theorem z12 : z1 Z hZ < z2 Z hZ := by
  have h := z2_mem' Z hZ
  rw [Finset.mem_erase] at h
  exact lt_of_le_of_ne (Finset.min'_le _ _ h.2) (Ne.symm h.1)

theorem z23 : z2 Z hZ < z3 Z hZ := by
  have h := z3_mem' Z hZ
  rw [Finset.mem_erase] at h
  exact lt_of_le_of_ne (Finset.min'_le _ _ h.2) (Ne.symm h.1)

/-- below `z3`, only `z1, z2` lie in `Z` -/
theorem below_z3 {i : ℕ} (hi : i < z3 Z hZ) (hin : i < n) (h : (i : ZMod n) ∈ Z) :
    i = z1 Z hZ ∨ i = z2 Z hZ := by
  by_contra hne
  push Not at hne
  have hm : i ∈ ((Zv Z).erase (z1 Z hZ)).erase (z2 Z hZ) := by
    rw [Finset.mem_erase, Finset.mem_erase]
    exact ⟨hne.2, hne.1, Zv_of_cast Z hin h⟩
  have := Finset.min'_le _ _ hm
  exact absurd hi (not_lt.2 this)

end Least

/-! ## gcd -/

theorem gcdList_dvd (n : ℕ) (A : List ℕ) : gcdList n A ∣ n ∧ ∀ a ∈ A, gcdList n A ∣ a := by
  unfold gcdList
  suffices ∀ (m : ℕ) (A : List ℕ), A.foldl Nat.gcd m ∣ m ∧ ∀ a ∈ A, A.foldl Nat.gcd m ∣ a by
    exact this n A
  intro m A
  induction A generalizing m with
  | nil => simp
  | cons b A ih =>
    simp only [List.foldl_cons, List.mem_cons, forall_eq_or_imp]
    obtain ⟨h1, h2⟩ := ih (Nat.gcd m b)
    exact ⟨h1.trans (Nat.gcd_dvd_left _ _), h1.trans (Nat.gcd_dvd_right _ _), h2⟩

/-! ## The group theorem -/

theorem cast_mapSort [NeZero n] (u : ℕ) (L : List ℕ) :
    toFin n (mapSort n u L) = (toFin n L).image fun x => (u : ZMod n) * x := by
  unfold toFin mapSort
  ext x
  rw [List.mem_toFinset, Finset.mem_image]
  have hp := (List.mergeSort_perm (L.map fun a => (u * a) % n) (fun a b => decide (a ≤ b)))
  rw [(hp.map _).mem_iff]
  simp only [List.map_map, List.mem_map, Function.comp_apply, List.mem_toFinset]
  constructor
  · rintro ⟨a, ha, rfl⟩
    exact ⟨a, ⟨a, ha, rfl⟩, by rw [ZMod.natCast_mod]; push_cast; ring⟩
  · rintro ⟨y, ⟨a, ha, rfl⟩, rfl⟩
    exact ⟨a, ha, by rw [ZMod.natCast_mod]; push_cast; ring⟩

/-- **The group theorem.** -/
theorem checkGroup_sound [NeZero n] (c : ℕ) (L : List Entry) (hL : checkGroup n c L = true)
    (k : ℕ) (hk : k = 4 ∨ k = 5) (A Z : Finset (ZMod n)) (h0 : (0 : ZMod n) ∈ A) (hZA : Z ⊆ A)
    (hZ3 : 3 ≤ Z.card) (hgen : ∀ g : ℕ, 1 < g → g ∣ n → ∃ a ∈ A, ¬ g ∣ a.val)
    (hcard : 2 * n / (k + 3) ≤ A.card)
    (havoid : ∀ z ∈ Z, ∀ z' ∈ Z, ∀ l : List (ZMod n), l.length + 2 = k → (∀ a ∈ l, a ∈ A) →
      z + z' + l.sum ≠ (c : ZMod n))
    {h x B : ℝ} {w u f : ZMod n → ℝ} (H : Hyp n (c : ZMod n) k A Z h x B w u f) :
    (∑ i ∈ A, f i) ≤ n * B := by
  have hn : 0 < n := Nat.pos_of_neZero n
  unfold checkGroup at hL
  simp only [Bool.and_eq_true, List.all_eq_true] at hL
  obtain ⟨hent, hsearch⟩ := hL
  set T := mkTable L with hT
  set t : ℕ × ℕ × ℕ := (z1 Z hZ3, z2 Z hZ3, z3 Z hZ3) with ht
  have hz3n : z3 Z hZ3 < n := mem_Zv_lt Z (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase (z3_mem' Z hZ3)))
  have h12 := z12 Z hZ3
  have h23 := z23 Z hZ3
  have htm : t ∈ triples n := by
    unfold triples
    simp only [List.mem_flatMap, List.mem_range, List.mem_filterMap]
    exact ⟨z1 Z hZ3, by omega, z2 Z hZ3, by omega, z3 Z hZ3, hz3n, by simp [ht, h12, h23]⟩
  have hs := hsearch t htm
  -- membership facts for the triple
  have hz1Z : ((z1 Z hZ3 : ℕ) : ZMod n) ∈ Z := cast_mem_of_Zv Z (z1_mem Z hZ3)
  have hz2Z : ((z2 Z hZ3 : ℕ) : ZMod n) ∈ Z :=
    cast_mem_of_Zv Z (Finset.mem_of_mem_erase (z2_mem' Z hZ3))
  have hz3Z : ((z3 Z hZ3 : ℕ) : ZMod n) ∈ Z :=
    cast_mem_of_Zv Z (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase (z3_mem' Z hZ3)))
  -- prefix sets are inside A, Z
  have hpZ : ∀ j, ∀ y ∈ pZ t ((path n A Z).take j), (y : ZMod n) ∈ Z := by
    intro j y hy
    unfold pZ triple at hy
    simp only [List.cons_append, List.nil_append, List.mem_cons] at hy
    rcases hy with rfl | rfl | rfl | hy
    · exact hz1Z
    · exact hz2Z
    · exact hz3Z
    · have hy' := idxs_take _ _ _ y hy
      obtain ⟨hlt, hP⟩ := (mem_idxs _ _ y).1 hy'
      rw [path_get] at hP
      unfold stOf isZ at hP
      split_ifs at hP with h1 <;> simp_all
  have hpA : ∀ j, ∀ y ∈ pA t ((path n A Z).take j), (y : ZMod n) ∈ A := by
    intro j y hy
    unfold pA at hy
    rw [List.cons_append, List.mem_cons, List.mem_append] at hy
    rcases hy with rfl | hy | hy
    · simpa using h0
    · exact hZA (hpZ j y (by unfold pZ; exact List.mem_append_left _ hy))
    · have hy' := idxs_take _ _ _ y hy
      obtain ⟨hlt, hP⟩ := (mem_idxs _ _ y).1 hy'
      rw [path_get] at hP
      unfold stOf isIn at hP
      split_ifs at hP with h1 h2
      · exact hZA h1
      · exact h2
      · simp at hP
  -- the violation contradicts avoidance
  have hviol : ∀ z a z' a' : ℕ, (z : ZMod n) ∈ Z → (a : ZMod n) ∈ A → (z' : ZMod n) ∈ Z →
      (a' : ZMod n) ∈ A → (z + a + z' + a') % n = c % n → False := by
    intro z a z' a' hz ha hz' ha' he
    have he' : ((z + a + z' + a' : ℕ) : ZMod n) = (c : ZMod n) := by
      rw [← ZMod.natCast_mod, he, ZMod.natCast_mod]
    push_cast at he'
    rcases hk with rfl | rfl
    · exact havoid _ hz _ hz' [(a : ZMod n), a'] rfl (by simp [ha, ha']) (by simp; rw [← he']; ring)
    · exact havoid _ hz _ hz' [(a : ZMod n), a', 0] rfl (by simp [ha, ha', h0])
        (by simp; rw [← he']; ring)
  have hleaf := search_sound (allowed t) (prune n c t) (leaf T n c) n [] (path n A Z) hs
    (path_length A Z) (by
      intro i hi
      rw [path_get]
      have hin : i < n := by rwa [path_length] at hi
      simp only [List.length_nil, Nat.zero_add]
      unfold allowed stOf
      simp only [ht]
      by_cases hT3 : i = z1 Z hZ3 ∨ i = z2 Z hZ3 ∨ i = z3 Z hZ3
      · rw [if_pos hT3]
        rcases hT3 with rfl | rfl | rfl
        · simp [hz1Z]
        · simp [hz2Z]
        · simp [hz3Z]
      · rw [if_neg hT3]
        have hnZ : i < z3 Z hZ3 → (i : ZMod n) ∉ Z := fun hlt hm => by
          rcases below_z3 Z hZ3 hlt hin hm with h | h <;> exact hT3 (by simp [h])
        by_cases hi0 : i = 0
        · rw [if_pos hi0]
          subst hi0
          have : ((0 : ℕ) : ZMod n) ∉ Z := hnZ (by omega)
          simp only [Nat.cast_zero] at this ⊢
          simp [this, h0]
        · rw [if_neg hi0]
          by_cases hlt : i < z3 Z hZ3
          · rw [if_pos hlt, if_neg (hnZ hlt)]
            split_ifs <;> simp
          · rw [if_neg hlt]
            split_ifs <;> simp)
    (by
      intro j _ _
      simp only [List.nil_append]
      unfold prune
      split
      · rfl
      · rename_i z a z' a' _
        simp only [decide_eq_false_iff_not]
        rintro ⟨hz, ha, hz', ha', he⟩
        exact hviol z a z' a' (hpZ j z hz) (hpA j a ha) (hpZ j z' hz') (hpA j a' ha') he)
  simp only [List.nil_append] at hleaf
  -- decode the leaf
  set As := idxs isIn (path n A Z) with hAs
  set Zs := idxs isZ (path n A Z) with hZs
  have hAfin : toFin n As = A := toFin_idxs_in hZA
  have hZfin : toFin n Zs = Z := toFin_idxs_Z
  have hAlt : ∀ a ∈ As, a < n := fun a ha => by
    have := idxs_lt _ _ a ha; rwa [path_length] at this
  have hZlt : ∀ a ∈ Zs, a < n := fun a ha => by
    have := idxs_lt _ _ a ha; rwa [path_length] at this
  have hAnd : As.Nodup := idxs_nodup _ _
  have hAcard : As.length = A.card := by
    rw [← hAfin]
    unfold toFin
    rw [List.toFinset_card_of_nodup]
    · simp
    · refine hAnd.map_on ?_
      intro a ha b hb he
      exact cast_inj (hAlt a ha) (hAlt b hb) he
  have hmemA : ∀ a : ℕ, a < n → ((a : ZMod n) ∈ A ↔ a ∈ As) := fun a ha => by
    rw [← hAfin]; exact mem_toFin_iff hAlt ha
  have hmemZ : ∀ a : ℕ, a < n → ((a : ZMod n) ∈ Z ↔ a ∈ Zs) := fun a ha => by
    rw [← hZfin]; exact mem_toFin_iff hZlt ha
  have hcond : condOK n c k As Zs = true := by
    unfold condOK
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, Bool.not_eq_true']
    refine ⟨⟨by rw [hAcard]; exact hcard, ?_⟩, ?_⟩
    · by_contra hg
      obtain ⟨hgn, hgA⟩ := gcdList_dvd n As
      have hg0 : gcdList n As ≠ 0 := fun h0' => by
        rw [h0'] at hgn; exact (Nat.pos_iff_ne_zero.1 hn) (Nat.eq_zero_of_zero_dvd hgn)
      obtain ⟨a, ha, hna⟩ := hgen (gcdList n As) (by omega) hgn
      exact hna (hgA _ ((hmemA _ (ZMod.val_lt a)).1 (by simpa using ha)))
    · rw [Bool.and_eq_false_iff]
      by_cases hk5 : k = 5
      · right
        unfold viol5
        split
        · rfl
        · rename_i z z' a1 a2 a3 _
          simp only [decide_eq_false_iff_not]
          rintro ⟨hz, hz', h1, h2, h3, he⟩
          have he' : ((z + z' + a1 + a2 + a3 : ℕ) : ZMod n) = (c : ZMod n) := by
            rw [← ZMod.natCast_mod, he, ZMod.natCast_mod]
          push_cast at he'
          refine havoid (z : ZMod n) ((hmemZ z (hZlt z hz)).2 hz) (z' : ZMod n)
            ((hmemZ z' (hZlt z' hz')).2 hz') [(a1 : ZMod n), a2, a3] (by simp [hk5]) ?_ (by simp; rw [← he']; ring)
          intro y hy
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
          rcases hy with rfl | rfl | rfl
          · exact (hmemA _ (hAlt _ h1)).2 h1
          · exact (hmemA _ (hAlt _ h2)).2 h2
          · exact (hmemA _ (hAlt _ h3)).2 h3
      · left; simpa using hk5
  have hcov : covered T n c k As Zs = true := by
    unfold leaf at hleaf
    rw [List.all_eq_true] at hleaf
    have := hleaf k (by rcases hk with rfl | rfl <;> simp)
    rw [hcond] at this
    simpa using this
  unfold covered at hcov
  rw [List.any_eq_true] at hcov
  obtain ⟨v, hv, hget⟩ := hcov
  split at hget
  · cases hget
  · rename_i E hE
    simp only [Bool.and_eq_true, beq_iff_eq] at hget
    obtain ⟨⟨hEk, hEA⟩, hEZ⟩ := hget
    have hchk : checkEntry n c E = true := mkTable_sound L (fun E => checkEntry n c E = true) hent _ E hE
    -- the unit
    unfold unitsFix at hv
    rw [List.mem_filter] at hv
    simp only [Bool.and_eq_true, beq_iff_eq] at hv
    obtain ⟨_, hcop, hvc⟩ := hv
    let U : (ZMod n)ˣ := ZMod.unitOfCoprime v hcop
    let e := mulAut U
    have he : ∀ y, e y = (v : ZMod n) * y := fun y => rfl
    have hec : e (c : ZMod n) = c := by
      rw [he]
      have := congrArg (fun m : ℕ => (m : ZMod n)) hvc
      simp only [ZMod.natCast_mod] at this
      push_cast at this
      exact this
    have H' := hyp_map H e hec
    have himA : toFin n E.A = A.map e.toEquiv.toEmbedding := by
      rw [hEA, cast_mapSort, hAfin, Finset.map_eq_image]; rfl
    have himZ : toFin n E.Z = Z.map e.toEquiv.toEmbedding := by
      rw [hEZ, cast_mapSort, hZfin, Finset.map_eq_image]; rfl
    rw [← himA, ← himZ, ← hEk] at H'
    have := checkEntry_sound hchk H'
    rw [himA, Finset.sum_map] at this
    simpa using this

end Shortcut.W8LOW.W8
end
