module
public import Mathlib.Tactic.NormNum.Parity
public import Mathlib.Tactic.NormNum.Prime
public import Mathlib.Tactic.NormNum.IsCoprime
public import Mathlib.Tactic.NormNum.GCD
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Data.Fin.Tuple.Sort
-- W8T: verbatim copy of CoreJia/Shortcut/G62/PartG/Poly.lean (only the namespace/module prefix renamed to
-- Shortcut.W8T.PG), so that W8T does not depend on G62 modules of the removal list.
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
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.List.GetD
public import Mathlib.Algebra.Order.Archimedean.Real.Hom
public import Mathlib.Analysis.RCLike.Lemmas
public import Mathlib.Algebra.Order.Star.Real

@[expose] public section


/-! # Part G: elementary polytope facts (affine forms with integer coefficients on `ℝ^q`).

A form `g : Array ℤ` is the affine function `y ↦ g₀ + Σ_k g_{k+1} y_k`. `IsVert cons y` is the
algebraic vertex notion: `y` satisfies every form, and no nonzero direction is annihilated by the
linear parts of all forms tight at `y`. -/

set_option autoImplicit false
noncomputable section
open Finset

namespace Shortcut.W8T.PG.Poly

variable {q : ℕ}

def ev (g : Array ℤ) (y : Fin q → ℝ) : ℝ := (g.getD 0 0 : ℝ) + ∑ k : Fin q, (g.getD (k+1) 0 : ℝ) * y k

def lin (g : Array ℤ) (d : Fin q → ℝ) : ℝ := ∑ k : Fin q, (g.getD (k+1) 0 : ℝ) * d k

def Feas (cons : List (Array ℤ)) (y : Fin q → ℝ) : Prop := ∀ g ∈ cons, 0 ≤ ev g y

def IsVert (cons : List (Array ℤ)) (y : Fin q → ℝ) : Prop :=
  Feas cons y ∧ ∀ d : Fin q → ℝ, (∀ g ∈ cons, ev g y = 0 → lin g d = 0) → d = 0

theorem ev_add_smul (g : Array ℤ) (y d : Fin q → ℝ) (t : ℝ) :
    ev g (y + t • d) = ev g y + t * lin g d := by
  unfold ev lin
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
  ring_nf
  congr 1
  apply Finset.sum_congr rfl
  intro k _
  ring

theorem lin_add (g : Array ℤ) (d e : Fin q → ℝ) : lin g (d + e) = lin g d + lin g e := by
  unfold lin; simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]

theorem lin_smul (g : Array ℤ) (d : Fin q → ℝ) (t : ℝ) : lin g (t • d) = t * lin g d := by
  unfold lin; simp only [Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl; intro k _; ring

theorem lin_neg (g : Array ℤ) (d : Fin q → ℝ) : lin g (-d) = - lin g d := by
  have := lin_smul g d (-1); simp only [neg_one_smul, neg_one_mul] at this; exact this

/-- the box forms `y_k ≥ 0` and `1 - y_k ≥ 0` -/
def boxLo (q k : ℕ) : Array ℤ := ((List.range (q+1)).map (fun j => if j = k+1 then (1:ℤ) else 0)).toArray
def boxHi (q k : ℕ) : Array ℤ :=
  ((List.range (q+1)).map (fun j => if j = 0 then (1:ℤ) else if j = k+1 then -1 else 0)).toArray

theorem getD_boxLo (k j : ℕ) (hj : j < q+1) : (boxLo q k).getD j 0 = if j = k+1 then 1 else 0 := by
  unfold boxLo
  simp [Array.getD, hj]

theorem getD_boxHi (k j : ℕ) (hj : j < q+1) :
    (boxHi q k).getD j 0 = if j = 0 then 1 else if j = k+1 then -1 else 0 := by
  unfold boxHi
  simp [Array.getD, hj]

theorem ev_eq (g : Array ℤ) (y : Fin q → ℝ) : ev g y = (g.getD 0 0 : ℝ) + lin g y := rfl

theorem lin_boxLo (k : Fin q) (d : Fin q → ℝ) : lin (boxLo q k) d = d k := by
  unfold lin
  rw [Finset.sum_eq_single k]
  · rw [getD_boxLo k (k+1) (by omega)]; simp
  · intro j _ hj
    rw [getD_boxLo k (j+1) (by omega)]
    have : (j:ℕ)+1 ≠ k+1 := fun h => hj (Fin.ext (by omega))
    rw [ite_eq_right this]; simp
  · simp

theorem ev_boxLo (k : Fin q) (y : Fin q → ℝ) : ev (boxLo q k) y = y k := by
  rw [ev_eq, lin_boxLo, getD_boxLo k 0 (by omega)]; simp

theorem lin_boxHi (k : Fin q) (d : Fin q → ℝ) : lin (boxHi q k) d = - d k := by
  unfold lin
  rw [Finset.sum_eq_single k]
  · rw [getD_boxHi k (k+1) (by omega)]; simp
  · intro j _ hj
    rw [getD_boxHi k (j+1) (by omega)]
    have : (j:ℕ)+1 ≠ k+1 := fun h => hj (Fin.ext (by omega))
    rw [ite_eq_right (by omega), ite_eq_right this]; simp
  · simp

theorem ev_boxHi (k : Fin q) (y : Fin q → ℝ) : ev (boxHi q k) y = 1 - y k := by
  rw [ev_eq, lin_boxHi, getD_boxHi k 0 (by omega)]; simp; ring

/-- the box is contained in `cons` -/
def HasBox (cons : List (Array ℤ)) : Prop := ∀ k : Fin q, boxLo q k ∈ cons ∧ boxHi q k ∈ cons

/-- some form strictly decreases along a nonzero direction -/
theorem exists_neg_lin {cons : List (Array ℤ)} (hb : HasBox (q := q) cons) {d : Fin q → ℝ} (hd : d ≠ 0) :
    ∃ g ∈ cons, lin g d < 0 := by
  obtain ⟨k, hk⟩ : ∃ k, d k ≠ 0 := by
    by_contra h; push Not at h; exact hd (funext h)
  rcases lt_or_gt_of_ne hk with h | h
  · exact ⟨boxLo q k, (hb k).1, by rw [lin_boxLo]; linarith⟩
  · exact ⟨boxHi q k, (hb k).2, by rw [lin_boxHi]; linarith⟩

theorem countP_lt {α : Type*} {l : List α} {p r : α → Bool} (himp : ∀ x ∈ l, r x = true → p x = true)
    {a : α} (ha : a ∈ l) (hp : p a = true) (hr : r a = false) : l.countP r < l.countP p := by
  induction l with
  | nil => simp at ha
  | cons b l ih =>
    simp only [List.countP_cons]
    have himp' : ∀ x ∈ l, r x = true → p x = true := fun x hx => himp x (List.mem_cons_of_mem _ hx)
    have hle : l.countP r ≤ l.countP p := List.countP_mono_left himp'
    rcases List.mem_cons.mp ha with rfl | ha
    · simp [hp, hr]; omega
    · have := ih himp' ha
      by_cases hrb : r b = true
      · have := himp b (List.mem_cons_self) hrb
        simp [hrb, this]; omega
      · simp only [Bool.not_eq_true] at hrb
        simp only [hrb]
        by_cases hpb : p b = true <;> simp [hpb] <;> omega

/-- number of forms that are not tight -/
def nonTight (cons : List (Array ℤ)) (y : Fin q → ℝ) : ℕ := cons.countP (fun g => decide (ev g y ≠ 0))

/-- the largest step along `d` keeping all forms nonnegative, attained by some form -/
theorem exists_step {cons : List (Array ℤ)} (hb : HasBox (q := q) cons) {y d : Fin q → ℝ}
    (hy : Feas cons y) (hd : d ≠ 0) (hnull : ∀ g ∈ cons, ev g y = 0 → lin g d = 0) :
    ∃ t : ℝ, 0 < t ∧ Feas cons (y + t • d) ∧ ∃ g₁ ∈ cons, lin g₁ d < 0 ∧ ev g₁ (y + t • d) = 0 ∧
      0 < ev g₁ y := by
  classical
  obtain ⟨g₀, hg₀, hneg₀⟩ := exists_neg_lin hb hd
  let S := (cons.filter (fun g => decide (lin g d < 0))).toFinset
  have hS : S.Nonempty := ⟨g₀, by simp [S, hg₀, hneg₀]⟩
  let r : Array ℤ → ℝ := fun g => ev g y / (-lin g d)
  obtain ⟨g₁, hg₁S, hmin⟩ := Finset.exists_min_image S r hS
  have hg₁ : g₁ ∈ cons ∧ lin g₁ d < 0 := by simpa [S] using hg₁S
  have hpos₁ : 0 < ev g₁ y := by
    rcases (hy g₁ hg₁.1).lt_or_eq with h | h
    · exact h
    · exact absurd (hnull g₁ hg₁.1 h.symm) hg₁.2.ne
  refine ⟨r g₁, div_pos hpos₁ (by linarith [hg₁.2]), ?_, g₁, hg₁.1, hg₁.2, ?_, hpos₁⟩
  · intro g hg
    rw [ev_add_smul]
    by_cases hl : lin g d < 0
    · have hgS : g ∈ S := by simp [S, hg, hl]
      have h1 := hmin g hgS
      have hne : lin g d ≠ 0 := hl.ne
      have h2 : r g * (-lin g d) = ev g y := by
        simp only [r]; field_simp
      have h3 : r g₁ * (-lin g d) ≤ r g * (-lin g d) :=
        mul_le_mul_of_nonneg_right h1 (by linarith)
      nlinarith
    · push Not at hl
      have h0 : 0 ≤ r g₁ := (div_pos hpos₁ (by linarith [hg₁.2])).le
      nlinarith [hy g hg]
  · rw [ev_add_smul]
    have hne : lin g₁ d ≠ 0 := hg₁.2.ne
    simp only [r]
    field_simp
    ring

/-- Moving from a feasible point along a direction annihilated by the tight forms until a new form
becomes tight. -/
theorem move_to_face {cons : List (Array ℤ)} (hb : HasBox (q := q) cons) {y d : Fin q → ℝ}
    (hy : Feas cons y) (hd : d ≠ 0) (hnull : ∀ g ∈ cons, ev g y = 0 → lin g d = 0) :
    ∃ t : ℝ, 0 < t ∧ Feas cons (y + t • d) ∧ nonTight cons (y + t • d) < nonTight cons y := by
  obtain ⟨t, ht, hf, g₁, hg₁, -, h0, hp⟩ := exists_step hb hy hd hnull
  refine ⟨t, ht, hf, ?_⟩
  unfold nonTight
  apply countP_lt (a := g₁) _ hg₁ (by simpa using hp.ne') (by simpa using h0)
  intro g _ hg
  simp only [decide_eq_true_eq] at hg ⊢
  intro h
  apply hg
  rw [ev_add_smul, hnull g ‹_› h, h]; ring

/-- Descent: every feasible point is dominated (for an affine objective) by an algebraic vertex. -/
theorem descend {cons : List (Array ℤ)} (hb : HasBox (q := q) cons) (α : Fin q → ℝ) :
    ∀ (N : ℕ) (y : Fin q → ℝ), nonTight cons y ≤ N → Feas cons y →
      ∃ y', IsVert cons y' ∧ ∑ k, α k * y' k ≤ ∑ k, α k * y k := by
  intro N
  induction N with
  | zero =>
    intro y hN hy
    refine ⟨y, ⟨hy, ?_⟩, le_rfl⟩
    intro d hnull
    by_contra hd
    obtain ⟨t, -, -, hlt⟩ := move_to_face hb hy hd hnull
    omega
  | succ N ih =>
    intro y hN hy
    by_cases hv : IsVert cons y
    · exact ⟨y, hv, le_rfl⟩
    · have : ∃ d : Fin q → ℝ, d ≠ 0 ∧ (∀ g ∈ cons, ev g y = 0 → lin g d = 0) := by
        by_contra h
        push Not at h
        exact hv ⟨hy, fun d hd => by by_contra hne; exact absurd (h d hne) (by push Not; exact hd)⟩
      obtain ⟨d₀, hd₀, hnull₀⟩ := this
      -- choose the sign so that the objective does not increase
      obtain ⟨d, hd, hnull, hs⟩ : ∃ d : Fin q → ℝ, d ≠ 0 ∧ (∀ g ∈ cons, ev g y = 0 → lin g d = 0) ∧
          ∑ k, α k * d k ≤ 0 := by
        by_cases hs : ∑ k, α k * d₀ k ≤ 0
        · exact ⟨d₀, hd₀, hnull₀, hs⟩
        · refine ⟨-d₀, neg_ne_zero.mpr hd₀, fun g hg h => by rw [lin_neg, hnull₀ g hg h]; simp, ?_⟩
          simp only [Pi.neg_apply, mul_neg, Finset.sum_neg_distrib]
          linarith
      obtain ⟨t, ht, hf, hlt⟩ := move_to_face hb hy hd hnull
      obtain ⟨y', hv', hle⟩ := ih (y + t • d) (by omega) hf
      refine ⟨y', hv', hle.trans ?_⟩
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_add, Finset.sum_add_distrib]
      have : ∑ k, α k * (t * d k) = t * ∑ k, α k * d k := by
        rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro k _; ring
      rw [this]
      nlinarith


/-- the crossing point of the segment `[u,w]` with `ev h = 0` -/
def cross (h : Array ℤ) (u w : Fin q → ℝ) : Fin q → ℝ :=
  fun k => (ev h u * w k - ev h w * u k) / (ev h u - ev h w)

/-- number of forms (by index) tight at both points -/
def tightCount (cons : List (Array ℤ)) (u w : Fin q → ℝ) : ℕ :=
  ((Finset.range cons.length).filter
    (fun j => ev (cons.getD j #[]) u = 0 ∧ ev (cons.getD j #[]) w = 0)).card

theorem mem_iff_getD {cons : List (Array ℤ)} {g : Array ℤ} :
    g ∈ cons ↔ ∃ j < cons.length, cons.getD j #[] = g := by
  rw [List.mem_iff_getElem]
  constructor
  · rintro ⟨j, hj, rfl⟩; exact ⟨j, hj, by rw [List.getD_eq_getElem]⟩
  · rintro ⟨j, hj, rfl⟩; exact ⟨j, hj, by rw [List.getD_eq_getElem]⟩

/-- rank–nullity: if the common null space of the tight forms is a line, at least `q-1` forms are tight -/
theorem card_tight_ge {cons : List (Array ℤ)} {y d : Fin q → ℝ}
    (hline : ∀ e : Fin q → ℝ, (∀ g ∈ cons, ev g y = 0 → lin g e = 0) → ∃ c : ℝ, e = c • d) :
    q ≤ ((Finset.range cons.length).filter (fun j => ev (cons.getD j #[]) y = 0)).card + 1 := by
  classical
  set J := (Finset.range cons.length).filter (fun j => ev (cons.getD j #[]) y = 0) with hJ
  let φ : (Fin q → ℝ) →ₗ[ℝ] (J → ℝ) :=
    { toFun := fun e j => lin (cons.getD j.1 #[]) e
      map_add' := fun e e' => by funext j; simp [lin_add]
      map_smul' := fun c e => by funext j; simp [lin_smul] }
  have hker : LinearMap.ker φ ≤ Submodule.span ℝ {d} := by
    intro e he
    have he' : ∀ j : J, lin (cons.getD j.1 #[]) e = 0 := fun j => congrFun he j
    obtain ⟨c, rfl⟩ := hline e (fun g hg h0 => by
      obtain ⟨j, hj, rfl⟩ := mem_iff_getD.mp hg
      exact he' ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hj, h0⟩⟩)
    exact Submodule.mem_span_singleton.mpr ⟨c, rfl⟩
  have h1 := LinearMap.finrank_range_add_finrank_ker φ
  have h2 : Module.finrank ℝ (LinearMap.ker φ) ≤ 1 := by
    refine (Submodule.finrank_mono hker).trans ?_
    have := finrank_span_le_card (R := ℝ) ({d} : Set (Fin q → ℝ))
    simpa using this
  have h3 : Module.finrank ℝ (LinearMap.range φ) ≤ J.card := by
    refine (Submodule.finrank_le _).trans ?_
    simp
  rw [Module.finrank_fin_fun] at h1
  omega

theorem step_real {cons : List (Array ℤ)} (hb : HasBox (q := q) cons) (h : Array ℤ) {y : Fin q → ℝ}
    (hv : IsVert (cons ++ [h]) y) :
    (IsVert cons y ∧ 0 ≤ ev h y) ∨
    ∃ u w, IsVert cons u ∧ IsVert cons w ∧ 0 < ev h u ∧ ev h w < 0 ∧ y = cross h u w ∧
      q ≤ tightCount cons u w + 1 := by
  classical
  obtain ⟨hf, hnv⟩ := hv
  have hfc : Feas cons y := fun g hg => hf g (List.mem_append_left _ hg)
  have hhy : 0 ≤ ev h y := hf h (by simp)
  by_cases hc : IsVert cons y
  · exact Or.inl ⟨hc, hhy⟩
  right
  rcases hhy.lt_or_eq with hpos | hzero
  · exfalso; apply hc; refine ⟨hfc, fun d hd => hnv d ?_⟩
    intro g hg h0
    rcases List.mem_append.mp hg with hg | hg
    · exact hd g hg h0
    · simp only [List.mem_singleton] at hg; subst hg; linarith
  obtain ⟨d, hd, hnull⟩ : ∃ d : Fin q → ℝ, d ≠ 0 ∧ ∀ g ∈ cons, ev g y = 0 → lin g d = 0 := by
    by_contra hne
    push Not at hne
    exact hc ⟨hfc, fun d hd => by by_contra h'; exact absurd hd (by push Not; exact hne d h')⟩
  have hL : lin h d ≠ 0 := by
    intro hL; apply hd; apply hnv; intro g hg h0
    rcases List.mem_append.mp hg with hg | hg
    · exact hnull g hg h0
    · simp only [List.mem_singleton] at hg; subst hg; exact hL
  have hline : ∀ e : Fin q → ℝ, (∀ g ∈ cons, ev g y = 0 → lin g e = 0) → ∃ c : ℝ, e = c • d := by
    intro e he
    refine ⟨lin h e / lin h d, ?_⟩
    have : e - (lin h e / lin h d) • d = 0 := by
      apply hnv
      intro g hg h0
      rw [sub_eq_add_neg, lin_add, ← neg_smul, lin_smul]
      rcases List.mem_append.mp hg with hg | hg
      · rw [he g hg h0, hnull g hg h0]; ring
      · simp only [List.mem_singleton] at hg; subst hg; field_simp; ring
    exact sub_eq_zero.mp this
  have hnull' : ∀ g ∈ cons, ev g y = 0 → lin g (-d) = 0 := fun g hg h0 => by
    rw [lin_neg, hnull g hg h0, neg_zero]
  obtain ⟨t2, ht2, hf2, g2, hg2, hneg2, h02, -⟩ := exists_step hb hfc hd hnull
  obtain ⟨t1, ht1, hf1, g1, hg1, hneg1, h01, -⟩ := exists_step hb hfc (neg_ne_zero.mpr hd) hnull'
  -- the two endpoints are vertices
  have hvert : ∀ (s : ℝ) (e : Fin q → ℝ) (gg : Array ℤ), (e = d ∨ e = -d) → Feas cons (y + s • e) →
      gg ∈ cons → lin gg e < 0 → ev gg (y + s • e) = 0 → IsVert cons (y + s • e) := by
    intro s e gg hed hfe hgg hneg h0
    refine ⟨hfe, fun f hf' => ?_⟩
    have hfy : ∀ g ∈ cons, ev g y = 0 → lin g f = 0 := by
      intro g hg hy0
      apply hf' g hg
      rw [ev_add_smul, hy0]
      rcases hed with rfl | rfl
      · rw [hnull g hg hy0]; ring
      · rw [hnull' g hg hy0]; ring
    obtain ⟨c, rfl⟩ := hline f hfy
    have := hf' gg hgg h0
    rw [lin_smul] at this
    have hgd : lin gg d ≠ 0 := by
      rcases hed with rfl | rfl
      · exact hneg.ne
      · rw [lin_neg] at hneg; linarith
    have hc0 : c = 0 := by
      rcases mul_eq_zero.mp this with h | h
      · exact h
      · exact absurd h hgd
    simp [hc0]
  have hvw := hvert t2 d g2 (Or.inl rfl) hf2 hg2 hneg2 h02
  have hvu := hvert t1 (-d) g1 (Or.inr rfl) hf1 hg1 hneg1 h01
  have ehw : ev h (y + t2 • d) = t2 * lin h d := by rw [ev_add_smul, ← hzero]; ring
  have ehu : ev h (y + t1 • (-d)) = -(t1 * lin h d) := by rw [ev_add_smul, ← hzero, lin_neg]; ring
  -- tight forms at y stay tight at both endpoints
  have hcount : q ≤ tightCount cons (y + t1 • (-d)) (y + t2 • d) + 1 := by
    refine (card_tight_ge hline).trans (Nat.add_le_add_right (Finset.card_le_card ?_) 1)
    intro j hj
    simp only [Finset.mem_filter, Finset.mem_range] at hj ⊢
    have hm : cons.getD j #[] ∈ cons := mem_iff_getD.mpr ⟨j, hj.1, rfl⟩
    refine ⟨hj.1, ?_, ?_⟩
    · rw [ev_add_smul, hj.2, hnull' _ hm hj.2]; ring
    · rw [ev_add_smul, hj.2, hnull _ hm hj.2]; ring
  have htc : tightCount cons (y + t2 • d) (y + t1 • (-d)) = tightCount cons (y + t1 • (-d)) (y + t2 • d) := by
    unfold tightCount; congr 1; ext j; simp [and_comm]
  rcases lt_or_gt_of_ne hL with hLn | hLp
  · refine ⟨y + t1 • (-d), y + t2 • d, hvu, hvw, by rw [ehu]; nlinarith, by rw [ehw]; nlinarith, ?_, hcount⟩
    funext k
    simp only [cross, ehu, ehw, Pi.add_apply, Pi.smul_apply, Pi.neg_apply, smul_eq_mul]
    have : -(t1 * lin h d) - t2 * lin h d ≠ 0 := by nlinarith
    rw [eq_div_iff this]
    ring
  · refine ⟨y + t2 • d, y + t1 • (-d), hvw, hvu, by rw [ehw]; nlinarith, by rw [ehu]; nlinarith, ?_, by rw [htc]; exact hcount⟩
    funext k
    simp only [cross, ehu, ehw, Pi.add_apply, Pi.smul_apply, Pi.neg_apply, smul_eq_mul]
    have : t2 * lin h d - -(t1 * lin h d) ≠ 0 := by nlinarith
    rw [eq_div_iff this]
    ring

end Shortcut.W8T.PG.Poly
