module
-- W8T: verbatim copy of CoreJia/Shortcut/G62/PartG/VertSound.lean (only the namespace/module prefix renamed to
-- Shortcut.W8T.PG), so that W8T does not depend on G62 modules of the removal list.
public import Shortcut.W8T.PG.VertCalc

@[expose] public section


/-! # Part G: soundness of the vertex enumeration program.

`Inv q s`: every algebraic vertex of the polytope cut out by `s.cons` is the real point of some
element of `s.V`. -/

set_option autoImplicit false
noncomputable section
open Finset

namespace Shortcut.W8T.PG.VertSound

open Shortcut.W8T.PG.Poly Shortcut.W8T.PG.Calc

variable {q : ℕ}

theorem foldl_add {α : Type*} (f : α → ℤ) (l : List α) (a : ℤ) :
    l.foldl (fun s k => s + f k) a = a + (l.map f).sum := by
  induction l generalizing a with
  | nil => simp
  | cons b l ih => simp [ih]; ring

theorem list_range_sum {M : Type*} [AddCommMonoid M] (f : ℕ → M) (m : ℕ) :
    ((List.range m).map f).sum = ∑ k ∈ range m, f k := by
  induction m with
  | zero => simp
  | succ m ih => rw [List.range_succ, List.map_append, List.sum_append, ih, Finset.sum_range_succ]; simp

theorem dot_eq (g p : Array ℤ) : dot q g p = ∑ k ∈ range (q+1), g.getD k 0 * p.getD k 0 := by
  unfold dot; rw [foldl_add, list_range_sum]; simp

theorem dotLin_eq (g d : Array ℤ) : dotLin q g d = ∑ k ∈ range q, g.getD (k+1) 0 * d.getD k 0 := by
  unfold dotLin; rw [foldl_add, list_range_sum]; simp

/-- the real point of a homogeneous integer point -/
def pt (q : ℕ) (p : Array ℤ) : Fin q → ℝ := fun k => (p.getD (k+1) 0 : ℝ) / (p.getD 0 0 : ℝ)

theorem ev_pt_mul (g p : Array ℤ) (hp : 0 < p.getD 0 0) :
    ev g (pt q p) * (p.getD 0 0 : ℝ) = (dot q g p : ℝ) := by
  have hp' : (0:ℝ) < p.getD 0 0 := by exact_mod_cast hp
  rw [dot_eq]; push_cast; rw [Finset.sum_range_succ']; unfold ev pt
  rw [add_mul, Finset.sum_mul, ← Fin.sum_univ_eq_sum_range
    (fun k => ((g.getD (k+1) 0 : ℤ) : ℝ) * ((p.getD (k+1) 0 : ℤ) : ℝ)), add_comm]
  congr 1
  apply Finset.sum_congr rfl; intro k _; field_simp

theorem ev_pt (g p : Array ℤ) (hp : 0 < p.getD 0 0) :
    ev g (pt q p) = (dot q g p : ℝ) / (p.getD 0 0 : ℝ) := by
  have hp' : (0:ℝ) < p.getD 0 0 := by exact_mod_cast hp
  rw [eq_div_iff hp'.ne']; exact ev_pt_mul g p hp

theorem ev_pt_eq_zero (g p : Array ℤ) (hp : 0 < p.getD 0 0) :
    ev g (pt q p) = 0 ↔ dot q g p = 0 := by
  have hp' : (0:ℝ) < p.getD 0 0 := by exact_mod_cast hp
  rw [ev_pt g p hp, div_eq_zero_iff, Int.cast_eq_zero]
  constructor
  · rintro (h | h)
    · exact h
    · exact absurd h hp'.ne'
  · exact Or.inl

theorem ev_pt_nonneg (g p : Array ℤ) (hp : 0 < p.getD 0 0) :
    0 ≤ ev g (pt q p) ↔ 0 ≤ dot q g p := by
  rw [ev_pt g p hp]
  have hp' : (0:ℝ) < p.getD 0 0 := by exact_mod_cast hp
  rw [div_nonneg_iff]
  constructor
  · rintro (⟨h, -⟩ | ⟨-, h⟩)
    · exact_mod_cast h
    · exact absurd h (not_le.mpr hp')
  · intro h; exact Or.inl ⟨by exact_mod_cast h, hp'.le⟩

theorem ev_pt_pos (g p : Array ℤ) (hp : 0 < p.getD 0 0) :
    0 < ev g (pt q p) ↔ 0 < dot q g p := by
  rw [ev_pt g p hp]
  have hp' : (0:ℝ) < p.getD 0 0 := by exact_mod_cast hp
  rw [div_pos_iff_of_pos_right hp']; exact_mod_cast Iff.rfl

theorem lin_cert (g d : Array ℤ) :
    lin g (fun k : Fin q => (d.getD k 0 : ℝ)) = (dotLin q g d : ℝ) := by
  rw [dotLin_eq, lin]; push_cast
  rw [← Fin.sum_univ_eq_sum_range (fun k => ((g.getD (k+1) 0 : ℤ) : ℝ) * ((d.getD k 0 : ℤ) : ℝ))]

/-- a null certificate excludes the vertex -/
theorem not_vert_of_removable {cons : List (Array ℤ)} {p : Array ℤ} (hp : 0 < p.getD 0 0)
    (hr : removable q cons p = true) : ¬ IsVert cons (pt q p) := by
  intro hv
  unfold removable at hr
  split at hr
  · exact absurd hr (by simp)
  · rename_i d _
    simp only [nullCert, Bool.and_eq_true, List.any_eq_true, List.all_eq_true, decide_eq_true_eq,
      List.mem_range] at hr
    obtain ⟨⟨k, hk, hdk⟩, hall⟩ := hr
    have h0 := hv.2 (fun k : Fin q => (d.getD k 0 : ℝ)) (by
      intro g hg htight
      rw [lin_cert]
      have : g ∈ tightForms q cons p := by
        simp only [tightForms, List.mem_filter, decide_eq_true_eq]
        exact ⟨hg, (ev_pt_eq_zero g p hp).mp htight⟩
      exact_mod_cast hall g this)
    have := congrFun h0 ⟨k, hk⟩
    simp only [Pi.zero_apply, Int.cast_eq_zero] at this
    exact hdk this


/-! ### normalization, crossing points, dedup -/

theorem gcd_foldl_dvd (l : List ℤ) (g : ℕ) :
    (l.foldl (fun g a => Nat.gcd g a.natAbs) g ∣ g) ∧
      ∀ a ∈ l, ((l.foldl (fun g a => Nat.gcd g a.natAbs) g : ℕ) : ℤ) ∣ a := by
  induction l generalizing g with
  | nil => simp
  | cons b l ih =>
    simp only [List.foldl_cons, List.mem_cons]
    obtain ⟨h1, h2⟩ := ih (Nat.gcd g b.natAbs)
    refine ⟨h1.trans (Nat.gcd_dvd_left _ _), ?_⟩
    rintro a (rfl | ha)
    · have : (l.foldl (fun g a => Nat.gcd g a.natAbs) (Nat.gcd g a.natAbs)) ∣ a.natAbs :=
        h1.trans (Nat.gcd_dvd_right _ _)
      exact Int.natCast_dvd.mpr this
    · exact h2 a ha

theorem gcdArr_dvd (p : Array ℤ) (k : ℕ) : ((gcdArr p : ℕ) : ℤ) ∣ p.getD k 0 := by
  unfold gcdArr
  by_cases hk : k < p.size
  · rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hk]
    simp only [Option.getD_some]
    exact (gcd_foldl_dvd p.toList 0).2 _ (by simp [Array.getElem_mem])
  · rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_none (by omega)]
    simp

theorem getD_map_div (p : Array ℤ) (g : ℤ) (k : ℕ) :
    (p.map (fun a => a / g)).getD k 0 = p.getD k 0 / g := by
  by_cases hk : k < p.size
  · rw [Array.getD_eq_getD_getElem?, Array.getD_eq_getD_getElem?, Array.getElem?_map,
      Array.getElem?_eq_getElem hk]; simp
  · rw [Array.getD_eq_getD_getElem?, Array.getD_eq_getD_getElem?, Array.getElem?_map,
      Array.getElem?_eq_none (by omega)]; simp

theorem normalize_spec (p : Array ℤ) (hp : 0 < p.getD 0 0) :
    0 < (Calc.normalize p).getD 0 0 ∧ pt q (Calc.normalize p) = pt q p := by
  unfold Calc.normalize
  simp only []
  split_ifs with hg
  · exact ⟨hp, rfl⟩
  · have hg' : (0:ℤ) < (gcdArr p : ℤ) := by exact_mod_cast Nat.pos_of_ne_zero hg
    have hdiv := gcdArr_dvd p
    refine ⟨?_, ?_⟩
    · rw [getD_map_div]
      exact Int.ediv_pos_of_pos_of_dvd hp hg'.le (hdiv 0)
    · funext k
      simp only [pt, getD_map_div]
      rw [Int.cast_div (hdiv _) (by exact_mod_cast hg'.ne'), Int.cast_div (hdiv _) (by exact_mod_cast hg'.ne')]
      have : ((gcdArr p : ℤ) : ℝ) ≠ 0 := by exact_mod_cast hg'.ne'
      field_simp

theorem getD_crossPt (a b : ℤ) (u w : Array ℤ) (k : ℕ) (hk : k < q+1) :
    (crossPt q a b u w).getD k 0 = a * w.getD k 0 - b * u.getD k 0 := by
  unfold crossPt
  rw [Array.getD_eq_getD_getElem?]
  simp [hk]

theorem crossPt_spec (h u w : Array ℤ) (hu : 0 < u.getD 0 0) (hw : 0 < w.getD 0 0)
    (ha : 0 < dot q h u) (hb : dot q h w < 0) :
    0 < (crossPt q (dot q h u) (dot q h w) u w).getD 0 0 ∧
      pt q (crossPt q (dot q h u) (dot q h w) u w) = cross h (pt q u) (pt q w) := by
  rw [getD_crossPt _ _ _ _ 0 (by omega)]
  refine ⟨by nlinarith, ?_⟩
  funext k
  have hu' : (0:ℝ) < u.getD 0 0 := by exact_mod_cast hu
  have hw' : (0:ℝ) < w.getD 0 0 := by exact_mod_cast hw
  simp only [pt, cross]
  rw [getD_crossPt _ _ _ _ _ (by omega), getD_crossPt _ _ _ _ 0 (by omega),
    ev_pt h u hu, ev_pt h w hw]
  have ha' : (0:ℝ) < dot q h u := by exact_mod_cast ha
  have hb' : (dot q h w : ℝ) < 0 := by exact_mod_cast hb
  push_cast
  have h1 : (dot q h u : ℝ) * w.getD 0 0 - dot q h w * u.getD 0 0 ≠ 0 := by nlinarith
  have h2 : (dot q h u : ℝ) / u.getD 0 0 - dot q h w / w.getD 0 0 ≠ 0 := by
    have : (dot q h u : ℝ) / u.getD 0 0 > 0 := div_pos ha' hu'
    have : (dot q h w : ℝ) / w.getD 0 0 < 0 := div_neg_of_neg_of_pos hb' hw'
    linarith
  field_simp

theorem mem_adjDedup {α : Type} [BEq α] [LawfulBEq α] {x : α} :
    ∀ {l : List α}, x ∈ l → x ∈ adjDedup l
  | [], h => h
  | [a], h => h
  | a :: b :: l, h => by
    unfold adjDedup
    split_ifs with hab
    · have hab' : a = b := beq_iff_eq.mp hab
      rcases List.mem_cons.mp h with rfl | h
      · exact mem_adjDedup (l := b :: l) (by rw [hab']; exact List.mem_cons_self)
      · exact mem_adjDedup h
    · rcases List.mem_cons.mp h with rfl | h
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (mem_adjDedup h)

theorem mem_sortDedup {x : Array ℤ} {l : List (Array ℤ)} (h : x ∈ l) : x ∈ sortDedup l := by
  unfold sortDedup
  exact mem_adjDedup (List.mem_mergeSort.mpr h)


theorem mem_of_mem_adjDedup {α : Type} [BEq α] {x : α} :
    ∀ {l : List α}, x ∈ adjDedup l → x ∈ l
  | [], h => h
  | [a], h => h
  | a :: b :: l, h => by
    unfold adjDedup at h
    split_ifs at h with hab
    · exact List.mem_cons_of_mem _ (mem_of_mem_adjDedup h)
    · rcases List.mem_cons.mp h with rfl | h
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (mem_of_mem_adjDedup h)

theorem mem_of_mem_sortDedup {x : Array ℤ} {l : List (Array ℤ)} (h : x ∈ sortDedup l) : x ∈ l := by
  unfold sortDedup at h
  exact List.mem_mergeSort.mp (mem_of_mem_adjDedup h)

/-! ### counting common tight forms -/

theorem card_filter_range_getD {α : Type*} (l : List α) (d : α) (P : α → Prop) [DecidablePred P] :
    ((Finset.range l.length).filter (fun j => P (l.getD j d))).card = l.countP (fun a => decide (P a)) := by
  induction l with
  | nil => simp
  | cons a t ih =>
    rw [Finset.card_filter, List.length_cons, Finset.sum_range_succ', List.countP_cons, ← ih,
      Finset.card_filter]
    simp only [List.getD_cons_succ, List.getD_cons_zero]
    by_cases ha : P a <;> simp [ha]

theorem countCommon_eq (cons : List (Array ℤ)) (u w : Array ℤ) :
    countCommon (tightMask q cons u) (tightMask q cons w) =
      cons.countP (fun g => decide (dot q g u = 0 ∧ dot q g w = 0)) := by
  unfold countCommon tightMask
  induction cons with
  | nil => simp
  | cons g t ih =>
    simp only [List.map_cons, List.zipWith_cons_cons, List.count_cons, List.countP_cons]
    rw [ih]
    by_cases h1 : dot q g u = 0 <;> by_cases h2 : dot q g w = 0 <;> simp [h1, h2]

theorem tightCount_eq (cons : List (Array ℤ)) (u w : Array ℤ) (hu : 0 < u.getD 0 0) (hw : 0 < w.getD 0 0) :
    tightCount cons (pt q u) (pt q w) = countCommon (tightMask q cons u) (tightMask q cons w) := by
  rw [countCommon_eq, tightCount, card_filter_range_getD cons #[]
    (fun g => ev g (pt q u) = 0 ∧ ev g (pt q w) = 0)]
  congr 1
  funext g
  simp only [ev_pt_eq_zero g u hu, ev_pt_eq_zero g w hw]

/-! ### the invariant -/

structure Inv (q : ℕ) (s : St) : Prop where
  box : HasBox (q := q) s.cons
  pos : ∀ p ∈ s.V, 0 < p.getD 0 0
  cover : ∀ y : Fin q → ℝ, IsVert s.cons y → ∃ p ∈ s.V, pt q p = y

theorem step_inv (s : St) (h : Array ℤ) (hs : Inv q s) : Inv q (step q s h) := by
  unfold step
  split_ifs with hall
  · refine ⟨fun k => ⟨List.mem_append_left _ (hs.box k).1, List.mem_append_left _ (hs.box k).2⟩,
      hs.pos, ?_⟩
    intro y hy
    rcases step_real hs.box h hy with ⟨hv, -⟩ | ⟨u, w, hu, hw, -, hnw, -, -⟩
    · exact hs.cover y hv
    · obtain ⟨p, hp, rfl⟩ := hs.cover w hw
      have h1 : 0 ≤ dot q h p := by simpa using List.all_eq_true.mp hall p hp
      have := (ev_pt_nonneg h p (hs.pos p hp)).mpr h1
      linarith
  · refine ⟨fun k => ⟨List.mem_append_left _ (hs.box k).1, List.mem_append_left _ (hs.box k).2⟩,
      ?_, ?_⟩
    · intro p hp
      simp only [List.mem_filter] at hp
      have hp := mem_of_mem_sortDedup hp.1
      simp only [List.mem_append, List.mem_map, List.mem_filter, List.mem_flatMap,
        List.mem_filterMap] at hp
      rcases hp with ⟨x, ⟨hx, -⟩, rfl⟩ | ⟨x, ⟨hx, hxp⟩, y, ⟨hy, hyn⟩, hc⟩
      · obtain ⟨p', hp', rfl⟩ := hx
        exact hs.pos p' hp'
      · split_ifs at hc with hcnt
        simp only [Option.some.injEq] at hc
        subst hc
        obtain ⟨pu, hpu, rfl⟩ := hx
        obtain ⟨pw, hpw, rfl⟩ := hy
        simp only [decide_eq_true_eq] at hxp hyn
        have hc := crossPt_spec (q := q) h pu pw (hs.pos pu hpu) (hs.pos pw hpw) hxp hyn
        exact (normalize_spec (q := q) _ hc.1).1
    · intro y hy
      have hnot : ∀ p : Array ℤ, 0 < p.getD 0 0 → pt q p = y → removable q (s.cons ++ [h]) p = false := by
        intro p hp hpy
        by_contra hr
        simp only [Bool.not_eq_false] at hr
        exact not_vert_of_removable hp hr (hpy ▸ hy)
      rcases step_real hs.box h hy with ⟨hv, hh⟩ | ⟨u, w, hu, hw, hhu, hnw, hyc, hcnt⟩
      · obtain ⟨p, hp, rfl⟩ := hs.cover y hv
        refine ⟨p, ?_, rfl⟩
        simp only [List.mem_filter, hnot p (hs.pos p hp) rfl, Bool.not_false, and_true]
        apply mem_sortDedup
        apply List.mem_append_left
        simp only [List.mem_map, List.mem_filter]
        exact ⟨(p, dot q h p, tightMask q s.cons p), ⟨⟨p, hp, rfl⟩,
          by simpa using (ev_pt_nonneg h p (hs.pos p hp)).mp hh⟩, rfl⟩
      · obtain ⟨pu, hpu, rfl⟩ := hs.cover u hu
        obtain ⟨pw, hpw, rfl⟩ := hs.cover w hw
        have hpu0 := hs.pos pu hpu
        have hpw0 := hs.pos pw hpw
        have ha := (ev_pt_pos h pu hpu0).mp hhu
        have hb : dot q h pw < 0 := by
          by_contra hb; push Not at hb
          have := (ev_pt_nonneg h pw hpw0).mpr hb; linarith
        have hc := crossPt_spec (q := q) h pu pw hpu0 hpw0 ha hb
        have hn := normalize_spec (q := q) _ hc.1
        refine ⟨Calc.normalize (crossPt q (dot q h pu) (dot q h pw) pu pw), ?_, by rw [hn.2, hc.2, hyc]⟩
        simp only [List.mem_filter]
        refine ⟨?_, by rw [hnot _ hn.1 (by rw [hn.2, hc.2, hyc])]; rfl⟩
        apply mem_sortDedup
        apply List.mem_append_right
        simp only [List.mem_flatMap, List.mem_filterMap, List.mem_filter, List.mem_map]
        refine ⟨(pu, dot q h pu, tightMask q s.cons pu), ⟨⟨pu, hpu, rfl⟩, by simpa using ha⟩,
          (pw, dot q h pw, tightMask q s.cons pw), ⟨⟨pw, hpw, rfl⟩, by simpa using hb⟩, ?_⟩
        rw [← tightCount_eq s.cons pu pw hpu0 hpw0]
        simp [hcnt]


theorem mem_boxCons {g : Array ℤ} : g ∈ boxCons q ↔ ∃ k < q, g = boxLo q k ∨ g = boxHi q k := by
  unfold boxCons
  simp only [List.mem_flatMap, List.mem_range, List.mem_cons, List.mem_nil_iff, or_false]

theorem hasBox_boxCons : HasBox (q := q) (boxCons q) := fun k =>
  ⟨mem_boxCons.mpr ⟨k, k.2, Or.inl rfl⟩, mem_boxCons.mpr ⟨k, k.2, Or.inr rfl⟩⟩

theorem mem_cubeL (m : ℕ) (f : ℕ → ℤ) (hf : ∀ k < m, f k = 0 ∨ f k = 1) :
    (List.range m).map f ∈ cubeL m := by
  induction m with
  | zero => simp [cubeL]
  | succ m ih =>
    rw [List.range_succ, List.map_append]
    simp only [cubeL, List.mem_flatMap, List.map_cons, List.map_nil]
    refine ⟨_, ih (fun k hk => hf k (by omega)), ?_⟩
    rcases hf m (by omega) with h | h <;> simp [h]

theorem vert_box_coord {y : Fin q → ℝ} (hv : IsVert (boxCons q) y) (k : Fin q) : y k = 0 ∨ y k = 1 := by
  by_contra hne
  push Not at hne
  have h0 : 0 ≤ y k := by have := hv.1 _ (hasBox_boxCons k).1; rwa [ev_boxLo] at this
  have h1 : 0 ≤ 1 - y k := by have := hv.1 _ (hasBox_boxCons k).2; rwa [ev_boxHi] at this
  have hd := hv.2 (Pi.single k 1) (by
    intro g hg ht
    obtain ⟨j, hj, rfl | rfl⟩ := mem_boxCons.mp hg
    · rw [lin_boxLo (⟨j, hj⟩ : Fin q)]
      rw [ev_boxLo (⟨j, hj⟩ : Fin q)] at ht
      have : (⟨j, hj⟩ : Fin q) ≠ k := fun he => hne.1 (he ▸ ht)
      simp [Pi.single_apply, this]
    · rw [lin_boxHi (⟨j, hj⟩ : Fin q)]
      rw [ev_boxHi (⟨j, hj⟩ : Fin q)] at ht
      have : (⟨j, hj⟩ : Fin q) ≠ k := fun he => hne.2 (by rw [← he]; linarith)
      simp [Pi.single_apply, this])
  have := congrFun hd k
  simp at this

theorem init_inv : Inv q ⟨boxCons q, cube q⟩ := by
  refine ⟨hasBox_boxCons, ?_, ?_⟩
  · intro p hp
    simp only [cube, List.mem_map] at hp
    obtain ⟨v, -, rfl⟩ := hp
    simp [Array.getD_eq_getD_getElem?]
  · intro y hy
    let f : ℕ → ℤ := fun k => if hk : k < q then (if y ⟨k, hk⟩ = 0 then 0 else 1) else 0
    refine ⟨(1 :: (List.range q).map f).toArray, ?_, ?_⟩
    · simp only [cube, List.mem_map]
      refine ⟨_, mem_cubeL q f (fun k hk => ?_), rfl⟩
      simp only [f, dif_pos hk]; split_ifs <;> simp
    · funext k
      simp only [pt, Array.getD_eq_getD_getElem?, List.getElem?_toArray, List.getElem?_cons_succ,
        List.getElem?_cons_zero, List.getElem?_map, List.getElem?_range k.2, Option.map_some,
        Option.getD_some, f, dif_pos k.2]
      rcases vert_box_coord hy k with h | h <;> simp [h]

theorem foldl_inv (l : List (Array ℤ)) (s : St) (hs : Inv q s) : Inv q (l.foldl (step q) s) := by
  induction l generalizing s with
  | nil => exact hs
  | cons h l ih => exact ih _ (step_inv s h hs)

theorem vertices_inv (n τ : ℕ) : Inv (ids n τ).length (vertices n τ) :=
  foldl_inv _ _ init_inv

/-- every feasible point is dominated by a listed vertex, for any linear objective -/
theorem vertices_min (n τ : ℕ) {y : Fin (ids n τ).length → ℝ} (hy : Feas (vertices n τ).cons y)
    (α : Fin (ids n τ).length → ℝ) :
    ∃ p ∈ (vertices n τ).V, ∑ k, α k * pt _ p k ≤ ∑ k, α k * y k := by
  have hI := vertices_inv n τ
  obtain ⟨y', hv, hle⟩ := descend hI.box α _ y le_rfl hy
  obtain ⟨p, hp, rfl⟩ := hI.cover y' hv
  exact ⟨p, hp, hle⟩

end Shortcut.W8T.PG.VertSound
