module
public import Shortcut.W8T.Model.TRows
public import Shortcut.W8T.R8General.Main

@[expose] public section


/-!
# `prop:cj-smallidx`, scalar level, case `x ≤ 1/2`

`smallidx_low`: for `(n,c) ∈ {(8,4),(9,3),(16,4),(16,8),(18,6)}`, `3 ≤ m ≤ 6`, `m ≤ h ≤ m+1`, the class rows `TRows` on
`ZMod n` (nonempty half-full set, injective mod `n/2` for `(16,4),(18,6)`), `x ≤ 1/2` and the budget rows imply
`S ≤ nB`. The proof builds the configuration `(Z, z, K', L)` of the paper (`R8General.Valid`) and the point of its
linear system, and applies `R8General.smallidx_core`.
-/

set_option autoImplicit false

noncomputable section

open scoped Classical
open Finset

namespace Shortcut.W8T.Model
open Shortcut.W8LOW.W8 Shortcut.W8T.Z Shortcut.W8T.R8General

/-! ### sorted lists of representatives -/

section Lst
variable {n : ℕ} [NeZero n]

/-- the sorted list of representatives of a set of classes -/
def lst (F : Finset (ZMod n)) : List ℕ := (F.image ZMod.val).sort (· ≤ ·)

theorem mem_lst {F : Finset (ZMod n)} {i : ℕ} : i ∈ lst F ↔ i < n ∧ ((i : ℕ) : ZMod n) ∈ F := by
  unfold lst
  rw [Finset.mem_sort, Finset.mem_image]
  constructor
  · rintro ⟨a, ha, rfl⟩
    exact ⟨ZMod.val_lt a, by rwa [ZMod.natCast_zmod_val]⟩
  · rintro ⟨h1, h2⟩
    exact ⟨_, h2, ZMod.val_cast_of_lt h1⟩

theorem val_mem_lst {F : Finset (ZMod n)} {a : ZMod n} : a.val ∈ lst F ↔ a ∈ F := by
  rw [mem_lst, ZMod.natCast_zmod_val]; exact ⟨fun h => h.2, fun h => ⟨ZMod.val_lt a, h⟩⟩

theorem lst_sorted (F : Finset (ZMod n)) : (lst F).Pairwise (· < ·) := Finset.sortedLT_sort _ |>.pairwise

theorem lst_length (F : Finset (ZMod n)) : (lst F).length = F.card := by
  unfold lst
  rw [Finset.length_sort, Finset.card_image_of_injective _ (ZMod.val_injective n)]

theorem lst_sum (F : Finset (ZMod n)) (f : ℕ → ℝ) : ((lst F).map f).sum = ∑ a ∈ F, f a.val := by
  unfold lst
  rw [← Finset.sum_image (s := F) (g := ZMod.val) (f := f) (fun a _ b _ h => ZMod.val_injective n h)]
  rw [← List.sum_toFinset f (Finset.sort_nodup _ _), Finset.sort_toFinset]

theorem lst_unique {F : Finset (ZMod n)} {l : List ℕ} (hl : l.Pairwise (· < ·)) (h : ∀ i, i ∈ l ↔ i ∈ lst F) :
    lst F = l :=
  (sublist_of_lt (lst_sorted F) hl fun i hi => (h i).2 hi).antisymm
    (sublist_of_lt hl (lst_sorted F) fun i hi => (h i).1 hi)

end Lst

theorem ev_map (l : List ℕ) (f : ℕ → ℕ) (c : ℕ → ℤ) (y : ℕ → ℝ) :
    Form.ev (l.map fun i => (f i, c i)) y = (l.map fun i => (c i : ℝ) * y (f i)).sum := by
  unfold Form.ev; rw [List.map_map]; rfl

theorem sum_map_filter (l : List ℕ) (P : ℕ → Bool) (g : ℕ → ℝ) :
    ((l.filter P).map g).sum = (l.map fun i => if P i then g i else 0).sum := by
  induction l with
  | nil => simp
  | cons a l ih => by_cases h : P a <;> simp [h, ih]

theorem mod_eq_iff {n : ℕ} [NeZero n] {a c : ℕ} (hc : c < n) : a % n = c ↔ ((a : ℕ) : ZMod n) = c := by
  rw [ZMod.natCast_eq_natCast_iff]
  unfold Nat.ModEq; rw [Nat.mod_eq_of_lt hc]

/-- elements of `t·E` are sums of `t` elements of `E` -/
theorem mem_mulSet {n : ℕ} [NeZero n] {E : List ℕ} : ∀ {t s : ℕ}, s ∈ mulSet n E t →
    ∃ l : List (ZMod n), l.length = t ∧ (∀ y ∈ l, ∃ i ∈ E, y = (i : ℕ)) ∧ l.sum = ((s : ℕ) : ZMod n)
  | 0, s, h => by
    simp only [mulSet, List.mem_singleton] at h
    exact ⟨[], rfl, by simp, by simp [h]⟩
  | t + 1, s, h => by
    simp only [mulSet, List.mem_filter, List.mem_range, List.any_eq_true, beq_iff_eq] at h
    obtain ⟨hs, a, ha, b, hb, hab⟩ := h
    obtain ⟨l, hl, hlE, hsum⟩ := mem_mulSet ha
    refine ⟨((b : ℕ) : ZMod n) :: l, by simp [hl], ?_, ?_⟩
    · intro y hy
      rcases List.mem_cons.1 hy with rfl | hy
      · exact ⟨b, hb, rfl⟩
      · exact hlE y hy
    · rw [List.sum_cons, hsum, ← (mod_eq_iff hs).1 hab]; push_cast; ring

/-- the point of the r8general system -/
def gpt (n : ℕ) (h x B : ℝ) (w u : ZMod n → ℝ) (Zl : List ℕ) (j : ℕ) : ℝ :=
  if j = 0 then h else if j = 1 then x else if j = 2 then B else
    if j < n + 2 then w ((j - 2 : ℕ) : ZMod n) else
      if j - (n + 2) < Zl.length then 1 - u ((Zl.getD (j - (n + 2)) 0 : ℕ) : ZMod n) else 0

theorem gpt_w {n : ℕ} {h x B : ℝ} {w u : ZMod n → ℝ} {Zl : List ℕ} {i : ℕ} (h1 : 1 ≤ i) (h2 : i < n) :
    gpt n h x B w u Zl (i + 2) = w (i : ℕ) := by
  unfold gpt
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega)]
  congr 2

theorem gpt_v {n : ℕ} {h x B : ℝ} {w u : ZMod n → ℝ} {Zl : List ℕ} {y : ℕ} (hy : y ∈ Zl) (hn : 1 ≤ n) :
    gpt n h x B w u Zl (n + 2 + Zl.idxOf y) = 1 - u (y : ℕ) := by
  have hlt : Zl.idxOf y < Zl.length := List.idxOf_lt_length_iff.2 hy
  unfold gpt
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega)]
  rw [show n + 2 + Zl.idxOf y - (n + 2) = Zl.idxOf y by omega, List.getD_eq_getElem _ _ hlt, List.getElem_idxOf]

theorem smallidx_low {n c0 m : ℕ} [NeZero n] (hnc : (n, c0) = (8, 4) ∨ (n, c0) = (9, 3) ∨ (n, c0) = (16, 4) ∨
      (n, c0) = (16, 8) ∨ (n, c0) = (18, 6)) (hm3 : 3 ≤ m) (hm6 : m ≤ 6)
    {h x S B : ℝ} {A Z K L : Finset (ZMod n)} {w u : ZMod n → ℝ}
    (T : TRows n ((c0 : ℕ) : ZMod n) h x S A Z K L w u) (hZ : Z.Nonempty)
    (hinj : (n = 16 ∨ n = 18) → c0 ≠ 8 → ∀ z ∈ Z, ∀ z' ∈ Z, z.val % (n / 2) = z'.val % (n / 2) → z = z')
    (hx : x ≤ 1 / 2) (hmh : (m : ℝ) ≤ h) (hhm : h ≤ m + 1) (hB0 : 0 ≤ B) (hB1 : B ≤ 1) (hBn : 1 ≤ n * B)
    (hB79 : m = 3 → 14 ≤ 79 * B) (hBq : m = 3 → 4 - h ≤ 4 * B) (hB138 : m = 3 → 28 - h ≤ 138 * B)
    (hBm1 : m ≠ 3 → h ≤ ((m : ℝ) + 1) * (m + 2) * B) (hBm2 : m ≠ 3 → (m : ℝ) + 1 - h ≤ (m + 1) * B) :
    S ≤ n * B := by
  have hcn : c0 < n := by
    simp only [Prod.mk.injEq] at hnc; omega
  have hn8 : 8 ≤ n := by
    simp only [Prod.mk.injEq] at hnc; omega
  have hx0 := T.x0
  have hm6R : (m : ℝ) ≤ 6 := by exact_mod_cast hm6
  have hm3R : (3 : ℝ) ≤ m := by exact_mod_cast hm3
  have hZL : Z ⊆ L := T.ZK.trans T.KL
  have hZA : Z ⊆ A := hZL.trans T.LA
  obtain ⟨z0, hz0, hzmin⟩ := Finset.exists_min_image Z u hZ
  have hw0 : ∀ i, 0 ≤ w i := fun i => by
    by_cases hi : i = 0
    · rw [hi, T.w0]
    · exact hx0.le.trans (T.wx i hi)
  set Zl := lst Z with hZl
  set Ll := lst L with hLl
  set kl := kPrime n c0 Zl Ll (mulSet n (0 :: Ll) (m - 3)) with hkl
  set K' : Finset (ZMod n) := if m = 3 then K else L.filter fun i => i.val ∈ kl with hK'
  have hEA : ∀ t : ℕ, ∀ s ∈ mulSet n (0 :: Ll) t, ∃ l : List (ZMod n), l.length = t ∧ (∀ y ∈ l, y ∈ A) ∧
      l.sum = ((s : ℕ) : ZMod n) := by
    intro t s hs
    obtain ⟨l, h1, h2, h3⟩ := mem_mulSet hs
    refine ⟨l, h1, fun y hy => ?_, h3⟩
    obtain ⟨i, hi, rfl⟩ := h2 y hy
    rcases List.mem_cons.1 hi with rfl | hi
    · simpa using T.A0
    · exact T.LA (mem_lst.1 hi).2
  -- the enlarged set `K'`
  have hKK' : K ⊆ K' := by
    intro k hk
    simp only [hK']
    split_ifs with h3
    · exact hk
    · refine Finset.mem_filter.2 ⟨T.KL hk, ?_⟩
      simp only [hkl, kPrime, List.mem_filter, Bool.not_eq_true', List.any_eq_false, beq_iff_eq]
      refine ⟨val_mem_lst.2 (T.KL hk), ?_⟩
      intro y hy hex
      simp only [List.any_eq_true, beq_iff_eq] at hex
      obtain ⟨j, hj, s, hs, hsum⟩ := hex
      obtain ⟨l, hl1, hl2, hl3⟩ := hEA _ s hs
      refine T.avk _ (mem_lst.1 hy).2 k hk _ (mem_lst.1 hj).2 l hl2 ?_ ?_
      · rw [hl1, Nat.cast_sub hm3]; push_cast; linarith
      · rw [hl3, ← (mod_eq_iff hcn).1 hsum]; push_cast; rw [ZMod.natCast_zmod_val]; ring
  have hK'L : K' ⊆ L := by
    simp only [hK']; split_ifs
    · exact T.KL
    · exact Finset.filter_subset _ _
  -- validity of the configuration
  have hlK : m ≠ 3 → lst K' = kl := fun h3 => by
    apply lst_unique
    · exact List.Pairwise.filter _ (lst_sorted L)
    · intro i
      rw [mem_lst]
      simp only [hK', if_neg h3, Finset.mem_filter]
      constructor
      · intro hi
        have hiL : i ∈ Ll := (List.mem_filter.1 hi).1
        have := mem_lst.1 hiL
        exact ⟨this.1, this.2, by rwa [ZMod.val_cast_of_lt this.1]⟩
      · rintro ⟨h1, _, h2⟩
        rwa [ZMod.val_cast_of_lt h1] at h2
  have av1 : ∀ y ∈ A, ∀ a ∈ Zl, ∀ b ∈ Zl, (a + b + y.val) % n ≠ c0 := by
    intro y hy a ha b hb hsum
    refine T.av2 _ (mem_lst.1 ha).2 _ (mem_lst.1 hb).2 [y] (by simpa using hy) (by simp; linarith) ?_
    rw [← (mod_eq_iff hcn).1 hsum]; push_cast; rw [ZMod.natCast_zmod_val]; simp
  have V : Valid n c0 m Zl z0.val (lst K') Ll := by
    refine
      { Zsort := lst_sorted _, Ksort := lst_sorted _, Lsort := lst_sorted _, zZ := val_mem_lst.2 hz0
        card1 := by rw [lst_length]; exact Finset.card_pos.2 hZ
        card2 := ?_
        inj := ?_
        zeroD := ?_
        ZL := fun y hy => mem_lst.2 ⟨(mem_lst.1 hy).1, hZL (mem_lst.1 hy).2⟩
        LD := fun y hy => ⟨(mem_lst.1 hy).1, fun a ha b hb => by
          have := av1 _ (T.LA (mem_lst.1 hy).2) a ha b hb
          rwa [ZMod.val_cast_of_lt (mem_lst.1 hy).1] at this⟩
        m3 := ?_
        m4 := ?_ }
    · rw [lst_length]
      have hdis : Disjoint Z (Z.image fun g => ((c0 : ℕ) : ZMod n) - g) := by
        rw [Finset.disjoint_left]
        intro a ha hm
        obtain ⟨g, hg, hga⟩ := Finset.mem_image.1 hm
        exact T.av2 a ha g hg [] (by simp) (by simp; linarith) (by rw [← hga, List.sum_nil]; abel)
      have hcd := (Finset.card_union_of_disjoint hdis).symm.trans_le (Finset.card_le_univ _)
      rw [ZMod.card, Finset.card_image_of_injective _ (fun a b hab => by simpa using hab)] at hcd
      omega
    · intro h1 h2
      refine (List.nodup_map_iff_inj_on ((lst_sorted Z).imp ne_of_lt)).2 ?_
      intro a ha b hb hab
      have ha' := mem_lst.1 ha
      have hb' := mem_lst.1 hb
      have := hinj h1 h2 _ ha'.2 _ hb'.2
        (by rw [ZMod.val_cast_of_lt ha'.1, ZMod.val_cast_of_lt hb'.1]; exact hab)
      have := congrArg ZMod.val this
      rwa [ZMod.val_cast_of_lt ha'.1, ZMod.val_cast_of_lt hb'.1] at this
    · intro a ha b hb hab
      have := av1 0 T.A0 a ha b hb
      rw [ZMod.val_zero, add_zero] at this
      exact this hab
    · intro h3
      have hKe : K' = K := by simp only [hK', if_pos h3]
      rw [hKe]
      refine ⟨fun y hy => mem_lst.2 ⟨(mem_lst.1 hy).1, T.ZK (mem_lst.1 hy).2⟩,
        fun y hy => mem_lst.2 ⟨(mem_lst.1 hy).1, T.KL (mem_lst.1 hy).2⟩, ?_⟩
      intro y hy k hk l hl hsum
      refine T.avk _ (mem_lst.1 hy).2 _ (mem_lst.1 hk).2 _ (mem_lst.1 hl).2 [] (by simp) (by simp; linarith) ?_
      rw [← (mod_eq_iff hcn).1 hsum]; push_cast; simp
    · intro h3
      refine ⟨?_, hlK h3⟩
      unfold hitZZ
      by_contra hc
      simp only [Bool.not_eq_false, List.any_eq_true, beq_iff_eq] at hc
      obtain ⟨a, ha, b, hb, s, hs, hsum⟩ := hc
      obtain ⟨l, hl1, hl2, hl3⟩ := hEA _ s hs
      refine T.av2 _ (mem_lst.1 ha).2 _ (mem_lst.1 hb).2 l hl2 ?_ ?_
      · rw [hl1, Nat.cast_sub (by omega)]; push_cast; linarith
      · rw [hl3, ← (mod_eq_iff hcn).1 hsum]; push_cast; ring
  have hAD : ∀ a ∈ A, a.val ∈ Dof n c0 Zl := fun a ha => mem_Dof.2 ⟨ZMod.val_lt a, inCZZ_false.2 (av1 a ha)⟩
  -- the point
  set C : Cfg := ⟨n, c0, m, Zl, Dof n c0 Zl, z0.val, lst K', Ll⟩ with hC
  set y := gpt n h x B w u Zl with hy
  have y0 : y 0 = h := rfl
  have y1 : y 1 = x := rfl
  have y2 : y 2 = B := rfl
  have yw : ∀ i, 1 ≤ i → i < n → y (i + 2) = w (i : ℕ) := fun i h1 h2 => gpt_w h1 h2
  have yv : ∀ i ∈ Zl, y (C.v i) = 1 - u (i : ℕ) := fun i hi => gpt_v hi (by omega)
  have hT : ∀ j k, Form.ev (wTerm C j k) y = k * w (j : ℕ) := by
    intro j k
    unfold wTerm Cfg.W
    have hcast : ((j % n : ℕ) : ZMod n) = (j : ℕ) := ZMod.natCast_mod j n
    by_cases h0 : j % n = 0
    · rw [if_pos (show j % C.n = 0 from h0)]
      rw [← hcast, h0, Nat.cast_zero, T.w0]; simp [Form.ev]
    · rw [if_neg (show ¬ j % C.n = 0 from h0)]
      simp only [Form.ev, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
      rw [show j % C.n = j % n from rfl, yw _ (by omega) (Nat.mod_lt _ (by omega)), hcast]
  have hsub : ∀ a : ℕ, ((C.sub a : ℕ) : ZMod n) = (c0 : ℕ) - (a : ℕ) := by
    intro a
    have : C.sub a = (c0 + n * (a + 1) - a) % n := rfl
    rw [this, ZMod.natCast_mod, Nat.cast_sub (by nlinarith)]
    push_cast; simp
  have hu0 : ∀ z ∈ Z, 0 ≤ u z := fun z hz => by
    have h1 := T.ub z hz
    have h2 : 0 ≤ bv x w z := by unfold bv; split_ifs; exacts [hx0.le, hw0 _]
    linarith
  have hgetZ : ∀ i, i < Zl.length → ((Zl.getD i 0 : ℕ) : ZMod n) ∈ Z := fun i hi => by
    rw [List.getD_eq_getElem _ _ hi]; exact (mem_lst.1 (List.getElem_mem hi)).2
  have hyn : ∀ j, 0 ≤ y j := by
    intro j; simp only [hy]; unfold gpt
    split_ifs with h1 h2 h3 h4 h5
    · linarith [T.h3]
    · exact hx0.le
    · exact hB0
    · exact hw0 _
    · linarith [T.u1 _ (hgetZ _ h5)]
    · exact le_rfl
  have hy8 : ∀ j, y j ≤ 8 := by
    intro j; simp only [hy]; unfold gpt
    split_ifs with h1 h2 h3 h4 h5
    · linarith
    · linarith
    · linarith
    · linarith [T.wcap ((j - 2 : ℕ) : ZMod n)]
    · linarith [hu0 _ (hgetZ _ h5)]
    · norm_num
  have hbv : ∀ i : ℕ, i ≠ 0 → i < n → bv x w (i : ℕ) = w (i : ℕ) := fun i h0 hi => by
    unfold bv; rw [if_neg]
    intro h; rw [ZMod.natCast_eq_zero_iff] at h
    exact h0 (Nat.eq_zero_of_dvd_of_lt h hi)
  have hcore := smallidx_core hnc hm3 hm6 V y hyn hy8 (by
    intro dd r hr
    cases dd with
    | hlo => cases hr; simp [Ineq.Holds, Form.ev, y0]; linarith
    | hhi => cases hr; simp [Ineq.Holds, Form.ev, y0]; linarith
    | xhalf => cases hr; simp [Ineq.Holds, Form.ev, y1]; linarith
    | bn => cases hr; simp [Ineq.Holds, Form.ev, y2]; linarith
    | b79 =>
      simp only [rowOf] at hr; split_ifs at hr with h3; cases hr
      simp [Ineq.Holds, Form.ev, y2]; linarith [hB79 h3]
    | bq =>
      simp only [rowOf] at hr; split_ifs at hr with h3; cases hr
      simp [Ineq.Holds, Form.ev, y0, y2]; linarith [hBq h3]
    | b138 =>
      simp only [rowOf] at hr; split_ifs at hr with h3; cases hr
      simp [Ineq.Holds, Form.ev, y0, y2]; linarith [hB138 h3]
    | bm1 =>
      simp only [rowOf] at hr; split_ifs at hr with h3; cases hr
      simp only [Ineq.Holds, Form.ev, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, y0, y2]
      push_cast; linarith [hBm1 h3]
    | bm2 =>
      simp only [rowOf] at hr; split_ifs at hr with h3; cases hr
      simp only [Ineq.Holds, Form.ev, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, y0, y2]
      push_cast; linarith [hBm2 h3]
    | xw i =>
      simp only [rowOf] at hr; split_ifs at hr with hi; cases hr
      simp only [Ineq.Holds, Form.ev, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, y1, yw i hi.1 hi.2]
      have := T.wx (i : ℕ) (fun h => by
        rw [ZMod.natCast_eq_zero_iff] at h
        have := Nat.le_of_dvd (by omega) h; omega)
      push_cast; linarith
    | wge i =>
      simp only [rowOf] at hr; split_ifs at hr with hi; cases hr
      simp only [Ineq.Holds, Form.ev, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, yw i hi.1 hi.2.1]
      have := T.wout (i : ℕ) (fun h => hi.2.2 (by
        have := hAD _ h
        rwa [ZMod.val_cast_of_lt hi.2.1] at this))
      push_cast; linarith
    | wle i =>
      simp only [rowOf] at hr; split_ifs at hr with hi; cases hr
      simp only [Ineq.Holds, Form.ev, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, yw i hi.1 hi.2.1]
      have := T.b1 (i : ℕ) (T.LA (mem_lst.1 hi.2.2).2)
      rw [hbv i (by omega) hi.2.1] at this
      push_cast; linarith
    | sub i j =>
      simp only [rowOf] at hr
      split_ifs at hr with hi h1 h2 h2
      all_goals cases hr
      all_goals have hs := T.wsub (i : ℕ) (j : ℕ)
      · subst h2
        rw [← Nat.cast_add, ← yw (i + i) (by omega) h1, ← yw i hi.1 (by omega)] at hs
        simp only [Ineq.Holds, Form.ev, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.cons_append,
          List.nil_append]
        push_cast; linarith
      · rw [← Nat.cast_add, ← yw (i + j) (by omega) h1, ← yw i hi.1 (by omega), ← yw j (by omega) (by omega)] at hs
        simp only [Ineq.Holds, Form.ev, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.cons_append,
          List.nil_append]
        push_cast; linarith
      · subst h2
        have e : ((i + i : ℕ) : ZMod n) = ((i + i - n : ℕ) : ZMod n) := by
          rw [Nat.cast_sub (by omega), ZMod.natCast_self, sub_zero]
        rw [← Nat.cast_add, e, ← yw (i + i - n) (by omega) (by omega), ← yw i hi.1 (by omega)] at hs
        simp only [Ineq.Holds, Form.ev, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.cons_append,
          List.nil_append]
        push_cast; linarith
      · have e : ((i + j : ℕ) : ZMod n) = ((i + j - n : ℕ) : ZMod n) := by
          rw [Nat.cast_sub (by omega), ZMod.natCast_self, sub_zero]
        rw [← Nat.cast_add, e, ← yw (i + j - n) (by omega) (by omega), ← yw i hi.1 (by omega),
          ← yw j (by omega) (by omega)] at hs
        simp only [Ineq.Holds, Form.ev, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.cons_append,
          List.nil_append]
        push_cast; linarith
    | vz i =>
      change rowOf C _ = some r at hr
      simp only [rowOf] at hr; split_ifs at hr with hi h1
      all_goals cases hr
      all_goals simp only [Ineq.Holds, Form.ev, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
      all_goals rw [yv i hi.1, yv z0.val (val_mem_lst.2 hz0), ZMod.natCast_zmod_val]
      all_goals have := hzmin _ (mem_lst.1 hi.1).2
      all_goals push_cast; linarith
    | vb i =>
      change rowOf C _ = some r at hr
      simp only [rowOf] at hr; split_ifs at hr with hi h1
      all_goals cases hr
      all_goals have hb := T.ub _ (mem_lst.1 hi).2
      · subst h1
        have : bv x w ((0 : ℕ) : ZMod n) = x := by simp [bv]
        rw [this] at hb
        simp only [Ineq.Holds, Form.ev, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, y1, yv 0 hi]
        push_cast at hb ⊢; linarith
      · rw [hbv i h1 (mem_lst.1 hi).1] at hb
        simp only [Ineq.Holds, Form.ev_append, hT]
        simp only [Form.ev, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, y1, yv i hi]
        push_cast; linarith
    | vpair i j =>
      change rowOf C _ = some r at hr
      simp only [rowOf] at hr; split_ifs at hr with hi h1
      all_goals cases hr
      all_goals have hb := T.uz _ (mem_lst.1 hi.1).2 _ (mem_lst.1 hi.2.1).2
      all_goals simp only [Ineq.Holds, Form.ev_append, hT, hsub]
      all_goals simp only [Form.ev, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, y0, y1, yv i hi.1,
        yv j hi.2.1]
      all_goals rw [sub_sub, ← Nat.cast_add] at hb
      · subst h1; push_cast at hb ⊢; linarith
      · push_cast at hb ⊢; linarith
    | vshift i s =>
      change rowOf C _ = some r at hr
      simp only [rowOf] at hr; split_ifs at hr with hi
      cases hr
      obtain ⟨hi1, hi2⟩ := hi
      unfold Cfg.shiftSet at hi2
      obtain ⟨a, ha, hi2⟩ := List.mem_flatMap.1 hi2
      obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hi2
      have haK : ((a : ℕ) : ZMod n) ∈ K := by
        by_cases h3 : m = 3
        · rw [if_pos (show C.m = 3 from h3)] at ha
          have := (mem_lst.1 (show a ∈ lst K' from ha)).2
          simpa only [hK', if_pos h3] using this
        · rw [if_neg (show ¬ C.m = 3 from h3)] at ha
          exact T.ZK (mem_lst.1 (show a ∈ lst Z from ha)).2
      have hb := T.wk _ (mem_lst.1 hi1).2 _ haK _ (mem_lst.1 (show j ∈ lst L from hj)).2
      simp only [Ineq.Holds, Form.ev_append, hT, hsub]
      simp only [Form.ev, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, y0, y1, yv i hi1]
      rw [show ((c0 : ℕ) : ZMod n) - (i : ℕ) - (a : ℕ) - (j : ℕ) = (c0 : ℕ) - ((i + a + j : ℕ) : ZMod n) by
        push_cast; ring] at hb
      push_cast at hb ⊢; linarith)
  -- evaluation of the goal
  have hscore := T.score
  have hb1 : ∀ i ∈ L, bv x w i ≤ 1 := fun i hi => T.b1 i (T.LA hi)
  have eK : ∑ i ∈ K, (1 - bv x w i) ≤ ∑ i ∈ K', (1 - bv x w i) :=
    Finset.sum_le_sum_of_subset_of_nonneg hKK' fun i hi _ => by linarith [hb1 i (hK'L hi)]
  have hAcard : A.card ≤ (Dof n c0 Zl).length := by
    rw [← lst_length A]
    exact (sublist_of_lt (lst_sorted A) (pairwise_Dof _ _ _) fun i hi => by
      have := mem_lst.1 hi
      have h2 := hAD _ this.2
      rwa [ZMod.val_cast_of_lt this.1] at h2).length_le
  have ev1 : Form.ev (C.Z.map fun y => (C.v y, (18 : ℤ))) y = 18 * ∑ z ∈ Z, (1 - u z) := by
    rw [ev_map, show C.Z = lst Z from rfl, List.map_congr_left (g := fun i : ℕ => ((18 : ℤ) : ℝ) * (1 - u (i : ℕ)))
      (fun i hi => by rw [yv i hi]), lst_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [ZMod.natCast_zmod_val]; push_cast; ring
  have ev2 : Form.ev ((C.L.filter (· ≠ 0)).map fun i => (i + 2, -6 * (2 + if i ∈ C.K then 1 else 0))) y
      - ((if 0 ∈ C.L then 6 * (2 + if 0 ∈ C.K then 1 else 0) else 0 : ℤ) : ℝ) * x =
      -12 * ∑ i ∈ L, bv x w i - 6 * ∑ i ∈ K', bv x w i := by
    have h0L : (0 ∈ C.L) ↔ (0 : ZMod n) ∈ L := by
      rw [← val_mem_lst, ZMod.val_zero]
    have h0K : (0 ∈ C.K) ↔ (0 : ZMod n) ∈ K' := by
      rw [← val_mem_lst, ZMod.val_zero]
    have hg : ∀ a ∈ L, (if decide (a.val ≠ 0) = true then
        (((-6 * (2 + if a.val ∈ C.K then 1 else 0)) : ℤ) : ℝ) * y (a.val + 2) else 0) =
        (-12 * bv x w a - 6 * (if a ∈ K' then bv x w a else 0)) +
          (if a = 0 then (12 + if a ∈ K' then 6 else 0) * x else 0) := by
      intro a _
      have hak : (a.val ∈ C.K) ↔ a ∈ K' := val_mem_lst
      by_cases h0 : a = 0
      · subst h0
        simp only [ZMod.val_zero, ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true, if_false, if_true, bv]
        split_ifs <;> ring
      · have hv0 : a.val ≠ 0 := fun h => h0 ((ZMod.val_eq_zero a).1 h)
        rw [if_pos (by simpa using hv0), if_neg h0, yw _ (by omega) (ZMod.val_lt a), ZMod.natCast_zmod_val]
        simp only [hak, bv, if_neg h0]
        split_ifs <;> push_cast <;> ring
    rw [ev_map, sum_map_filter, show C.L = lst L from rfl, lst_sum, Finset.sum_congr rfl hg,
      Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.sum_filter,
      Finset.filter_mem_eq_inter, Finset.inter_eq_right.2 hK'L, Finset.sum_ite_eq']
    have h0L' : (0 ∈ lst L) ↔ (0 : ZMod n) ∈ L := h0L
    simp only [h0L, h0L', h0K]
    split_ifs <;> push_cast <;> ring
  unfold goal const at hcore
  simp only [Form.ev_append, ev1] at hcore
  have ev3 := ev2
  rw [sub_eq_iff_eq_add] at ev3
  have e4 : Form.ev [(1, 8 * (C.L.length : ℤ) + C.D.length -
      (if 0 ∈ C.L then 6 * (2 + if 0 ∈ C.K then 1 else 0) else 0)), (2, -36 * (C.n : ℤ))] y =
      (8 * (L.card : ℝ) + (Dof n c0 Zl).length) * x -
        ((if 0 ∈ C.L then 6 * (2 + if 0 ∈ C.K then 1 else 0) else 0 : ℤ) : ℝ) * x - 36 * n * B := by
    simp only [Form.ev, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, y1, y2]
    rw [show C.L.length = L.card from lst_length L, show C.D = Dof n c0 Zl from rfl, show C.n = n from rfl]
    push_cast; ring
  rw [show C.L.length = L.card from lst_length L, show C.K.length = K'.card from lst_length K'] at hcore
  rw [ev3] at hcore
  rw [show C.L.length = L.card from lst_length L] at e4
  rw [e4] at hcore
  push_cast at hcore
  have hAx : (A.card : ℝ) * x ≤ ((Dof n c0 Zl).length : ℝ) * x :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast hAcard) hx0.le
  have sK : ∑ i ∈ K', (1 - bv x w i) = K'.card - ∑ i ∈ K', bv x w i := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one]
  have sL : ∑ i ∈ L, (1 - bv x w i) = L.card - ∑ i ∈ L, bv x w i := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one]
  rw [sK] at eK
  rw [sL] at hscore
  split_ifs at hcore <;> push_cast at hcore <;> nlinarith

end Shortcut.W8T.Model

#print axioms Shortcut.W8T.Model.smallidx_low
