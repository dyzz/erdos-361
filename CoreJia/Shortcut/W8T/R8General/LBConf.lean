module
public import Shortcut.W8T.R8General.LBReal
public import Shortcut.W8T.PG.CheckSound

@[expose] public section


/-! # W8T: the screens of Layer B are implied by the rows of a configuration

For a configuration `C` with the structural facts `Setting C` and a point `y ≥ 0` of its system `rowOf C`:
`6R = goal(y) + const ≤ F_B` (shift rows) and `6R ≤ F_A(μ_p)` for a vertex row `p` of a covering table
(Lemma 8.192 via `symm_price`); hence `leafOK = true` gives `6R ≤ 0` (`leaf_sound`). -/

set_option autoImplicit false
noncomputable section
open Finset

namespace Shortcut.W8T.R8General.LB
open Shortcut.W8T.Z Shortcut.W8T.R8General Shortcut.W8T.PG Bridge

/-! ## arithmetic of `Cfg.sub` -/

theorem sub_eq_iff {n c a i : ℕ} (hn : 0 < n) (hi : i < n) (hc : c < n) :
    (c + n * (a + 1) - a) % n = i ↔ (a + i) % n = c := by
  have hle : a ≤ c + n * (a + 1) := by nlinarith
  have hcast : (((c + n * (a + 1) - a : ℕ)) : ℤ) = ((c : ℤ) - a) + n * (a + 1) := by
    rw [Nat.cast_sub hle]; push_cast; ring
  have hn' : (0 : ℤ) < n := by exact_mod_cast hn
  have hi' : ((i : ℤ)) % n = i := Int.emod_eq_of_lt (by positivity) (by exact_mod_cast hi)
  have hc' : ((c : ℤ)) % n = c := Int.emod_eq_of_lt (by positivity) (by exact_mod_cast hc)
  have L : (c + n * (a + 1) - a) % n = i ↔ ((c : ℤ) - a) % n = (i : ℤ) % n := by
    rw [hi']
    constructor
    · intro h
      have h1 : (((c + n * (a + 1) - a : ℕ)) : ℤ) % n = i := by exact_mod_cast h
      rwa [hcast, Int.add_mul_emod_self_left] at h1
    · intro h
      have h1 : (((c + n * (a + 1) - a : ℕ)) : ℤ) % n = i := by rwa [hcast, Int.add_mul_emod_self_left]
      exact_mod_cast h1
  have R : (a + i) % n = c ↔ ((a : ℤ) + i) % n = (c : ℤ) % n := by
    rw [hc']
    constructor
    · intro h; exact_mod_cast h
    · intro h; exact_mod_cast h
  rw [L, R, Int.emod_eq_emod_iff_emod_sub_eq_zero, Int.emod_eq_emod_iff_emod_sub_eq_zero]
  simp only [← Int.dvd_iff_emod_eq_zero]
  have : ((a : ℤ) + i - c) = -((c : ℤ) - a - i) := by ring
  rw [this, dvd_neg]


/-- `tau` is the class of `c - 2z` -/
theorem tau_eq {n c z : ℕ} (hn : 0 < n) (hc : c < n) (hz : z < n) :
    (c + n * (z + z + 1) - (z + z)) % n = tau n c z := by
  refine (sub_eq_iff hn (by unfold tau; exact Nat.mod_lt _ hn) hc).mpr ?_
  unfold tau
  have hle : 2 * z ≤ c + 2 * n := by omega
  have : z + z + (c + 2 * n - 2 * z) = c + n * 2 := by omega
  rw [Nat.add_mod_mod, this, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hc]

/-! ## sums -/

theorem list_sum_range {M : Type*} [AddCommMonoid M] (n : ℕ) (f : ℕ → M) :
    ((List.range n).map f).sum = ∑ i ∈ range n, f i := by
  induction n with
  | zero => simp
  | succ n ih => rw [List.range_succ, List.map_append, List.sum_append, ih, Finset.sum_range_succ]; simp

theorem list_sum_nodup {M : Type*} [AddCommMonoid M] {n : ℕ} {l : List ℕ} (hl : l.Nodup) (hn : ∀ i ∈ l, i < n)
    (f : ℕ → M) : (l.map f).sum = ∑ i ∈ range n, if i ∈ l then f i else 0 := by
  rw [← List.sum_toFinset f hl, ← Finset.sum_filter]
  congr 1
  ext i
  simp only [List.mem_toFinset, Finset.mem_filter, Finset.mem_range]
  exact ⟨fun h => ⟨hn i h, h⟩, fun h => h.2⟩

theorem length_eq_sum {n : ℕ} {l : List ℕ} (hl : l.Nodup) (hn : ∀ i ∈ l, i < n) :
    (l.length : ℝ) = ∑ i ∈ range n, if i ∈ l then (1 : ℝ) else 0 := by
  have := list_sum_nodup hl hn (fun _ => (1 : ℝ))
  simpa using this


/-! ## the rows -/

/-- structural facts about a configuration -/
structure Setting (C : Cfg) : Prop where
  npos : 0 < C.n
  cn : C.c < C.n
  m3 : 3 ≤ C.m
  Znd : C.Z.Nodup
  Knd : C.K.Nodup
  Lnd : C.L.Nodup
  Zn : ∀ i ∈ C.Z, i < C.n
  Ln : ∀ i ∈ C.L, i < C.n
  KL : ∀ i ∈ C.K, i ∈ C.L
  zZ : C.z ∈ C.Z
  zz : (C.z + C.z) % C.n ≠ C.c

/-- `y` satisfies every row of `C` -/
def Rows (C : Cfg) (y : ℕ → ℝ) : Prop := ∀ d r, rowOf C d = some r → r.Holds y

/-- birth costs `b_0 = x`, `b_i = w_i` -/
def bb (y : ℕ → ℝ) (i : ℕ) : ℝ := if i = 0 then y 1 else y (i + 2)

/-- the subadditive cost `w_0 = 0`, `w_i` -/
def ww (y : ℕ → ℝ) (i : ℕ) : ℝ := if i = 0 then 0 else y (i + 2)

section rows
variable {C : Cfg} {y : ℕ → ℝ} (S : Setting C) (hr : Rows C y)
include hr

theorem row_hlo : (C.m : ℝ) ≤ y 0 := by
  have := hr .hlo _ rfl; simp [Ineq.Holds, Form.ev] at this; linarith

theorem row_hhi : y 0 ≤ C.m + 1 := by
  have := hr .hhi _ rfl; simp [Ineq.Holds, Form.ev] at this; linarith

theorem row_x : 2 * y 1 ≤ 1 := by
  have := hr .xhalf _ rfl; simp [Ineq.Holds, Form.ev] at this; linarith

theorem row_b3 (h3 : C.m = 3) : 14 ≤ 79 * y 2 ∧ 4 ≤ y 0 + 4 * y 2 := by
  have h1 := hr .b79 _ (by simp [rowOf, h3]; rfl)
  have h2 := hr .bq _ (by simp [rowOf, h3]; rfl)
  simp [Ineq.Holds, Form.ev] at h1 h2
  constructor <;> linarith

theorem row_b4 (h3 : C.m ≠ 3) :
    y 0 ≤ ((C.m : ℝ) + 1) * ((C.m : ℝ) + 2) * y 2 ∧ (C.m : ℝ) + 1 ≤ y 0 + ((C.m : ℝ) + 1) * y 2 := by
  have h1 := hr .bm1 _ (by simp [rowOf, h3]; rfl)
  have h2 := hr .bm2 _ (by simp [rowOf, h3]; rfl)
  simp [Ineq.Holds, Form.ev] at h1 h2
  constructor <;> nlinarith

theorem row_xw {i : ℕ} (h1 : 1 ≤ i) (h2 : i < C.n) : y 1 ≤ y (i + 2) := by
  have := hr (.xw i) _ (by simp [rowOf, h1, h2]; rfl); simp [Ineq.Holds, Form.ev] at this; linarith

theorem row_vz {q : ℕ} (hq : q ∈ C.Z) : y (C.v q) ≤ y (C.v C.z) := by
  by_cases hqz : q = C.z
  · rw [hqz]
  · have := hr (.vz q) _ (by simp [rowOf, hq, hqz]; rfl)
    simp only [Ineq.Holds] at this
    split_ifs at this <;> simp [Form.ev] at this <;> linarith

theorem row_v1 (S : Setting C) : y (C.v C.z) ≤ 1 - 3 * y 1 / 2 := by
  by_cases hz : C.z = 0
  · have hz' : (0 : ℕ) ∈ C.Z := hz ▸ S.zZ
    have := hr (.vb C.z) ⟨[(1, 3), (C.v C.z, 2)], 2⟩ (by simp [rowOf, hz, hz'])
    simp [Ineq.Holds, Form.ev] at this; linarith
  · have := hr (.vb C.z) ⟨[(1, 1)] ++ wTerm C C.z 2 ++ [(C.v C.z, 2)], 2⟩ (by simp [rowOf, S.zZ, hz])
    have hzn : C.z < C.n := S.Zn _ S.zZ
    have hx := row_xw hr (i := C.z) (by omega) hzn
    simp [Ineq.Holds, Form.ev, wTerm, Cfg.W, Nat.mod_eq_of_lt hzn, hz] at this
    linarith

omit hr in
theorem ww_nonneg (hy0 : ∀ j, 0 ≤ y j) (i : ℕ) : 0 ≤ ww y i := by
  unfold ww; split_ifs; exact le_rfl; exact hy0 _

theorem row_sub_le {i j : ℕ} (h1 : 1 ≤ i) (hij : i ≤ j) (hj : j < C.n) (hne : i + j ≠ C.n) :
    ww y ((i + j) % C.n) ≤ ww y i + ww y j := by
  have hi0 : i ≠ 0 := by omega
  have hj0 : j ≠ 0 := by omega
  have hc : 1 ≤ i ∧ i ≤ j ∧ j < C.n ∧ i + j ≠ C.n := ⟨h1, hij, hj, hne⟩
  simp only [ww, hi0, hj0, if_false]
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · rw [Nat.mod_eq_of_lt hlt, if_neg (by omega)]
    by_cases he : i = j
    · subst he
      have := hr (.sub i i) ⟨[(i + 2, -2)] ++ [(i + i + 2, 1)], 0⟩ (by simp [rowOf, hc, hlt])
      simp [Ineq.Holds, Form.ev] at this; linarith
    · have := hr (.sub i j) ⟨[(i + 2, -1), (j + 2, -1)] ++ [(i + j + 2, 1)], 0⟩ (by simp [rowOf, hc, hlt, he])
      simp [Ineq.Holds, Form.ev] at this; linarith
  · have hm : (i + j) % C.n = i + j - C.n := by
      rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
    rw [hm, if_neg (by omega)]
    have hnl : ¬ i + j < C.n := by omega
    by_cases he : i = j
    · subst he
      have := hr (.sub i i) ⟨[(i + i - C.n + 2, 1)] ++ [(i + 2, -2)], 0⟩ (by simp [rowOf, hc, hnl])
      simp [Ineq.Holds, Form.ev] at this; linarith
    · have := hr (.sub i j) ⟨[(i + j - C.n + 2, 1)] ++ [(i + 2, -1), (j + 2, -1)], 0⟩
        (by simp [rowOf, hc, hnl, he])
      simp [Ineq.Holds, Form.ev] at this; linarith

theorem row_sub (hy0 : ∀ j, 0 ≤ y j) : ∀ i < C.n, ∀ j < C.n, ww y ((i + j) % C.n) ≤ ww y i + ww y j := by
  have key : ∀ i < C.n, ∀ j < C.n, i ≤ j → ww y ((i + j) % C.n) ≤ ww y i + ww y j := by
    intro i hi j hj hij
    by_cases h0 : i = 0
    · subst h0; simp [Nat.mod_eq_of_lt hj, ww]
    by_cases hn : i + j = C.n
    · rw [hn, Nat.mod_self]
      have a1 := ww_nonneg hy0 i
      have a2 := ww_nonneg hy0 j
      simp only [ww] at a1 a2 ⊢
      simp only [if_true]
      linarith
    exact row_sub_le hr (by omega) hij hj hn
  intro i hi j hj
  rcases le_total i j with h | h
  · exact key i hi j hj h
  · rw [add_comm i j, add_comm (ww y i)]; exact key j hj i hi h

omit hr in
theorem tau_ne (S : Setting C) : tau C.n C.c C.z ≠ 0 := by
  intro h0
  have hzn : C.z < C.n := S.Zn _ S.zZ
  have := (sub_eq_iff (a := C.z + C.z) S.npos S.npos S.cn).mp (by rw [tau_eq S.npos S.cn hzn, h0])
  exact S.zz (by simpa using this)

theorem row_vpair (S : Setting C) : y 0 + y 1 - 2 + 2 * y (C.v C.z) ≤ ww y (tau C.n C.c C.z) := by
  have hzn : C.z < C.n := S.Zn _ S.zZ
  have hτ : C.sub (C.z + C.z) = tau C.n C.c C.z := tau_eq S.npos S.cn hzn
  have h0 := tau_ne S
  have hτn : tau C.n C.c C.z < C.n := Nat.mod_lt _ S.npos
  have := hr (.vpair C.z C.z) ⟨[(0, 1), (1, 1)] ++ wTerm C (C.sub (C.z + C.z)) (-1) ++ [(C.v C.z, 2)], 2⟩
    (by simp [rowOf, S.zZ])
  rw [hτ] at this
  simp [Ineq.Holds, Form.ev, wTerm, Cfg.W, Nat.mod_eq_of_lt hτn, h0] at this
  simp only [ww, h0, if_false]
  linarith

theorem row_vshift (S : Setting C) (hy0 : ∀ j, 0 ≤ y j) {s : ℕ} (hs : s < C.n) (hE : inE C.n C.c C.m C.z C.Z C.K C.L s = true) :
    y 0 + y 1 - 3 + y (C.v C.z) ≤ bb y s := by
  unfold inE at hE
  obtain ⟨k, hk, hk'⟩ := List.any_eq_true.mp hE
  obtain ⟨j, hj, hj'⟩ := List.any_eq_true.mp hk'
  have hsub : C.sub (C.z + k + j) = s :=
    (sub_eq_iff S.npos hs S.cn).mpr (by simpa using hj')
  have hmem : s ∈ C.shiftSet C.z := by
    unfold Cfg.shiftSet
    exact List.mem_flatMap.mpr ⟨k, hk, List.mem_map.mpr ⟨j, hj, hsub⟩⟩
  have := hr (.vshift C.z s) ⟨[(0, 1), (1, 1)] ++ wTerm C s (-1) ++ [(C.v C.z, 1)], 3⟩
    (by simp [rowOf, S.zZ, hmem])
  by_cases h0 : s = 0
  · subst h0
    simp [Ineq.Holds, Form.ev, wTerm, Cfg.W] at this
    simp only [bb, if_true]
    linarith [hy0 1]
  · simp [Ineq.Holds, Form.ev, wTerm, Cfg.W, Nat.mod_eq_of_lt hs, h0] at this
    simp only [bb, h0, if_false]
    linarith

end rows


/-! ## the goal -/

theorem aK_cast {K L : List ℕ} (hKL : ∀ i ∈ K, i ∈ L) (i : ℕ) :
    (aK K L i : ℝ) = if i ∈ L then 2 + (if i ∈ K then 1 else 0) else 0 := by
  unfold aK
  by_cases hL : i ∈ L
  · by_cases hK : i ∈ K <;> simp [hL, hK]; ring
  · have hK : i ∉ K := fun h => hL (hKL i h)
    simp [hL, hK]

theorem goal_eq {C : Cfg} (S : Setting C) (y : ℕ → ℝ) :
    (goal C).ev y + (const C : ℝ) =
      6 * ((C.K.length : ℝ) + 2 * C.L.length) - 36 * C.n * y 2 + (8 * (C.L.length : ℝ) + C.D.length) * y 1
      - 6 * ∑ i ∈ range C.n, (aK C.K C.L i : ℝ) * bb y i + 18 * (C.Z.map fun q => y (C.v q)).sum := by
  have hF := list_sum_nodup (S.Lnd.filter (fun i => decide (i ≠ 0))) (fun i hi => S.Ln i (List.mem_of_mem_filter hi))
    (fun i => (2 + (if i ∈ C.K then (1:ℝ) else 0)) * y (i + 2))
  have hsum : ∑ i ∈ range C.n, (aK C.K C.L i : ℝ) * bb y i =
      ((C.L.filter (fun i => decide (i ≠ 0))).map fun i => (2 + (if i ∈ C.K then (1:ℝ) else 0)) * y (i + 2)).sum +
      (if 0 ∈ C.L then (2 + (if 0 ∈ C.K then (1:ℝ) else 0)) * y 1 else 0) := by
    rw [hF]
    have h0 : (0:ℕ) ∈ range C.n := Finset.mem_range.mpr S.npos
    have e : (if 0 ∈ C.L then (2 + (if 0 ∈ C.K then (1:ℝ) else 0)) * y 1 else 0) =
        ∑ i ∈ range C.n, if i = 0 then (if 0 ∈ C.L then (2 + (if 0 ∈ C.K then (1:ℝ) else 0)) * y 1 else 0) else 0 := by
      rw [Finset.sum_ite_eq' (range C.n) 0]; simp [h0]
    rw [e, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [aK_cast S.KL]
    by_cases hi : i = 0
    · subst hi; simp [bb]
    · simp only [bb, hi, if_false, List.mem_filter, decide_eq_true_eq, ne_eq, not_false_eq_true, and_true]
      split_ifs <;> simp_all
  rw [hsum]
  unfold goal const
  rw [Form.ev_append, Form.ev_append]
  simp only [Form.ev, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.map_map]
  have hZ : (C.Z.map ((fun p : ℕ × ℤ => (p.2 : ℝ) * y p.1) ∘ fun q => (C.v q, (18 : ℤ)))).sum =
      18 * (C.Z.map fun q => y (C.v q)).sum := by
    rw [← List.sum_map_mul_left]; congr 1
  have hL : ((C.L.filter (fun i => decide (i ≠ 0))).map ((fun p : ℕ × ℤ => (p.2 : ℝ) * y p.1) ∘
      fun i => (i + 2, -6 * (2 + if i ∈ C.K then 1 else 0)))).sum =
      -6 * ((C.L.filter (fun i => decide (i ≠ 0))).map fun i => (2 + (if i ∈ C.K then (1:ℝ) else 0)) * y (i + 2)).sum := by
    rw [← List.sum_map_mul_left]; congr 1; apply List.map_congr_left; intro i _
    simp only [Function.comp]; split_ifs <;> push_cast <;> ring
  rw [hZ, hL]
  split_ifs <;> push_cast <;> ring


theorem list_filter_range {M : Type*} [AddCommMonoid M] (n : ℕ) (q : ℕ → Bool) (f : ℕ → M) :
    (((List.range n).filter q).map f).sum = ∑ i ∈ range n, if q i = true then f i else 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.filter_append, List.map_append, List.sum_append, ih, Finset.sum_range_succ]
    by_cases h : q n = true <;> simp [List.filter, h]

theorem sum_aK {C : Cfg} (S : Setting C) :
    ∑ i ∈ range C.n, (aK C.K C.L i : ℝ) = (C.K.length : ℝ) + 2 * C.L.length := by
  have hK := length_eq_sum S.Knd (fun i hi => S.Ln i (S.KL i hi))
  have hL := length_eq_sum S.Lnd S.Ln
  rw [hK, hL, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl; intro i _
  unfold aK; split_ifs <;> simp_all <;> norm_num

/-- the shift bound: `Σ a_i b_i ≥ (k+2l)x + g(h - 3 + v_z)` -/
theorem boundB {C : Cfg} (S : Setting C) {y : ℕ → ℝ} (hy0 : ∀ j, 0 ≤ y j) (hr : Rows C y) :
    ((C.K.length : ℝ) + 2 * C.L.length) * y 1 +
      (gE C.n C.c C.m C.z C.Z C.K C.L : ℝ) * (y 0 - 3 + y (C.v C.z)) ≤
    ∑ i ∈ range C.n, (aK C.K C.L i : ℝ) * bb y i := by
  rw [← sum_aK S]
  unfold gE
  push_cast
  rw [List.map_map, list_filter_range, Finset.sum_mul, Finset.sum_mul, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i hi
  have hin := Finset.mem_range.mp hi
  have ha : (0 : ℝ) ≤ aK C.K C.L i := Nat.cast_nonneg _
  have hx : y 1 ≤ bb y i := by
    unfold bb; split_ifs with h0
    · exact le_rfl
    · exact row_xw hr (by omega) hin
  split_ifs with hc
  · simp only [Bool.and_eq_true] at hc
    have := row_vshift hr S hy0 hin hc.2
    simp only [Function.comp]
    nlinarith
  · nlinarith

/-- the symmetrized bound: `Σ a_i b_i ≥ a_0 x + Yμ_p` for a row `p` of a covering table -/
theorem boundA {C : Cfg} (S : Setting C) {y : ℕ → ℝ} (hy0 : ∀ j, 0 ≤ y j) (hr : Rows C y) {tab : List Chk.Row}
    (hcov : Covers C.n (tau C.n C.c C.z) tab) :
    ∃ p ∈ tab, (aK C.K C.L 0 : ℝ) * y 1 + (y 0 + y 1 - 2 + 2 * y (C.v C.z)) * ((price C.n C.K C.L p : ℚ) : ℝ) ≤
      ∑ i ∈ range C.n, (aK C.K C.L i : ℝ) * bb y i := by
  have hm : (3 : ℝ) ≤ C.m := by exact_mod_cast S.m3
  have hY : 0 < y 0 + y 1 - 2 + 2 * y (C.v C.z) := by
    linarith [row_hlo hr, hy0 1, hy0 (C.v C.z)]
  set d : ℕ → ℝ := fun i => if i = 0 then 0 else (aK C.K C.L i : ℝ) with hd
  obtain ⟨p, hp, hle⟩ := symm_price S.npos (Nat.mod_lt _ S.npos) (ww y) (by simp [ww])
    (fun i _ => ww_nonneg hy0 i) (row_sub hr hy0) hY (row_vpair hr S) hcov d
    (fun i _ => by simp only [hd]; split_ifs; exact le_rfl; exact Nat.cast_nonneg _)
  refine ⟨p, hp, ?_⟩
  have hprice : ((price C.n C.K C.L p : ℚ) : ℝ) = ∑ i ∈ range C.n, d i * ((Chk.rowVal p i : ℚ) : ℝ) := by
    unfold price
    rw [Rat.cast_list_sum, List.map_map, list_sum_range]
    apply Finset.sum_congr rfl; intro i _
    simp only [Function.comp, hd]; split_ifs <;> push_cast <;> ring
  have hsplit : ∑ i ∈ range C.n, (aK C.K C.L i : ℝ) * bb y i =
      (aK C.K C.L 0 : ℝ) * y 1 + ∑ i ∈ range C.n, d i * ww y i := by
    have h0 : (0:ℕ) ∈ range C.n := Finset.mem_range.mpr S.npos
    have e : (aK C.K C.L 0 : ℝ) * y 1 = ∑ i ∈ range C.n, if i = 0 then (aK C.K C.L 0 : ℝ) * y 1 else 0 := by
      rw [Finset.sum_ite_eq' (range C.n) 0]; simp [h0]
    rw [e, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro i _
    by_cases hi : i = 0
    · subst hi; simp [bb, ww, hd]
    · simp [bb, ww, hd, hi]
  rw [hprice, hsplit]
  linarith


theorem reg_of_rows {C : Cfg} (S : Setting C) {y : ℕ → ℝ} (hy0 : ∀ j, 0 ≤ y j) (hr : Rows C y) :
    Reg C.m (y 0) (y 1) (y (C.v C.z)) (y 2) :=
  ⟨row_hlo hr, row_hhi hr, hy0 1, row_x hr, hy0 _, row_v1 hr S, fun h3 => row_b3 hr h3, fun h3 => row_b4 hr h3⟩

theorem vsum_le {C : Cfg} (S : Setting C) {y : ℕ → ℝ} (hr : Rows C y) :
    (C.Z.map fun q => y (C.v q)).sum ≤ C.Z.length * y (C.v C.z) := by
  have := List.sum_le_card_nsmul (C.Z.map fun q => y (C.v q)) (y (C.v C.z))
    (fun a ha => by obtain ⟨q, hq, rfl⟩ := List.mem_map.mp ha; exact row_vz hr hq)
  simpa using this

/-- the leaf test is sound: `leafOK = true` gives `6R ≤ 0` -/
theorem leaf_sound {C : Cfg} (S : Setting C) {y : ℕ → ℝ} (hy0 : ∀ j, 0 ≤ y j) (hy8 : ∀ j, y j ≤ 8)
    (hr : Rows C y) {tab : List Chk.Row} (hcov : Covers C.n (tau C.n C.c C.z) tab) {mp : CMap}
    {Kl Ll : List ℕ} (hK : canon C.n Kl = C.K) (hL : canon C.n Ll = C.L)
    (hleaf : leafOK C.n C.c C.m tab mp C.Z C.D C.z Kl Ll = true) : (goal C).ev y + (const C : ℝ) ≤ 0 := by
  unfold leafOK at hleaf
  simp only [hK, hL, iprice_eq, Bool.or_eq_true] at hleaf
  rcases Or.symm hleaf with hs | hc
  · unfold screenOK at hs
    obtain ⟨θ, -, hθ⟩ := List.any_eq_true.mp hs
    simp only [thetaOK, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_map] at hθ
    obtain ⟨⟨hθ0, hθ1⟩, hall⟩ := hθ
    obtain ⟨p, hp, hA⟩ := boundA S hy0 hr hcov
    have hB := boundB S hy0 hr
    have hmin : Chk.minRow tab (price C.n C.K C.L) ≤ price C.n C.K C.L p := CheckSound.minRow_le hp
    have hminR : ((Chk.minRow tab (price C.n C.K C.L) : ℚ) : ℝ) ≤ ((price C.n C.K C.L p : ℚ) : ℝ) := by
      exact_mod_cast hmin
    have G := goal_eq S y
    have hZ := vsum_le S hr
    have R := reg_of_rows S hy0 hr
    set h := y 0; set x := y 1; set B := y 2; set v := y (C.v C.z)
    set μ : ℝ := ((Chk.minRow tab (price C.n C.K C.L) : ℚ) : ℝ)
    set μp : ℝ := ((price C.n C.K C.L p : ℚ) : ℝ)
    set sA := ∑ i ∈ range C.n, (aK C.K C.L i : ℝ) * bb y i
    set s : ℝ := (C.K.length : ℝ) + 2 * C.L.length
    set g : ℝ := (gE C.n C.c C.m C.z C.Z C.K C.L : ℝ)
    set a0 : ℝ := (aK C.K C.L 0 : ℝ)
    set l : ℝ := (C.L.length : ℝ)
    set d : ℝ := (C.D.length : ℝ)
    set t : ℝ := (C.Z.length : ℝ)
    set nn : ℝ := (C.n : ℝ)
    have hθ0' : (0:ℝ) ≤ ((θ : ℚ) : ℝ) := by exact_mod_cast hθ0
    have hθ1' : ((θ : ℚ) : ℝ) ≤ 1 := by exact_mod_cast hθ1
    set θr : ℝ := ((θ : ℚ) : ℝ)
    have hm : (3 : ℝ) ≤ C.m := by exact_mod_cast S.m3
    have hY : 0 ≤ h + x - 2 + 2 * v := by linarith [R.hlo, R.x0, R.v0]
    have hAμ : a0 * x + (h + x - 2 + 2 * v) * μ ≤ sA := by
      have := mul_le_mul_of_nonneg_left hminR hY; linarith
    have hcomb : (1 - θr) * (a0 * x + (h + x - 2 + 2 * v) * μ) + θr * (s * x + g * (h - 3 + v)) ≤ sA := by
      have e1 := mul_le_mul_of_nonneg_left hAμ (by linarith : (0:ℝ) ≤ 1 - θr)
      have e2 := mul_le_mul_of_nonneg_left hB hθ0'
      nlinarith
    have hreg := region_le S.m3
      ((1 - θr) * (6 * s + 12 * μ) + θr * (6 * s + 18 * g)) ((1 - θr) * (-6 * μ) + θr * (-6 * g))
      ((1 - θr) * (8 * l + d - 6 * a0 - 6 * μ) + θr * (8 * l + d - 6 * s))
      ((1 - θr) * (18 * t - 12 * μ) + θr * (18 * t - 6 * g)) (-36 * nn) (by
        have : (0:ℝ) ≤ nn := Nat.cast_nonneg _
        linarith) (by
        intro k hk
        have := hall _ ⟨k, hk, rfl⟩
        have hc : (((1 - θ) * FA C.n C.Z C.D C.K C.L (Chk.minRow tab (price C.n C.K C.L)) k +
            θ * FB C.n C.c C.m C.z C.Z C.D C.K C.L k : ℚ) : ℝ) ≤ 0 := by exact_mod_cast this
        refine le_of_eq_of_le ?_ hc
        unfold affC FA FB FBpre base
        push_cast
        ring) R
    rw [G]
    nlinarith
  · split at hc
    · exact dcheck_sound hc y hy0 (fun u hu j => by cases hu; exact_mod_cast hy8 j) hr
    · exact absurd hc (by simp)

end Shortcut.W8T.R8General.LB
