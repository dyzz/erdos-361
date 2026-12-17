module
public import Shortcut.W8T.Model.Threshold

@[expose] public section


/-!
# Class rows with the threshold sets on `ZMod n` (common input of `prop:cj-smallidx` and `lem:cj-doubleprime`)

`TRows n c h x S A Z K L w u`: the facts about a subgroup `H ∋ σ` of index `n` used in both proofs, in units of `d`
(`h = 1/d`, `x = a/d`, `S = n·score/d`), transported to `ZMod n` by an isomorphism `Q ⧸ H ≃+ ZMod n`:
`A`/`Z` the active/half-full classes, `K ⊆ L` the threshold sets of `lem:cj-threshold`, `w` the arrival times
(capped at `h + x`, `w 0 = 0`), `u` the half times, `bv x w` the births. `trows` builds it from a `Clock`, `d ≤ 1/3`.
-/

set_option autoImplicit false

noncomputable section

open MeasureTheory Set Finset
open scoped Classical

namespace Shortcut.W8T.Model
open Erdos361.Final Erdos361.W0Contract Shortcut.W8LOW.Low Shortcut.W8LOW.W8

structure TRows (n : ℕ) [NeZero n] (c : ZMod n) (h x S : ℝ) (A Z K L : Finset (ZMod n)) (w u : ZMod n → ℝ) :
    Prop where
  h3 : 3 ≤ h
  x0 : 0 < x
  x1 : x ≤ 1
  w0 : w 0 = 0
  wx : ∀ i, i ≠ 0 → x ≤ w i
  wcap : ∀ i, w i ≤ h + x
  wsub : ∀ i j, w (i + j) ≤ w i + w j
  wout : ∀ i, i ∉ A → 1 ≤ w i
  b1 : ∀ i ∈ A, bv x w i ≤ 1
  A0 : (0 : ZMod n) ∈ A
  ZK : Z ⊆ K
  KL : K ⊆ L
  LA : L ⊆ A
  u1 : ∀ z ∈ Z, u z ≤ 1
  ub : ∀ z ∈ Z, bv x w z + x / 2 ≤ u z
  uz : ∀ z ∈ Z, ∀ z' ∈ Z, h + x ≤ u z + u z' + w (c - z - z')
  /-- `c ∉ 2Z + (k-2)A` for `k ≤ h` -/
  av2 : ∀ z ∈ Z, ∀ z' ∈ Z, ∀ l : List (ZMod n), (∀ y ∈ l, y ∈ A) → (l.length : ℝ) + 2 ≤ h → z + z' + l.sum ≠ c
  /-- shifted threshold avoidance in terms of arrival times -/
  wk : ∀ z ∈ Z, ∀ i ∈ K, ∀ j ∈ L, h + x - 2 - u z ≤ w (c - z - i - j)
  /-- `c ∉ Z + K + L + (k-3)A` for `k ≤ h` -/
  avk : ∀ z ∈ Z, ∀ i ∈ K, ∀ j ∈ L, ∀ l : List (ZMod n), (∀ y ∈ l, y ∈ A) → (l.length : ℝ) + 3 ≤ h →
    z + i + j + l.sum ≠ c
  score : S ≤ (∑ i ∈ K, (1 - bv x w i)) / 6 + (∑ i ∈ L, (1 - bv x w i)) / 3 + (L.card : ℝ) * x / 4 +
    ((A.card : ℝ) - L.card) * x / 36 + (∑ z ∈ Z, (1 - u z)) / 2

variable {Q : Type*} [Fintype Q] [AddCommGroup Q]
variable {Ω : Q → Set ℝ} {ν σ : Q} {a d : ℝ} {H : AddSubgroup Q}

/-- the threshold sets -/
def thrZ {n : ℕ} [NeZero n] (Ω : Q → Set ℝ) (a d : ℝ) (H : AddSubgroup Q) (e : (Q ⧸ H) ≃+ ZMod n) (t : ℝ) :
    Finset (ZMod n) := (actZ Ω d H e).filter fun i => t < occ Ω a d H (e.symm i)

theorem avoid_shift_list (C : Clock Ω ν σ a d) (hσH : σ ∈ H) (hd3 : d ≤ 1 / 3) {ξ : ℝ} (hξ : 1 / 3 < ξ)
    {z y w : Q ⧸ H} (hz : HalfFull Ω a d H z) (hyA : Active Ω d H y) (hwA : Active Ω d H w)
    (hy : ξ < occ Ω a d H y) (hw : 1 - 2 * ξ < occ Ω a d H w) (l : List (Q ⧸ H))
    (hl : ∀ y ∈ l, Active Ω d H y) (hk : ((l.length : ℝ) + 3) * d ≤ 1) :
    z + y + w + l.sum ≠ (ν : Q ⧸ H) := by
  intro hsum
  have hd : 0 ≤ d := C.ha.le.trans C.had
  have hε : 0 < a / (l.length + 1) := div_pos C.ha (by positivity)
  obtain ⟨γ, e, he, hγ, hel⟩ := list_point C hε l hl
  have hbl : (l.map (birth Ω d H)).sum ≤ l.length * d := by
    have : ∀ x ∈ l.map (birth Ω d H), x ≤ d := by
      intro x hx
      obtain ⟨y, _, rfl⟩ := List.mem_map.1 hx
      exact birth_le hd y
    simpa using List.sum_le_length_nsmul _ d this
  have h1 : (l.length : ℝ) * (a / (l.length + 1)) < a := by
    rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
    nlinarith [C.ha]
  have h2 := (rows_b C z).1
  exact threshold_avoid C hσH hξ hz hyA hwA hy hw he (by nlinarith)
    (by rw [QuotientAddGroup.mk_sub, hγ, ← hsum]; abel)

theorem avoid_shift_arr (C : Clock Ω ν σ a d) (hσH : σ ∈ H) (hd3 : d ≤ 1 / 3) {ξ : ℝ} (hξ : 1 / 3 < ξ)
    {z y w t : Q ⧸ H} (hz : HalfFull Ω a d H z) (hyA : Active Ω d H y) (hwA : Active Ω d H w)
    (hy : ξ < occ Ω a d H y) (hw : 1 - 2 * ξ < occ Ω a d H w) (ht : t = (ν : Q ⧸ H) - z - y - w) :
    1 + a ≤ half Ω a d H z + 2 * d + birth Ω (1 + a) H t := by
  have hT : (0 : ℝ) ≤ 1 + a := by linarith [C.ha]
  have hd : 0 ≤ d := C.ha.le.trans C.had
  by_contra hlt
  push Not at hlt
  have hθ := half_nonneg C z
  obtain ⟨g, hg, x, hx, _, _, hxl⟩ := birth_approx (Ω := Ω) hT t
    (ε := 1 + a - (half Ω a d H z + 2 * d + birth Ω (1 + a) H t)) (by linarith) (by linarith)
  rw [mem_lab] at hg
  exact threshold_avoid C hσH hξ hz hyA hwA hy hw hx (by linarith)
    (by rw [QuotientAddGroup.mk_sub, hg, ht]; abel)

theorem trows (C : Clock Ω ν σ a d) (hz : ∀ g, (0 : ℝ) ∈ Ω g → g = 0) (hσH : σ ∈ H) (hd3 : d ≤ 1 / 3)
    {n : ℕ} [NeZero n] (e : (Q ⧸ H) ≃+ ZMod n) :
    ∃ K L, TRows n (e (ν : Q ⧸ H)) (1 / d) (a / d) (H.index * prefixMass Ω d / d) (actZ Ω d H e)
      (halfZ Ω a d H e) K L (wZ Ω a d H e) (uZ Ω a d H e) := by
  have hd : 0 < d := C.ha.trans_le C.had
  have hdT : d ≤ 1 + a := by linarith [C.ha]
  have CT := clockT C
  have h3 : (3 : ℝ) ≤ 1 / d := by rw [le_div_iff₀ hd]; linarith
  have memA : ∀ i, i ∈ actZ Ω d H e ↔ Active Ω d H (e.symm i) := fun i => by simp [actZ]
  have memZ : ∀ i, i ∈ halfZ Ω a d H e ↔ HalfFull Ω a d H (e.symm i) := fun i => by simp [halfZ]
  have hsymm0 : ∀ i : ZMod n, e.symm i = 0 ↔ i = 0 := fun i => by
    constructor
    · intro h; simpa using congrArg e h
    · rintro rfl; simp
  -- rows already in W8LOW's `hyp_rows` (with a harmless large budget `B`)
  set k := ⌊1 / d⌋₊ with hkdef
  have hk : (k : ℝ) ≤ 1 / d := Nat.floor_le (by positivity)
  have hk1 : 1 / d ≤ k + 1 := (Nat.lt_floor_add_one _).le
  have hk3 : 3 ≤ k := Nat.le_floor (by exact_mod_cast h3)
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg _
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast NeZero.one_le
  have hB0 : (1 : ℝ) ≤ 1 + 1 / d := by linarith
  have HY := hyp_rows (e := e) C hz hσH hk3 hk hk1 (B := 1 + 1 / d) (by positivity) (by nlinarith) (by nlinarith)
    (by nlinarith [mul_nonneg hk0 hk0]) (by nlinarith) (by nlinarith)
  obtain ⟨ξ, hξ1, hξ2, hscore⟩ := threshold C hσH ((actZ Ω d H e).map e.symm.toEquiv.toEmbedding)
  have hZA := halfZ_sub (e := e) C
  have hocZ : ∀ z ∈ halfZ Ω a d H e, 1 / 2 < occ Ω a d H (e.symm z) := fun z hz' =>
    ((memZ z).1 hz').occ_gt C hσH
  refine ⟨thrZ Ω a d H e ξ, thrZ Ω a d H e (1 - 2 * ξ), ?_⟩
  have memK : ∀ t i, i ∈ thrZ Ω a d H e t ↔ Active Ω d H (e.symm i) ∧ t < occ Ω a d H (e.symm i) :=
    fun t i => by simp [thrZ, memA]
  have hlA : ∀ l : List (ZMod n), (∀ y ∈ l, y ∈ actZ Ω d H e) → ∀ y ∈ l.map e.symm, Active Ω d H y := by
    intro l hl y hy
    obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hy
    exact (memA b).1 (hl b hb)
  have hb1 : ∀ i ∈ actZ Ω d H e, bv (a / d) (wZ Ω a d H e) i ≤ birth Ω d H (e.symm i) / d := fun i hi =>
    bv_le C hdT hz ((memA i).1 hi)
  have hKL : thrZ Ω a d H e ξ ⊆ thrZ Ω a d H e (1 - 2 * ξ) := fun i hi => by
    rw [memK] at hi ⊢; exact ⟨hi.1, by linarith [hi.2]⟩
  have hLA : thrZ Ω a d H e (1 - 2 * ξ) ⊆ actZ Ω d H e := Finset.filter_subset _ _
  have hZK : halfZ Ω a d H e ⊆ thrZ Ω a d H e ξ := fun i hi => by
    rw [memK]; exact ⟨(memA i).1 (hZA hi), by linarith [hocZ i hi]⟩
  refine
    { h3 := h3
      x0 := div_pos C.ha hd
      x1 := by rw [div_le_one hd]; exact C.had
      w0 := HY.w0
      wx := ?_
      wcap := ?_
      wsub := HY.sub
      wout := ?_
      b1 := ?_
      A0 := zero_mem_actZ C
      ZK := hZK
      KL := hKL
      LA := hLA
      u1 := HY.ul
      ub := fun z hz' => by linarith [HY.ub z hz']
      uz := HY.uz
      av2 := ?_
      wk := ?_
      avk := ?_
      score := ?_ }
  · intro i hi
    simp only [wZ, hi, if_false]
    exact div_le_div_of_nonneg_right (le_birth CT _) hd.le
  · intro i
    have : 1 / d + a / d = (1 + a) / d := by ring
    rw [this]
    unfold wZ
    split_ifs
    · have := C.ha; positivity
    · exact div_le_div_of_nonneg_right (birth_le (by linarith [C.ha]) _) hd.le
  · intro i hi
    exact HY.bo i hi (fun h0 => hi (h0 ▸ zero_mem_actZ C))
  · intro i hi
    refine (hb1 i hi).trans ?_
    rw [div_le_one hd]; exact birth_le hd.le _
  · intro z hz' z' hz'' l hl hlen hsum
    have hkd : ((l.length + 2 : ℕ) : ℝ) * d ≤ 1 := by
      push_cast; rwa [le_div_iff₀ hd] at hlen
    exact avoidZ (e := e) C hσH hkd z hz' z' hz'' l rfl hl hsum
  · intro z hz' i hi j hj
    rw [memK] at hi hj
    rw [uZ_eq C]
    have key := avoid_shift_arr C hσH hd3 hξ1 ((memZ z).1 hz') hi.1 hj.1 hi.2 hj.2
      (t := e.symm (e (ν : Q ⧸ H) - z - i - j)) (by simp)
    by_cases h0 : e (ν : Q ⧸ H) - z - i - j = 0
    · exfalso
      refine avoid_shift_list C hσH hd3 hξ1 ((memZ z).1 hz') hi.1 hj.1 hi.2 hj.2 [] (by simp)
        (by simp; linarith) ?_
      have h1 : e (ν : Q ⧸ H) = z + i + j := by
        rw [sub_sub, sub_sub, sub_eq_zero] at h0; rw [h0]; abel
      rw [List.sum_nil, add_zero, ← map_add, ← map_add, ← h1, AddEquiv.symm_apply_apply]
    · simp only [wZ, h0, if_false]
      have h2 := div_le_div_of_nonneg_right key hd.le
      simp only [add_div, mul_div_assoc, div_self hd.ne'] at h2
      linarith
  · intro z hz' i hi j hj l hl hlen hsum
    rw [memK] at hi hj
    refine avoid_shift_list C hσH hd3 hξ1 ((memZ z).1 hz') hi.1 hj.1 hi.2 hj.2 (l.map e.symm) (hlA l hl)
      (by rw [List.length_map]; rwa [le_div_iff₀ hd] at hlen) ?_
    have := congrArg e.symm hsum
    simp only [map_add, AddEquiv.symm_apply_apply] at this
    rw [← this, map_list_sum]
  · -- the score bound
    rw [← sum_fZ (e := e) C]
    simp only [Finset.sum_map] at hscore
    refine le_trans (b := ∑ i ∈ actZ Ω d H e, ((if i ∈ thrZ Ω a d H e ξ then
        (1 - bv (a / d) (wZ Ω a d H e) i) / 6 else 0) + (if i ∈ thrZ Ω a d H e (1 - 2 * ξ) then
        (1 - bv (a / d) (wZ Ω a d H e) i) / 3 + a / d / 4 - a / d / 36 else 0) + a / d / 36 +
        (if i ∈ halfZ Ω a d H e then (1 - uZ Ω a d H e i) / 2 else 0))) ?_ ?_
    · refine le_trans hscore (Finset.sum_le_sum fun i hi => ?_)
      have hb := hb1 i hi
      have hA := (memA i).1 hi
      have e1 : (e.symm.toEquiv.toEmbedding i) = e.symm i := rfl
      rw [e1]
      unfold thrTerm
      refine add_le_add ?_ ?_
      · rw [add_assoc]
        refine add_le_add ?_ ?_
        · by_cases hc : ξ < occ Ω a d H (e.symm i)
          · rw [if_pos hc, if_pos ((memK _ _).2 ⟨hA, hc⟩)]; linarith
          · rw [if_neg hc, if_neg (fun h => hc ((memK _ _).1 h).2)]
        · by_cases hc : 1 - 2 * ξ < occ Ω a d H (e.symm i)
          · rw [if_pos hc, if_pos ((memK _ _).2 ⟨hA, hc⟩)]; linarith
          · rw [if_neg hc, if_neg (fun h => hc ((memK _ _).1 h).2)]; linarith
      · unfold loss
        split_ifs with hZ
        · rw [uZ_eq C]
        · rw [half_eq_of_not C (fun h => hZ ((memZ i).2 h)), div_self hd.ne']; norm_num
    · apply le_of_eq
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.sum_filter,
        ← Finset.sum_filter, ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.filter_mem_eq_inter,
        Finset.filter_mem_eq_inter, Finset.inter_eq_right.2 (hKL.trans hLA), Finset.inter_eq_right.2 hLA,
        Finset.inter_eq_right.2 hZA, Finset.sum_const, ← Finset.sum_div, ← Finset.sum_div]
      have e2 : ∑ i ∈ thrZ Ω a d H e (1 - 2 * ξ), ((1 - bv (a / d) (wZ Ω a d H e) i) / 3 + a / d / 4 -
          a / d / 36) = (∑ i ∈ thrZ Ω a d H e (1 - 2 * ξ), (1 - bv (a / d) (wZ Ω a d H e) i)) / 3 +
          (thrZ Ω a d H e (1 - 2 * ξ)).card * (a / d / 4 - a / d / 36) := by
        rw [Finset.sum_div, ← nsmul_eq_mul, ← Finset.sum_const, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun i _ => by ring
      rw [e2, nsmul_eq_mul]
      ring

end Shortcut.W8T.Model

#print axioms Shortcut.W8T.Model.trows
