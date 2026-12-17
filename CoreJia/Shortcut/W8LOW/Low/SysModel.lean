module
public import Shortcut.W8LOW.Low.Slope

@[expose] public section


/-! # W8LOW: the window system `P8.Sys` of prop:cj-unirec from a model (conditional assembly)

For a target-admissible family `Ω` on a finite abelian `Q` (target `ν = μ + μ`), first clock `(a, σ)`
(`a` the least positive time, `a ≤ d`, `3d ≤ 1 + 2a`), coefficients `C = mkCoef M L h'`, we build
`P8.Sys C M L H B u h U wf Fs` in clock units:
`u = d/a`, `h = 1/d`, `wf x = w(a x)`, `Fs x = F(a x)/a`.

Hypotheses kept explicit (they are the model-specific inputs of the proof of prop:cj-unirec):
* `hX : IdxHyp …` — the index statements (lem:cj-d23-indices, lem:cj-primeidx, the `Q_0` / `E` exclusions);
* `hfam` — the avoidance of lem:cj-familyword / winquot (e): `(j+2) t ≤ 1 + a → ν ∉ j·A(t) + ⟨σ⟩`
  (in the paper: otherwise `score ≤ S(d) ≤ bound`, i.e. `X` is paid);
* the normalisation (`⌊H⌋ ≤ h`, `u ≤ U`, `relax`, `mass` = `F(d)/a > B U`), i.e. the row table and `bound(X)`. -/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

open MeasureTheory Set Finset
open scoped Pointwise Classical

namespace Shortcut.W8LOW.Low

open Erdos361.Final Erdos361.W0Contract Shortcut.W8LOW.P8

variable {Q : Type*} [Fintype Q] [AddCommGroup Q] {Ω : Q → Set ℝ} {a : ℝ} {σ ν : Q}
variable {M L h' : ℕ} {C : Coef}

theorem Cp_pos (hC : mkCoef M L h' = some C) {k : ℕ} (hk2 : 2 ≤ k) (hk60 : k ≤ 60) : (0 : ℝ) < C.p k := by
  rcases eq_or_lt_of_le hk2 with rfl | hk3
  · rw [(mkCoef_two hC).1]; norm_num
  · have h := ((mkCoef_sound hC).1 k (by omega) hk60).1
    have : (0 : ℚ) < C.p k := lt_of_lt_of_le (by positivity) h
    exact_mod_cast this

theorem Cf_pos (hC : mkCoef M L h' = some C) {k : ℕ} (hk2 : 2 ≤ k) (hk60 : k ≤ 60) : (0 : ℝ) < C.f k := by
  rcases eq_or_lt_of_le hk2 with rfl | hk3
  · have h := (mkCoef_two hC).2
    have : (0 : ℚ) < C.f 2 := lt_of_lt_of_le (by norm_num) h
    exact_mod_cast this
  · have h := ((mkCoef_sound hC).1 k (by omega) hk60).2.2.1
    have : (0 : ℚ) < C.f k := lt_of_lt_of_le (by positivity) h
    exact_mod_cast this

theorem Cd_pos (hC : mkCoef M L h' = some C) {k : ℕ} (hk3 : 3 ≤ k) (hk60 : k ≤ 60) : (0 : ℝ) < C.d k := by
  rcases (show k = 3 ∨ k = 4 ∨ 5 ≤ k by omega) with rfl | rfl | hk5
  · rw [mkCoef_d3 hC]; norm_num
  · rw [mkCoef_d4 hC]; norm_num
  · have h := ((mkCoef_sound hC).1 (k - 2) (by omega) (by omega)).2.1
    rw [show k - 2 + 2 = k by omega] at h
    have : (0 : ℚ) < C.d k :=
      lt_of_lt_of_le (one_div_pos.2 (by exact_mod_cast (show 0 < k - 2 by omega))) h
    exact_mod_cast this

/-- legality in clock units gives the real window condition -/
theorem legal_pair {d : ℝ} (ha : 0 < a) (hd : 0 < d) {Hh : ℝ} (hH : (⌊Hh⌋₊ : ℝ) ≤ 1 / d) {m n : ℕ} {x y : ℝ}
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hxu : x ≤ d / a) (hyu : y ≤ d / a)
    (hleg : m + n ≤ ⌊Hh⌋₊ ∨ m * x + n * y ≤ 1 / d * (d / a) + 1) :
    m * (a * x) + n * (a * y) ≤ 1 + a := by
  have hax : a * x ≤ d := by rwa [le_div_iff₀ ha, mul_comm] at hxu
  have hay : a * y ≤ d := by rwa [le_div_iff₀ ha, mul_comm] at hyu
  rcases hleg with h | h
  · have hmn : ((m + n : ℕ) : ℝ) ≤ 1 / d := le_trans (by exact_mod_cast h) hH
    rw [le_div_iff₀ hd] at hmn
    push_cast at hmn
    have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg _
    have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg _
    have h1 : m * (a * x) ≤ m * d := mul_le_mul_of_nonneg_left hax hm
    have h2 : n * (a * y) ≤ n * d := mul_le_mul_of_nonneg_left hay hn
    nlinarith
  · have e : 1 / d * (d / a) = 1 / a := by field_simp
    rw [e] at h
    have := mul_le_mul_of_nonneg_left h ha.le
    have e2 : a * (1 / a + 1) = 1 + a := by field_simp
    rw [e2] at this
    calc (m : ℝ) * (a * x) + n * (a * y) = a * (m * x + n * y) := by ring
      _ ≤ 1 + a := this

theorem legal_one {d : ℝ} (ha : 0 < a) (hd : 0 < d) {Hh : ℝ} (hH : (⌊Hh⌋₊ : ℝ) ≤ 1 / d) {k : ℕ} {x : ℝ}
    (hx : 0 ≤ x) (hxu : x ≤ d / a) (hleg : k ≤ ⌊Hh⌋₊ ∨ k * x ≤ 1 / d * (d / a) + 1) :
    k * (a * x) ≤ 1 + a := by
  have := legal_pair (n := 0) (y := 0) ha hd hH hx le_rfl hxu (by positivity) (by simpa using hleg)
  simpa using this

/-- **the window system of an (unpaid) model**, conditional on the index, familyword and normalisation inputs -/
theorem model_sys (hΩ : TargetAdmissible Ω ν) (ha : 0 < a) (hσ : a ∈ Ω σ)
    (hleast : ∀ g x, x ∈ Ω g → 0 < x → a ≤ x) {μ : Q} (hμ : ν = μ + μ) {d : ℝ} (had : a ≤ d)
    (hd3 : 3 * d ≤ 1 + 2 * a) (hM : 1 ≤ M)
    (hC : mkCoef M L h' = some C) (hX : IdxHyp Ω a d σ ν M L h')
    (hfam : ∀ (j : ℕ) (t : ℝ), 0 ≤ t → (j + 2) * t ≤ 1 + a → FamAvoid Ω σ ν j t)
    {Hh B U : ℝ} (hH : (⌊Hh⌋₊ : ℝ) ≤ 1 / d) (hU : d / a ≤ U)
    (hrelax : ∀ k : ℕ, ⌊Hh⌋₊ + 1 ≤ k → ((k : ℝ) - 1 / d) * (d / a) ≤ ((k : ℝ) - Hh) * U)
    (hmass : B * U < ∑ i ∈ range ⌊U⌋₊, wq Ω a (a * (d / a - i))) :
    Sys C M L Hh B (d / a) (1 / d) U (fun x => wq Ω a (a * x)) (fun x => prefixMass Ω (a * x) / a) := by
  have hd : 0 < d := ha.trans_le had
  have hau : ∀ x : ℝ, x ≤ d / a → a * x ≤ d := fun x hx => by rwa [le_div_iff₀ ha, mul_comm] at hx
  have hz : ∀ x : ℝ, x ≤ 1 → wq Ω a (a * x) = 0 ∧ prefixMass Ω (a * x) = 0 := fun x hx =>
    field_zero hΩ ha hleast (by nlinarith)
  have hmin : ∀ K : AddSubgroup Q, σ ∈ K → ν ∉ K → K.index < M → ∀ k : Q ⧸ K, ¬ HalfFull Ω a d K k :=
    fun K h1 h2 h3 => hX.half K h1 h2 (Or.inl h3)
  have hcl : ∀ x : ℝ, a * x / a = x := fun x => by field_simp
  -- `wf` and `Fs` only see `max 0 x`
  have hwmax : ∀ x : ℝ, wq Ω a (a * x) = wq Ω a (a * max 0 x) := fun x => by
    rcases le_total x 0 with h | h
    · rw [max_eq_left h, (hz x (by linarith)).1, (hz 0 (by norm_num)).1]
    · rw [max_eq_right h]
  have hFmax : ∀ x : ℝ, prefixMass Ω (a * x) = prefixMass Ω (a * max 0 x) := fun x => by
    rcases le_total x 0 with h | h
    · rw [max_eq_left h, (hz x (by linarith)).2, (hz 0 (by norm_num)).2]
    · rw [max_eq_right h]
  have hRmax : ∀ x y : ℝ, rankR M x y = rankR M (max 0 x) y := fun x y => by
    rcases le_total x 0 with h | h
    · rw [max_eq_left h]; unfold rankR; rw [if_pos (by linarith), if_pos zero_le_one]
    · rw [max_eq_right h]
  -- a subgroup containing `σ` and avoiding `ν`
  have hνcyc : ν ∉ AddSubgroup.zmultiples σ := by
    intro h
    have := hfam 0 0 le_rfl (by linarith)
    unfold FamAvoid at this
    apply this
    simpa [mem_cyc] using h
  refine
    { one_le_u := by rw [le_div_iff₀ ha]; linarith
      floorH_le_h := hH
      wf_nn := fun t => wq_nonneg ha.le _
      u_le_U := hU
      relax := hrelax
      mass := hmass
      score := ?_
      mono := fun s t hst _ => wq_mono hΩ ha hσ (by nlinarith)
      zero := fun t ht => ⟨(hz t ht).1, by rw [(hz t ht).2, zero_div]⟩
      capP := ?_
      capD := ?_
      slope := ?_
      period := ?_
      rank_le := ?_
      rank_P0 := ?_
      pairC := ?_
      pair1 := ?_ }
  · -- score: telescoping `F(a(u-i))/a = Σ_{i ≤ s < ⌊u⌋} w(a(u-s))`
    intro i
    have key : ∀ n i : ℕ, ⌊d / a⌋₊ = i + n →
        prefixMass Ω (a * (d / a - i)) / a = ∑ s ∈ Ico i ⌊d / a⌋₊, wq Ω a (a * (d / a - s)) := by
      intro n
      induction n with
      | zero =>
        intro i hi
        rw [add_zero] at hi
        rw [hi, Ico_self, sum_empty, (hz _ ?_).2, zero_div]
        have := Nat.lt_floor_add_one (d / a)
        rw [hi] at this; linarith
      | succ n ih =>
        intro i hi
        rw [sum_eq_sum_Ico_succ_bot (by omega), ← ih (i + 1) (by omega)]
        have e := aw_eq hΩ ha (a * (d / a - i))
        have e2 : a * (d / a - i) - a = a * (d / a - ((i + 1 : ℕ) : ℝ)) := by push_cast; ring
        rw [e2] at e
        have hw : wq Ω a (a * (d / a - i)) =
            (prefixMass Ω (a * (d / a - i)) - prefixMass Ω (a * (d / a - ((i + 1 : ℕ) : ℝ)))) / a := by
          rw [eq_div_iff ha.ne']; linarith
        rw [hw]; ring
    rcases le_total i ⌊d / a⌋₊ with hi | hi
    · exact key (⌊d / a⌋₊ - i) i (by omega)
    · rw [Finset.Ico_eq_empty_of_le hi, sum_empty, (hz _ ?_).2, zero_div]
      have := Nat.lt_floor_add_one (d / a)
      have : (⌊d / a⌋₊ : ℝ) ≤ i := by exact_mod_cast hi
      linarith
  · -- capP
    intro k t hk2 hk60 htu hleg
    by_cases ht1 : t ≤ 1
    · rw [(hz t ht1).1]; exact (Cp_pos hC hk2 hk60).le
    push Not at ht1
    have hleg' := legal_one ha hd hH (by linarith) htu hleg
    rcases eq_or_lt_of_le hk2 with rfl | hk3
    · rw [(mkCoef_two hC).1]
      have := field_capP_two hΩ ha hσ hμ (t := a * t) (by nlinarith) (by exact_mod_cast hleg')
      push_cast; linarith
    · exact field_capP hΩ ha hσ hμ hC hX (by omega) hk60 (by nlinarith) (hau t htu) (by exact_mod_cast hleg')
  · -- capD
    intro k t hk3 hk60 htu hleg ht1
    have hleg' := legal_one ha hd hH (by linarith) htu hleg
    have hf := hfam (k - 2) (a * t) (by nlinarith) (by
      rw [show ((k - 2 : ℕ) : ℝ) + 2 = k by rw [Nat.cast_sub (by omega)]; push_cast; ring]
      exact_mod_cast hleg')
    have := field_capD hΩ ha hleast hμ hC hX hk3 hk60 (by nlinarith) hf
    rwa [hcl] at this
  · -- slope
    intro k s t hk3 hk60 htu hleg hst
    by_cases ht1 : t ≤ 1
    · rw [(hz t ht1).1, (hz s (by linarith)).1, (hz t ht1).2, (hz s (by linarith)).2]
      have := Cd_pos hC hk3 hk60
      constructor <;> nlinarith
    push Not at ht1
    have hleg' := legal_one ha hd hH (by linarith) htu hleg
    have hf := hfam (k - 2) (a * t) (by nlinarith) (by
      rw [show ((k - 2 : ℕ) : ℝ) + 2 = k by rw [Nat.cast_sub (by omega)]; push_cast; ring]
      exact_mod_cast hleg')
    have := field_slope hΩ ha hμ hC hX hk3 hk60 (s := a * s) (by nlinarith) (by nlinarith) hf
    rwa [hcl, hcl] at this
  · -- period
    intro j s hj2 hj60 hsu hleg
    by_cases hs1 : s ≤ 1
    · rw [(hz s hs1).1]
      refine le_trans ?_ (le_max_left _ _)
      have : (0 : ℝ) < j := by exact_mod_cast (show 0 < j by omega)
      positivity
    push Not at hs1
    have hleg' := legal_one ha hd hH (by linarith) hsu hleg
    have := field_period hΩ ha hσ hleast hμ hC hX hj2 hj60 (by nlinarith) (hau s hsu)
      (by exact_mod_cast hleg')
    rwa [hcl] at this
  · -- rank_le
    intro t y htu hy
    by_cases ht1 : t ≤ 1
    · rw [(hz t ht1).2, zero_div] at hy
      unfold rankR; rw [if_pos ht1, if_pos hy]; norm_num
    push Not at ht1
    have := rank_le hΩ ha hσ hleast hd3 hM hmin (J := AddSubgroup.zmultiples σ)
      (AddSubgroup.mem_zmultiples σ) hνcyc (v := a * t) (by nlinarith) (hau t htu) hy
    rwa [hcl] at this
  · -- rank_P0
    intro j s y hj2 hj60 hsu hleg hy hlt
    by_cases hs1 : s ≤ 1
    · rw [(hz s hs1).1]; exact (Cf_pos hC hj2 hj60).le
    push Not at hs1
    have hleg' := legal_one ha hd hH (by linarith) hsu hleg
    rcases eq_or_lt_of_le hj2 with rfl | hj3
    · have h1 := field_capP_two hΩ ha hσ hμ (t := a * s) (by nlinarith) (by exact_mod_cast hleg')
      have h2 := (mkCoef_two hC).2
      have h2' : ((1 / 2 : ℚ) : ℝ) ≤ (C.f 2 : ℝ) := by exact_mod_cast h2
      push_cast at h2'
      linarith
    · have := rank_P0 hΩ ha hσ hμ hleast hd3 hM hC hX hj3 hj60 (s := a * s) (by nlinarith) (hau s hsu)
        (by exact_mod_cast hleg') hy (by rwa [hcl])
      exact this
  · -- pairC
    intro m n s1 s2 hm hn hk hs1 hs2 hleg
    have hleg' := legal_pair ha hd hH (le_max_left 0 s1) (le_max_left 0 s2)
      (max_le (by positivity) hs1) (max_le (by positivity) hs2) hleg
    rw [hwmax s1, hwmax s2]
    exact field_pairC hΩ ha hσ hμ hC hX hm hn hk (by positivity)
      (hau _ (max_le (by positivity) hs1)) (by positivity) (hau _ (max_le (by positivity) hs2)) hleg'
  · -- pair1
    intro m n s1 s2 y1 y2 hm hn hk hs1 hs2 hleg hy1 hy2 hlt
    have hleg' := legal_pair ha hd hH (le_max_left 0 s1) (le_max_left 0 s2)
      (max_le (by positivity) hs1) (max_le (by positivity) hs2) hleg
    rw [hwmax s1, hwmax s2]
    rw [hFmax s1] at hy1
    rw [hFmax s2] at hy2
    rw [hRmax s1, hRmax s2] at hlt
    exact field_pair1 hΩ ha hσ hμ hleast hd3 hM hC hX hm hn hk (by positivity)
      (hau _ (max_le (by positivity) hs1)) (by positivity) (hau _ (max_le (by positivity) hs2)) hleg'
      hy1 hy2 (by rwa [hcl, hcl])

end Shortcut.W8LOW.Low

#print axioms Shortcut.W8LOW.Low.legal_pair
#print axioms Shortcut.W8LOW.Low.model_sys
