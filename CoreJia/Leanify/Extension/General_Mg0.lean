module
public import Mathlib.Tactic
public import Leanify.Extension.Rows
public import Leanify.Extension.RectA11
public import Leanify.Extension.RectA13
public import Leanify.Extension.RectA17
public import Leanify.Extension.RectA31
public import Leanify.Extension.RectA5
public import Leanify.Extension.RectA7
public import Leanify.Extension.RectB11
public import Leanify.Extension.RectB13
public import Leanify.Extension.RectB17
public import Leanify.Extension.RectB31
public import Leanify.Extension.RectB5
public import Leanify.Extension.RectB7

@[expose] public section

-- Leanify.Extension.FanGrid
section
section
-- from `Leanify.Extension.Grid`
set_option autoImplicit false
noncomputable section
open Finset

namespace Leanify.Extension

/-- `gidx m a = ⌈a m / 30⌉`. -/
def gidx (m a : ℕ) : ℕ := (a * m + 29) / 30

theorem gidx_le_iff (m a K : ℕ) : gidx m a ≤ K ↔ a * m ≤ K * 30 := by
  unfold gidx; omega

theorem gidx_mul_ge (m a : ℕ) : a * m ≤ gidx m a * 30 := by
  unfold gidx; omega

theorem gidx_zero (m : ℕ) : gidx m 0 = 0 := by unfold gidx; simp

theorem gidx_thirty (m : ℕ) : gidx m 30 = m := by unfold gidx; omega

theorem gidx_mono (m : ℕ) {a b : ℕ} (h : a ≤ b) : gidx m a ≤ gidx m b := by
  have := Nat.mul_le_mul_right m h
  unfold gidx; omega

theorem gidx_add_le (m a b : ℕ) : gidx m (a + b) ≤ gidx m a + gidx m b := by
  have e : (a + b) * m = a * m + b * m := by ring
  unfold gidx; rw [e]; omega

theorem le_grid_iff {m : ℕ} (hm : 0 < m) (a K : ℕ) : a ≤ K * 30 / m ↔ gidx m a ≤ K := by
  rw [Nat.le_div_iff_mul_le hm, gidx_le_iff]

theorem top_two {m a b : ℕ} (h : 30 ≤ a + b) : m ≤ gidx m a + gidx m b := by
  have h1 := gidx_mul_ge m a
  have h2 := gidx_mul_ge m b
  have h3 := Nat.mul_le_mul_right m h
  have e : (a + b) * m = a * m + b * m := by ring
  rw [e] at h3
  omega

theorem top_three {m a b c : ℕ} (h : 30 ≤ a + b + c) :
    m ≤ gidx m a + gidx m b + gidx m c := by
  have h1 := gidx_mul_ge m a
  have h2 := gidx_mul_ge m b
  have h4 := gidx_mul_ge m c
  have h3 := Nat.mul_le_mul_right m h
  have e : (a + b + c) * m = a * m + b * m + c * m := by ring
  rw [e] at h3
  omega

theorem top_k {m a k s : ℕ} (h : 30 ≤ a + k * s) : m ≤ gidx m a + k * gidx m s := by
  have h1 := gidx_mul_ge m a
  have h2 := Nat.mul_le_mul_left k (gidx_mul_ge m s)
  have h3 := Nat.mul_le_mul_right m h
  have e : (a + k * s) * m = a * m + k * (s * m) := by ring
  have e2 : k * (gidx m s * 30) = (k * gidx m s) * 30 := by ring
  rw [e] at h3
  rw [e2] at h2
  omega

theorem sum_range_mul (f : ℕ → ℝ) (A B : ℕ) :
    ∑ k ∈ range (A * B), f k = ∑ a ∈ range A, ∑ s ∈ range B, f (a * B + s) := by
  induction A with
  | zero => simp
  | succ A ih =>
    rw [show (A + 1) * B = A * B + B by ring, sum_range_add, ih, sum_range_succ]

theorem sum_const_inner (g : ℕ → ℝ) (A B : ℕ) :
    ∑ a ∈ range A, ∑ _s ∈ range B, g a = (B : ℝ) * ∑ a ∈ range A, g a := by
  rw [mul_sum]; simp

/-- Upper Riemann sum (objective transfer): `30 Σ_{i<m} L_{i+1} ≤ m Σ_{a<30} L(c a)`. -/
theorem riemann_up {L : ℕ → ℝ} (hL : Antitone L) {m : ℕ} (hm : 0 < m) :
    30 * ∑ i ∈ range m, L (i + 1) ≤ (m : ℝ) * ∑ a ∈ range 30, L (gidx m a) := by
  have lhs : (30 : ℝ) * ∑ i ∈ range m, L (i + 1) = ∑ k ∈ range (m * 30), L (k / 30 + 1) := by
    rw [sum_range_mul, mul_sum]
    refine sum_congr rfl fun i _ => ?_
    have h : ∀ t ∈ range 30, L ((i * 30 + t) / 30 + 1) = L (i + 1) := fun t ht => by
      rw [mem_range] at ht; rw [show (i * 30 + t) / 30 = i by omega]
    rw [sum_congr rfl h, sum_const, card_range, nsmul_eq_mul]; norm_num
  have rhs : (m : ℝ) * ∑ a ∈ range 30, L (gidx m a) =
      ∑ k ∈ range (30 * m), L (gidx m (k / m)) := by
    rw [sum_range_mul, ← sum_const_inner]
    refine sum_congr rfl fun a _ => sum_congr rfl fun s hs => ?_
    rw [mem_range] at hs
    rw [show (a * m + s) / m = a by
      rw [Nat.add_comm, Nat.add_mul_div_right _ _ hm, Nat.div_eq_of_lt hs, zero_add]]
  rw [lhs, rhs, mul_comm m 30]
  refine sum_le_sum fun k _ => hL ?_
  rw [gidx_le_iff]
  have : k / m * m ≤ k := Nat.div_mul_le_self k m
  omega

variable {p : ℕ} {lo hi T Hh d : ℝ} {L V : ℕ → ℝ} {I R : ℕ}

/-- The grid sample of a fine row system satisfies the coarse rows (any piece). -/
theorem coarse_of_fine (hr : ExtRows p lo hi T Hh d L V I R) (hm : 18 ≤ p - 1) :
    ExtRows 31 lo hi T Hh d (fun a => L (gidx (p - 1) a)) (fun a => V (gidx (p - 1) a))
      (I * 30 / (p - 1)) (R * 30 / (p - 1)) := by
  set m := p - 1 with hmdef
  have hm0 : 0 < m := by omega
  have hI := hr.hI
  have hRm := hr.hRm
  have hRI := hr.hRI
  have Lanti : Antitone L := antitone_nat_of_succ_le hr.Lmon
  have Vanti : Antitone V := antitone_nat_of_succ_le hr.Vmon
  have gI : ∀ a, a ≤ I * 30 / m → gidx m a ≤ I := fun a ha => (le_grid_iff hm0 a I).mp ha
  have gR : ∀ a, a ≤ R * 30 / m → gidx m a ≤ R := fun a ha => (le_grid_iff hm0 a R).mp ha
  have gmin : ∀ a b, gidx m (min (a + b) 30) ≤ min (gidx m a + gidx m b) m := by
    intro a b
    exact le_min ((gidx_mono m (min_le_left _ _)).trans (gidx_add_le m a b))
      ((gidx_mono m (min_le_right _ _)).trans (le_of_eq (gidx_thirty m)))
  have hp1 : p - 1 = m := rfl
  exact
    { w1 := hr.w1
      w2 := hr.w2
      hI := by
        show I * 30 / m ≤ 31 - 1
        exact Nat.div_le_of_le_mul (by nlinarith)
      hRm := by
        show R * 30 / m < 31 - 1
        exact (Nat.div_lt_iff_lt_mul hm0).mpr (by nlinarith)
      hRI := Nat.div_le_div_right (Nat.mul_le_mul_right 30 hRI)
      L_nonneg := fun a => hr.L_nonneg _
      V_nonneg := fun a => hr.V_nonneg _
      L_zero := by
        intro a ha
        apply hr.L_zero
        by_contra hn
        push Not at hn
        have := (le_grid_iff hm0 a I).mpr hn
        omega
      V_zero := by
        intro a ha
        apply hr.V_zero
        by_contra hn
        push Not at hn
        have := (le_grid_iff hm0 a R).mpr hn
        omega
      Lmon := fun a => Lanti (gidx_mono m (Nat.le_succ a))
      Vmon := fun a => Vanti (gidx_mono m (Nat.le_succ a))
      contain := fun a => hr.contain _
      dense := by
        show T ≤ L (gidx m 0)
        rw [gidx_zero]; exact hr.dense
      boxL := fun a => hr.boxL _
      boxV := fun a => hr.boxV _
      bm := by
        intro a b
        show L (gidx m a) + L (gidx m b) ≤ d + L (gidx m (min (a + b) (31 - 1)))
        have h := hr.bm (gidx m a) (gidx m b)
        rw [hp1] at h
        have := Lanti (gmin a b)
        linarith
      safeBM := by
        intro a b
        show V (gidx m a) + L (gidx m b) ≤ d + V (gidx m (min (a + b) (31 - 1)))
        have h := hr.safeBM (gidx m a) (gidx m b)
        rw [hp1] at h
        have := Vanti (gmin a b)
        linarith
      pair := by
        intro a b ha hb htop
        have h := hr.pair (gidx m a) (gidx m b) (gR a ha) (gI b hb)
          (by rw [hp1]; exact top_two (by simpa using htop))
        simpa [gidx_zero] using h
      word2 := by
        intro a b c ha hb hc htop
        have h := hr.word2 (gidx m a) (gidx m b) (gidx m c) (gR a ha) (gI b hb) (gI c hc)
          (by rw [hp1]; exact top_three (by simpa using htop))
        simpa [gidx_zero] using h
      wordk := by
        intro a k s ha hs hk3 hk7 htop
        have h := hr.wordk (gidx m a) k (gidx m s) (gR a ha) (gI s hs) hk3 hk7
          (by rw [hp1]; exact top_k (by simpa using htop))
        simpa [gidx_zero] using h
      half := by
        intro a s ha htop
        exact hr.half (gidx m a) (gidx m s) (gR a ha)
          (by rw [hp1]; exact top_k (k := 2) (by simpa using htop))
      cut := by
        intro a k s ha hk3 hk5 htop
        exact hr.cut (gidx m a) k (gidx m s) (gR a ha) hk3 hk5
          (by rw [hp1]; exact top_k (by simpa using htop)) }

/-- **Tail.** A grid certificate at `(30, 18)` gives the fine statement for every `p ≥ 19`. -/
theorem arith_of_coarse {lo hi : ℝ} {Tf Hf : ℝ → ℝ}
    (hC : ∀ (d : ℝ) (L V : ℕ → ℝ) (I R : ℕ), ExtRows 31 lo hi (Tf d) (Hf d) d L V I R →
      ∑ a ∈ range 30, (L a + V a) + ((30 : ℕ) / ((18 : ℕ) : ℝ)) * (L 0 + V 0 - Tf d) ≤
        (30 : ℕ) * Tf d)
    {p : ℕ} (hp : 19 ≤ p) (d : ℝ) (L V : ℕ → ℝ) (I R : ℕ)
    (hr : ExtRows p lo hi (Tf d) (Hf d) d L V I R) :
    ∑ i ∈ range p, (L i + V i) ≤ p * Tf d := by
  have hm : 18 ≤ p - 1 := by omega
  set m := p - 1 with hmdef
  have hm0 : 0 < m := by omega
  have hc := hC d _ _ _ _ (coarse_of_fine hr hm)
  simp only [gidx_zero] at hc
  have Lanti : Antitone L := antitone_nat_of_succ_le hr.Lmon
  have Vanti : Antitone V := antitone_nat_of_succ_le hr.Vmon
  have uL := riemann_up Lanti hm0
  have uV := riemann_up Vanti hm0
  have hS : ∑ i ∈ range p, (L i + V i) =
      L 0 + V 0 + (∑ i ∈ range m, L (i + 1) + ∑ i ∈ range m, V (i + 1)) := by
    rw [show p = m + 1 by omega, sum_range_succ', sum_add_distrib]; ring
  rw [hS]
  rw [sum_add_distrib] at hc
  have hX : Tf d ≤ L 0 + V 0 := by linarith [hr.dense, hr.V_nonneg 0]
  have hmR : (18 : ℝ) ≤ m := by exact_mod_cast hm
  have hpR : (p : ℝ) = m + 1 := by rw [show p = m + 1 by omega]; push_cast; ring
  rw [hpR]
  set A := ∑ a ∈ range 30, L (gidx m a)
  set B := ∑ a ∈ range 30, V (gidx m a)
  set X := L 0 + V 0
  set T := Tf d
  have hc' : A + B ≤ 30 * T - (30 / 18) * (X - T) := by
    push_cast at hc
    linarith
  have hmA : (m : ℝ) * (A + B) ≤ m * (30 * T - (30 / 18) * (X - T)) :=
    mul_le_mul_of_nonneg_left hc' (by linarith)
  have hfin := mul_nonneg (sub_nonneg.mpr hX) (show (0 : ℝ) ≤ m / 18 - 1 by linarith)
  nlinarith

end Leanify.Extension
end
end
end

-- Leanify.Extension.General_Mg0
section
section
-- from `Leanify.Extension.ArithAll`
set_option autoImplicit false

namespace Leanify.Extension

theorem extArithA_all (p : ℕ) (hp : p.Prime) (h5 : 5 ≤ p) : ExtArithA p := by
  by_cases h19 : 19 ≤ p
  · intro d L V I R hr
    exact arith_of_coarse (Tf := fun d => (8 * d - 1) / 10) (Hf := fun d => (5 * d - 1) / 6)
      (fun d L V I R hr => by have := coarseA_30_18 d L V I R hr; push_cast at this ⊢; exact this)
      h19 d L V I R hr
  · interval_cases p <;> norm_num at hp
    exacts [extArithA_5, extArithA_7, extArithA_11, extArithA_13, extArithA_17]

theorem extArithB_all (p : ℕ) (hp : p.Prime) (h5 : 5 ≤ p) : ExtArithB p := by
  by_cases h19 : 19 ≤ p
  · intro d L V I R hr
    exact arith_of_coarse (Tf := fun d => 2 * d - 2 / 3) (Hf := fun d => 11 * d / 10 - 3 / 10)
      (fun d L V I R hr => by have := coarseB_30_18 d L V I R hr; push_cast at this ⊢; exact this)
      h19 d L V I R hr
  · interval_cases p <;> norm_num at hp
    exacts [extArithB_5, extArithB_7, extArithB_11, extArithB_13, extArithB_17]

end Leanify.Extension
end
end
