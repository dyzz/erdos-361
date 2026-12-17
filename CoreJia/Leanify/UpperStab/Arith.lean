module
public import Leanify.UpperStab.Systems

@[expose] public section


/-! merged module `Leanify.UpperStab.Arith` (cj_cluster): `Leanify.UpperStab.Grid`, `Leanify.UpperStab.Arith` -/

section
-- from `Leanify.UpperStab.Grid`
set_option autoImplicit false
noncomputable section
open Finset

namespace Leanify.UpperStab

/-- `gidx N m a = ⌈a m / N⌉`. -/
def gidx (N m a : ℕ) : ℕ := (a * m + (N - 1)) / N

section Idx
variable {N : ℕ} (hN : 0 < N)
include hN

theorem gidx_le_iff (m a K : ℕ) : gidx N m a ≤ K ↔ a * m ≤ K * N := by
  unfold gidx
  rw [← Nat.lt_succ_iff, Nat.div_lt_iff_lt_mul hN, Nat.succ_mul]
  omega

theorem gidx_mul_ge (m a : ℕ) : a * m ≤ gidx N m a * N :=
  (gidx_le_iff hN m a _).mp le_rfl

theorem gidx_zero (m : ℕ) : gidx N m 0 = 0 := by
  have := (gidx_le_iff hN m 0 0).mpr (by simp)
  omega

theorem gidx_top (m : ℕ) : gidx N m N = m := by
  apply le_antisymm
  · exact (gidx_le_iff hN m N m).mpr (by rw [Nat.mul_comm])
  · have h := gidx_mul_ge hN m N
    rw [Nat.mul_comm N m] at h
    exact Nat.le_of_mul_le_mul_right h hN

theorem gidx_mono (m : ℕ) {a b : ℕ} (h : a ≤ b) : gidx N m a ≤ gidx N m b :=
  (gidx_le_iff hN m a _).mpr ((Nat.mul_le_mul_right m h).trans (gidx_mul_ge hN m b))

theorem gidx_add_le (m a b : ℕ) : gidx N m (a + b) ≤ gidx N m a + gidx N m b := by
  rw [gidx_le_iff hN]
  have h1 := gidx_mul_ge hN m a
  have h2 := gidx_mul_ge hN m b
  rw [Nat.add_mul, Nat.add_mul]
  omega

theorem le_grid_iff {m : ℕ} (hm : 0 < m) (a K : ℕ) : a ≤ K * N / m ↔ gidx N m a ≤ K := by
  rw [Nat.le_div_iff_mul_le hm, gidx_le_iff hN]

theorem top_two {m a b : ℕ} (h : N ≤ a + b) : m ≤ gidx N m a + gidx N m b := by
  have h1 := gidx_mul_ge hN m a
  have h2 := gidx_mul_ge hN m b
  have h3 := Nat.mul_le_mul_right m h
  have h4 : m * N ≤ (gidx N m a + gidx N m b) * N := by
    rw [Nat.add_mul] at h3 ⊢
    rw [Nat.mul_comm m N]
    omega
  exact Nat.le_of_mul_le_mul_right h4 hN

theorem top_three {m a b c : ℕ} (h : N ≤ a + b + c) :
    m ≤ gidx N m a + gidx N m b + gidx N m c := by
  have h1 := gidx_mul_ge hN m a
  have h2 := gidx_mul_ge hN m b
  have h5 := gidx_mul_ge hN m c
  have h3 := Nat.mul_le_mul_right m h
  have h4 : m * N ≤ (gidx N m a + gidx N m b + gidx N m c) * N := by
    rw [Nat.add_mul, Nat.add_mul] at h3 ⊢
    rw [Nat.mul_comm m N]
    omega
  exact Nat.le_of_mul_le_mul_right h4 hN

theorem top_k {m a k s : ℕ} (h : N ≤ a + k * s) : m ≤ gidx N m a + k * gidx N m s := by
  have h1 := gidx_mul_ge hN m a
  have h2 := Nat.mul_le_mul_left k (gidx_mul_ge hN m s)
  have h3 := Nat.mul_le_mul_right m h
  have h4 : m * N ≤ (gidx N m a + k * gidx N m s) * N := by
    rw [Nat.add_mul] at h3 ⊢
    rw [Nat.mul_comm m N, Nat.mul_assoc k (gidx N m s) N]
    rw [Nat.mul_assoc k s m] at h3
    omega
  exact Nat.le_of_mul_le_mul_right h4 hN

end Idx

/-- `Σ_{k < A B} f k = Σ_{a<A} Σ_{s<B} f (a B + s)`. -/
theorem sum_range_mul (f : ℕ → ℝ) (A B : ℕ) :
    ∑ k ∈ range (A * B), f k = ∑ a ∈ range A, ∑ s ∈ range B, f (a * B + s) := by
  induction A with
  | zero => simp
  | succ A ih =>
    rw [show (A + 1) * B = A * B + B by ring, sum_range_add, ih, sum_range_succ]

theorem sum_const_inner (g : ℕ → ℝ) (A B : ℕ) :
    ∑ a ∈ range A, ∑ _s ∈ range B, g a = (B : ℝ) * ∑ a ∈ range A, g a := by
  rw [mul_sum]; simp

theorem block_sum (f : ℕ → ℝ) (A B : ℕ) (hB : 0 < B) :
    ∑ k ∈ range (A * B), f (k / B) = (B : ℝ) * ∑ a ∈ range A, f a := by
  rw [sum_range_mul, ← sum_const_inner]
  refine sum_congr rfl fun a _ => sum_congr rfl fun s hs => ?_
  rw [mem_range] at hs
  rw [show (a * B + s) / B = a by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ hB, Nat.div_eq_of_lt hs, zero_add]]

/-- Lower Riemann sum: `m Σ_{a<N} L(c(a+1)) ≤ N Σ_{i<m} L_i`. -/
theorem riemann_low {N : ℕ} (hN : 0 < N) {L : ℕ → ℝ} (hL : Antitone L) {m : ℕ} (hm : 0 < m) :
    (m : ℝ) * ∑ a ∈ range N, L (gidx N m (a + 1)) ≤ N * ∑ i ∈ range m, L i := by
  have lhs := block_sum (fun a => L (gidx N m (a + 1))) N m hm
  have rhs := block_sum L m N hN
  rw [← lhs, ← rhs, mul_comm N m]
  refine sum_le_sum fun k _ => hL ?_
  -- `k / N ≤ c(k/m + 1)`
  have h1 := gidx_mul_ge hN m (k / m + 1)
  have h2 : k < (k / m + 1) * m := by
    have := Nat.lt_div_mul_add (a := k) hm
    linarith [this]
  have h3 : k / N * N ≤ k := Nat.div_mul_le_self k N
  have h4 : k / N * N ≤ gidx N m (k / m + 1) * N := by omega
  exact Nat.le_of_mul_le_mul_right h4 hN

/-- Upper Riemann sum: `N Σ_{i<m} L_{i+1} ≤ m Σ_{a<N} L(c a)`. -/
theorem riemann_up {N : ℕ} (hN : 0 < N) {L : ℕ → ℝ} (hL : Antitone L) {m : ℕ} (hm : 0 < m) :
    (N : ℝ) * ∑ i ∈ range m, L (i + 1) ≤ m * ∑ a ∈ range N, L (gidx N m a) := by
  have lhs := block_sum (fun i => L (i + 1)) m N hN
  have rhs := block_sum (fun a => L (gidx N m a)) N m hm
  rw [← lhs, ← rhs, mul_comm m N]
  refine sum_le_sum fun k _ => hL ?_
  -- `c(k/m) ≤ k/N + 1`
  rw [gidx_le_iff hN]
  have h1 : k / m * m ≤ k := Nat.div_mul_le_self k m
  have h2 : k < (k / N + 1) * N := by
    have := Nat.lt_div_mul_add (a := k) hN
    linarith [this]
  omega

section Transfer
variable {md : Mode} {m N : ℕ} {d : ℝ} {L V : ℕ → ℝ} {I R : ℕ}

/-- The grid sample of a row system is a row system on `N` levels. -/
theorem sys_grid (hS : Sys md m d L V I R) (hm : 0 < m) (hN : 0 < N) :
    Sys md N d (fun a => L (gidx N m a)) (fun a => V (gidx N m a)) (I * N / m) (R * N / m) := by
  have Lanti : Antitone L := antitone_nat_of_succ_le hS.Lmon
  have Vanti : Antitone V := antitone_nat_of_succ_le hS.Vmon
  have gI : ∀ a, a ≤ I * N / m → gidx N m a ≤ I := fun a ha => (le_grid_iff hN hm a I).mp ha
  have gR : ∀ a, a ≤ R * N / m → gidx N m a ≤ R := fun a ha => (le_grid_iff hN hm a R).mp ha
  have gmin : ∀ a b, gidx N m (min (a + b) N) ≤ min (gidx N m a + gidx N m b) m := by
    intro a b
    exact le_min ((gidx_mono hN m (min_le_left _ _)).trans (gidx_add_le hN m a b))
      ((gidx_mono hN m (min_le_right _ _)).trans (le_of_eq (gidx_top hN m)))
  have g0 : gidx N m 0 = 0 := gidx_zero hN m
  exact
    { L_nonneg := fun a => hS.L_nonneg _
      V_nonneg := fun a => hS.V_nonneg _
      L_zero := by
        intro a ha
        apply hS.L_zero
        by_contra hn
        have := (le_grid_iff hN hm a I).mpr (not_lt.mp hn)
        omega
      V_zero := by
        intro a ha
        apply hS.V_zero
        by_contra hn
        have := (le_grid_iff hN hm a R).mpr (not_lt.mp hn)
        omega
      Lmon := fun a => Lanti (gidx_mono hN m (Nat.le_succ a))
      Vmon := fun a => Vanti (gidx_mono hN m (Nat.le_succ a))
      contain := fun a => hS.contain _
      boxL := fun a => hS.boxL _
      mode := by
        show (md.sg : ℝ) * (2 * L (gidx N m 0) - d) ≤ 0
        rw [g0]; exact hS.mode
      bm := by
        intro a b
        show L (gidx N m a) + L (gidx N m b) ≤ d + L (gidx N m (min (a + b) N))
        have h := hS.bm (gidx N m a) (gidx N m b)
        have := Lanti (gmin a b)
        linarith
      safeBM := by
        intro a b
        show V (gidx N m a) + L (gidx N m b) ≤ d + V (gidx N m (min (a + b) N))
        have h := hS.safeBM (gidx N m a) (gidx N m b)
        have := Vanti (gmin a b)
        linarith
      pair := by
        intro a b ha hb htop
        have h := hS.pair (gidx N m a) (gidx N m b) (gR a ha) (gI b hb) (top_two hN htop)
        show (md.pc : ℝ) * (V (gidx N m a) + L (gidx N m b)) + md.p0 * L (gidx N m 0) ≤ _
        rw [g0]; exact h
      word2 := by
        intro a b c ha hb hc htop
        have h := hS.word2 (gidx N m a) (gidx N m b) (gidx N m c) (gR a ha) (gI b hb) (gI c hc)
          (top_three hN htop)
        show (md.wc : ℝ) * (V (gidx N m a) + L (gidx N m b) + L (gidx N m c)) +
          md.w0 * L (gidx N m 0) ≤ _
        rw [g0]; exact h
      wordk := by
        intro a k s ha hs hk3 hk7 htop
        have h := hS.wordk (gidx N m a) k (gidx N m s) (gR a ha) (gI s hs) hk3 hk7
          (top_k hN htop)
        show (md.wc : ℝ) * (V (gidx N m a) + k * L (gidx N m s)) + md.w0 * L (gidx N m 0) ≤ _
        rw [g0]; exact h
      half := by
        intro a s ha htop
        exact hS.half (gidx N m a) (gidx N m s) (gR a ha) (top_k hN (k := 2) htop)
      cutw := by
        intro a k s ha hk3 hk5 htop
        exact hS.cutw (gidx N m a) k (gidx N m s) (gR a ha) hk3 hk5 (top_k hN htop)
      cuts := by
        intro a k s ha h2a hk3 hk5 htop hg
        have h2 : R < 2 * gidx N m a := by
          have h3 := (Nat.div_lt_iff_lt_mul hm).mp h2a
          have h4 := gidx_mul_ge hN m a
          by_contra hn
          have h5 : 2 * gidx N m a * N ≤ R * N := Nat.mul_le_mul_right N (not_lt.mp hn)
          have e : 2 * a * m = 2 * (a * m) := by ring
          have e2 : 2 * gidx N m a * N = 2 * (gidx N m a * N) := by ring
          rw [e] at h3
          rw [e2] at h5
          omega
        exact hS.cuts (gidx N m a) k (gidx N m s) (gR a ha) h2 hk3 hk5 (top_k hN htop) hg }

theorem grid_supp (hI : I ≤ m) (hR : R + 1 ≤ m) (hRI : R ≤ I) (hm : 0 < m) :
    I * N / m ≤ N ∧ R * N / m ≤ I * N / m ∧ (0 < N → R * N / m ≤ N - 1) := by
  refine ⟨Nat.div_le_of_le_mul (by rw [Nat.mul_comm m N]; exact Nat.mul_le_mul_left N hI |> fun h => by rwa [Nat.mul_comm N I] at h),
    Nat.div_le_div_right (Nat.mul_le_mul_right N hRI), fun hN => ?_⟩
  have : R * N / m < N := (Nat.div_lt_iff_lt_mul hm).mpr (by
    have := Nat.mul_lt_mul_of_lt_of_le (show R < m by omega) (le_refl N) hN
    rwa [Nat.mul_comm m N] at this)
  omega

/-- WHOLE on the grid, for every `m ≥ m0`. -/
theorem whole_grid (hL0 : ∀ i, 0 ≤ L i) (hLmon : ∀ i, L (i + 1) ≤ L i) (hN : 0 < N) {m0 : ℕ}
    (hm0 : 0 < m0) (hm : m0 ≤ m) {w : ℝ}
    (hW : ∑ i ∈ range (m + 1), L i ≤ ((m : ℝ) + 1) * w) :
    (m0 : ℝ) * ∑ a ∈ range N, L (gidx N m (a + 1)) ≤ ((N : ℝ) * ((m0 : ℝ) + 1)) * w := by
  have hmpos : 0 < m := lt_of_lt_of_le hm0 hm
  have Lanti : Antitone L := antitone_nat_of_succ_le hLmon
  have hlow := riemann_low hN Lanti hmpos
  rw [sum_range_succ] at hW
  have hsum0 : 0 ≤ ∑ i ∈ range m, L i := sum_nonneg fun i _ => hL0 i
  have hw0 : 0 ≤ w := by
    have : 0 ≤ ((m : ℝ) + 1) * w := by linarith [hL0 m]
    exact nonneg_of_mul_nonneg_right this (by positivity)
  set X := ∑ a ∈ range N, L (gidx N m (a + 1))
  have hX0 : 0 ≤ X := sum_nonneg fun i _ => hL0 _
  have hmR : (m0 : ℝ) ≤ m := by exact_mod_cast hm
  have hm0R : (0 : ℝ) < m0 := by exact_mod_cast hm0
  have hmR0 : (0 : ℝ) < m := by exact_mod_cast hmpos
  have hNR : (0 : ℝ) < N := by exact_mod_cast hN
  -- m X ≤ N (m+1) w, and m0 (m+1) ≤ m (m0+1)
  have h1 : (m : ℝ) * X ≤ N * (((m : ℝ) + 1) * w) := by
    have := hL0 m
    nlinarith
  have h2 : (m : ℝ) * ((m0 : ℝ) * X) ≤ (m : ℝ) * ((N : ℝ) * ((m0 : ℝ) + 1) * w) := by
    have h3 : (m0 : ℝ) * ((m : ℝ) * X) ≤ m0 * (N * (((m : ℝ) + 1) * w)) :=
      mul_le_mul_of_nonneg_left h1 hm0R.le
    have h4 : (m0 : ℝ) * ((m : ℝ) + 1) ≤ m * ((m0 : ℝ) + 1) := by nlinarith
    have h5 : (0 : ℝ) ≤ N * w := by positivity
    nlinarith [mul_le_mul_of_nonneg_right h4 h5]
  exact le_of_mul_le_mul_left h2 hmR0

/-- The grid objective at threshold `m0` gives the full sum for every `m ≥ m0`. -/
theorem direct_of_grid (hLmon : ∀ i, L (i + 1) ≤ L i) (hVmon : ∀ i, V (i + 1) ≤ V i)
    (hN : 0 < N) {m0 : ℕ} (hm0 : 0 < m0) (hm : m0 ≤ m) {T : ℝ} (hX : T ≤ L 0 + V 0)
    (hG : (m0 : ℝ) * ∑ a ∈ range N, (L (gidx N m a) + V (gidx N m a)) +
      (N : ℝ) * (L 0 + V 0) ≤ (N : ℝ) * ((m0 : ℝ) + 1) * T) :
    ∑ i ∈ range (m + 1), (L i + V i) ≤ ((m : ℝ) + 1) * T := by
  have hmpos : 0 < m := lt_of_lt_of_le hm0 hm
  have Lanti : Antitone L := antitone_nat_of_succ_le hLmon
  have Vanti : Antitone V := antitone_nat_of_succ_le hVmon
  have uL := riemann_up hN Lanti hmpos
  have uV := riemann_up hN Vanti hmpos
  rw [sum_range_succ', sum_add_distrib]
  rw [sum_add_distrib] at hG
  set A := ∑ a ∈ range N, L (gidx N m a)
  set B := ∑ a ∈ range N, V (gidx N m a)
  set SL := ∑ i ∈ range m, L (i + 1)
  set SV := ∑ i ∈ range m, V (i + 1)
  set X := L 0 + V 0
  have hmR : (m0 : ℝ) ≤ m := by exact_mod_cast hm
  have hm0R : (0 : ℝ) < m0 := by exact_mod_cast hm0
  have hmR0 : (0 : ℝ) < m := by exact_mod_cast hmpos
  have hNR : (0 : ℝ) < N := by exact_mod_cast hN
  -- N m0 S ≤ N m0 X + m0 m (A + B) ≤ N m0 X + m (N (m0+1) T - N X) ≤ N m0 (m+1) T
  have h1 : (N : ℝ) * (SL + SV) ≤ m * (A + B) := by linarith
  have h2 : (m : ℝ) * ((m0 : ℝ) * (A + B)) ≤ m * ((N : ℝ) * ((m0 : ℝ) + 1) * T - N * X) :=
    mul_le_mul_of_nonneg_left (by linarith) hmR0.le
  have h3 : (m0 : ℝ) * ((N : ℝ) * (SL + SV)) ≤ m0 * ((m : ℝ) * (A + B)) :=
    mul_le_mul_of_nonneg_left h1 hm0R.le
  have h4 : 0 ≤ ((m : ℝ) - m0) * (X - T) := mul_nonneg (by linarith) (by linarith)
  have key : (N : ℝ) * m0 * (SL + SV + X) ≤ (N : ℝ) * m0 * (((m : ℝ) + 1) * T) := by
    nlinarith [mul_nonneg hNR.le h4]
  have hpos : (0 : ℝ) < (N : ℝ) * m0 := by positivity
  have := le_of_mul_le_mul_left key hpos
  linarith

end Transfer

end Leanify.UpperStab
end
end

section
-- from `Leanify.UpperStab.Arith`
set_option autoImplicit false
noncomputable section
open Finset

namespace Leanify.UpperStab




end Leanify.UpperStab
end
end
