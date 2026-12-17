module
public import W0Lean.WindowSum

@[expose] public section


/-! Quantitative consequences of the actual window inequality, used by the
small-parameter parts of W0. -/
noncomputable section
open MeasureTheory Set
namespace Erdos361.W0WindowEstimates
open Erdos361.W0Contract Erdos361.W0Completion Erdos361.W0Foundations
open Erdos361.W0RootWindows Erdos361.W0WindowSum
variable {Q : Type*} [Fintype Q] [AddCommGroup Q] {Ω : Q → Set ℝ}

def normalizedWindow (Ω : Q → Set ℝ) (a t : ℝ) : ℝ :=
  (prefixMass (completed Ω) t-prefixMass (completed Ω) (t-a))/a

theorem window_nonneg {a : ℝ} (ha : 0<a) (t : ℝ) :
    0≤normalizedWindow Ω a t := by
  apply div_nonneg _ ha.le
  exact sub_nonneg.mpr (prefixMass_mono _ (by linarith only [ha]))

theorem window_le_one {a : ℝ} (ha : 0<a) (t : ℝ) :
    normalizedWindow Ω a t≤1 := by
  have hh := prefixMass_lipschitz (completed Ω) (d₁ := t-a) (d₂ := t) (by linarith only [ha])
  unfold normalizedWindow
  rw [div_le_one ha]
  linarith only [hh]

theorem window_superadditive (hΩ : Admissible Ω)
    (hz : ∀ g : Q, (0:ℝ)∈Ω g → g=0) {a : ℝ} {σ : Q}
    (ha : 0<a) (hroot : a∈Ω σ) {x y : ℝ} (hx : 0≤x) (hy : 0≤y) (hxy : x+y≤1) :
    normalizedWindow Ω a x+normalizedWindow Ω a y≤normalizedWindow Ω a (x+y) := by
  unfold normalizedWindow
  rw [← add_div]
  exact div_le_div_of_nonneg_right (window_sum hΩ hz ha hroot hx hy hxy) ha.le

theorem window_iterated (hΩ : Admissible Ω)
    (hz : ∀ g : Q, (0:ℝ)∈Ω g → g=0) {a : ℝ} {σ : Q}
    (ha : 0<a) (hroot : a∈Ω σ) {t : ℝ} (ht : 0≤t) (n : ℕ) (hnt : n*t≤1) :
    n*normalizedWindow Ω a t≤normalizedWindow Ω a (n*t) := by
  induction n with
  | zero => simpa using window_nonneg (Ω := Ω) ha 0
  | succ n ih =>
    have hn : (n:ℝ)*t≤1 := by
      simp only [Nat.cast_add,Nat.cast_one] at hnt
      nlinarith only [hnt, ht]
    have hs := window_superadditive hΩ hz ha hroot
      (mul_nonneg (Nat.cast_nonneg n) ht) ht
      (by simpa only [Nat.cast_add,Nat.cast_one,add_mul,one_mul] using hnt)
    have hi := ih hn
    simp only [Nat.cast_add,Nat.cast_one,add_mul,one_mul]
    linarith only [hi, hs]

theorem window_le_inv (hΩ : Admissible Ω)
    (hz : ∀ g : Q, (0:ℝ)∈Ω g → g=0) {a : ℝ} {σ : Q}
    (ha : 0<a) (hroot : a∈Ω σ) {t : ℝ} (ht : 0≤t) (n : ℕ) (hn : 0<n)
    (hnt : n*t≤1) : normalizedWindow Ω a t≤1/(n:ℝ) := by
  have hi := (window_iterated hΩ hz ha hroot ht n hnt).trans (window_le_one ha (n*t))
  have hnr : (0:ℝ)<n := by exact_mod_cast hn
  rw [le_div_iff₀ hnr]
  linarith only [hi]

/-- A bound uniform in t over a small cutoff interval; no assumption that a is
minimal is needed for this particular estimate. -/
theorem window_le_rational (hΩ : Admissible Ω)
    (hz : ∀ g : Q, (0:ℝ)∈Ω g → g=0) {a : ℝ} {σ : Q}
    (ha : 0<a) (hroot : a∈Ω σ) {t d : ℝ}
    (ht : 0<t) (htd : t≤d) (hd : d<1) : normalizedWindow Ω a t≤t/(1-d) := by
  let n : ℕ := ⌊1/t⌋₊
  have htf : 1≤1/t := (le_div_iff₀ ht).mpr (by linarith only [hd, htd])
  have hn : 0<n := by
    have hh : 1≤n := (Nat.le_floor_iff (by positivity)).mpr (by simpa using htf)
    omega
  have hnle : (n:ℝ)≤1/t := Nat.floor_le (by positivity)
  have hnlt : 1/t<(n:ℝ)+1 := Nat.lt_floor_add_one _
  have hnt : (n:ℝ)*t≤1 := (le_div_iff₀ ht).mp hnle
  have hnlo : 1-t<(n:ℝ)*t := by
    have hh := (div_lt_iff₀ ht).mp hnlt
    nlinarith only [hh]
  have hnr : (0:ℝ)<n := by exact_mod_cast hn
  refine (window_le_inv hΩ hz ha hroot ht.le n hn hnt).trans ?_
  rw [div_le_div_iff₀ hnr (by linarith only [hd] : 0<1-d)]
  nlinarith only [hnlo, htd]

/-- Exact finite strip decomposition, including its final remainder. -/
theorem mass_telescope {a : ℝ} (ha : 0<a) (d : ℝ) (m : ℕ) :
    prefixMass (completed Ω) d =
      a*(∑ j∈Finset.range m, normalizedWindow Ω a (d-j*a))+
      prefixMass (completed Ω) (d-m*a) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ]
    have hw : a*normalizedWindow Ω a (d-m*a)=
        prefixMass (completed Ω) (d-m*a)-prefixMass (completed Ω) (d-(m+1)*a) := by
      unfold normalizedWindow
      rw [mul_div_cancel₀ _ ha.ne']
      congr 1
      congr 1
      ring
    simp only [Nat.cast_add,Nat.cast_one]
    rw [mul_add,hw]
    linarith only [ih]

private theorem arithmetic_strip_sum (a d : ℝ) (m : ℕ) :
    (∑ j∈Finset.range m, (d-j*a))=m*d-a*m*(m-1)/2 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ,ih]
    push_cast
    ring

private theorem arithmetic_strip_bound {a d m : ℝ}
    (ha : 0≤a) (hd : 0≤d) (hm : 2≤m) (ham : a*m≤d) :
    a*(m*d-a*m*(m-1)/2)≤3*d^2/4 := by
  have hb : 0≤a*m := mul_nonneg ha (by linarith only [hm])
  have hsq : (a*m)^2≤d^2 := sq_le_sq₀ hb hd |>.mpr ham
  have hp : 0≤a^2*m*(m-2) := mul_nonneg (mul_nonneg (sq_nonneg a) (by linarith only [hm])) (by linarith only [hm])
  nlinarith only [sq_nonneg (d-a*m), hp, hsq]

/-- The small-d mass estimate from actual windows, for a minimum at most d/2.
This bound is valid for all d<1/2, before comparison with the envelope. -/
theorem small_cutoff_mass (hΩ : Admissible Ω)
    (hz : ∀ g : Q, (0:ℝ)∈Ω g → g=0) {a d : ℝ} {σ : Q}
    (ha : 0<a) (hroot : a∈Ω σ)
    (hmin : ∀ g t,t∈Ω g → 0<t → a≤t)
    (hd : 0<d) (hdhi : d≤1/2) (had : a≤d/2) :
    prefixMass Ω d≤3*d^2/(4*(1-d)) := by
  let m : ℕ := ⌊d/a⌋₊
  have hm : 2≤m := (Nat.le_floor_iff (by positivity)).mpr (by
    rw [le_div_iff₀ ha]; norm_num; linarith only [had])
  have hmr : (2:ℝ)≤m := by exact_mod_cast hm
  have hmle : (m:ℝ)*a≤d := (le_div_iff₀ ha).mp (Nat.floor_le (by positivity))
  have hmlt : d<((m:ℝ)+1)*a := (div_lt_iff₀ ha).mp (Nat.lt_floor_add_one _)
  have hzero := mass_at_minimum hΩ (by linarith only [ha, had, hdhi] : a≤1/2) hmin
  have hrem : prefixMass (completed Ω) (d-m*a)=0 := by
    apply le_antisymm _ (prefixMass_nonneg _ _)
    exact (prefixMass_mono _ (by linarith only [hmlt] : d-m*a≤a)).trans_eq hzero
  have hsum : (∑ j∈Finset.range m,normalizedWindow Ω a (d-j*a))≤
      (∑ j∈Finset.range m,(d-j*a))/(1-d) := by
    rw [Finset.sum_div]
    apply Finset.sum_le_sum
    intro j hj
    have hjm : (j:ℝ)+1≤m := by exact_mod_cast Nat.succ_le_iff.mpr (Finset.mem_range.mp hj)
    have hj0 : (0:ℝ)≤j := Nat.cast_nonneg _
    have hp := mul_le_mul_of_nonneg_right hjm ha.le
    exact window_le_rational hΩ hz ha hroot (by nlinarith only [ha, hmle, hp]) (by nlinarith only [ha]) (by linarith only [ha, had, hdhi])
  rw [← completed_mass hΩ hdhi,mass_telescope ha d m,hrem,add_zero]
  calc a*(∑ j∈Finset.range m,normalizedWindow Ω a (d-j*a))
      ≤a*((∑ j∈Finset.range m,(d-j*a))/(1-d)) := mul_le_mul_of_nonneg_left hsum ha.le
    _ = a*((m:ℝ)*d-a*m*(m-1)/2)/(1-d) := by rw [arithmetic_strip_sum]; ring
    _ ≤ (3*d^2/4)/(1-d) := div_le_div_of_nonneg_right
      (arithmetic_strip_bound ha.le hd.le hmr (by linarith only [hmle])) (by linarith only [ha, had, hdhi])
    _ = 3*d^2/(4*(1-d)) := by rw [div_div]

end Erdos361.W0WindowEstimates
