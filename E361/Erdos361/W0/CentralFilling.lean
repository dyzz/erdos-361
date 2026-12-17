module
public import Erdos361.W0.MeasuredFibers
public import Erdos361.W0.IntegralBarrier

@[expose] public section


/-! Central interval filling for arbitrary finite abelian labels. -/
noncomputable section
open MeasureTheory Set
open scoped Pointwise
namespace Erdos361.W0CentralFilling
open Erdos361.W0MeasuredFibers Erdos361.W0IntegralBarrier
variable {Q : Type*} [Fintype Q] [AddCommGroup Q]

/-- Avoiding a prescribed zero-time triple forces at most half occupation of
every symmetric interval. The family need not be additive or closed. -/
theorem triple_integral_bound {B : Q → Set ℝ} (hm : ∀ q,MeasurableSet (B q))
    {R : ℝ} (hR : 0≤R) (target : Q)
    (hmiss : ∀ x y z : ℝ,∀ g h k : Q,
      x∈B g → y∈B h → z∈B k → x+y+z=0 → g+h+k=target → False) :
    (∫ x in -R..R,density B x)≤R := by
  let P : ℝ → ℝ := fun t => ∫ x in 0..t,density B x
  let N : ℝ → ℝ := fun t => ∫ x in -t..0,density B x
  have hp (t : ℝ) (ht : 0≤t) (hpt : t/2<P t) : density B (-t)=0 := by
    apply density_zero
    intro k hk
    have hh := pair_integral_bound hm ht (target-k) (by
      intro x hx g hxB hyB
      exact hmiss x (0+t-x) (-t) g (target-k-g) k hxB hyB hk (by ring) (by abel))
    change (∫ x in 0..t,density B x)≤(t-0)/2 at hh
    dsimp only [P] at hpt
    linarith
  have hn (t : ℝ) (ht : 0≤t) (hnt : t/2<N t) : density B t=0 := by
    apply density_zero
    intro k hk
    have hh := pair_integral_bound hm (by linarith : -t≤0) (target-k) (by
      intro x hx g hxB hyB
      exact hmiss x (-t+0-x) t g (target-k-g) k hxB hyB hk (by ring) (by abel))
    dsimp only [N] at hnt
    linarith
  have hj (a b : ℝ) : IntervalIntegrable (fun t => density B (-t)) volume a b := by
    simpa using (density_integrable hm (-a) (-b)).comp_sub_left 0
  let f : ℝ → ℝ := fun t => density B t+density B (-t)-1
  have hi (a b : ℝ) : IntervalIntegrable f volume a b :=
    ((density_integrable hm a b).add (hj a b)).sub
      (intervalIntegrable_const (c := (1:ℝ)))
  have he (t : ℝ) : (∫ x in 0..t,f x)=P t+N t-t := by
    dsimp only [f,P,N]
    rw [intervalIntegral.integral_sub
      ((density_integrable hm 0 t).add (hj 0 t))
      (intervalIntegrable_const (c := (1:ℝ))),
      intervalIntegral.integral_add (density_integrable hm 0 t)
        (hj 0 t),intervalIntegral.integral_comp_neg]
    simp
  have hz := primitive_nonpos hi hR (by
    intro t ht hFt
    rw [he] at hFt
    dsimp only [f]
    by_cases hpt : t/2<P t
    · rw [hp t ht.1 hpt]
      have hh := density_le_one B t
      linarith
    · have hnt : t/2<N t := by linarith
      rw [hn t ht.1 hnt]
      have hh := density_le_one B (-t)
      linarith)
  rw [he] at hz
  have hs := intervalIntegral.integral_add_adjacent_intervals
    (density_integrable hm (-R) 0) (density_integrable hm 0 R)
  dsimp only [P,N] at hz
  linarith

def points (B : Q → Set ℝ) : Set (ℝ × Q) := {p | p.1∈B p.2}

def sums (B : Q → Set ℝ) : ℕ → Set (ℝ × Q)
  | 0 => {0}
  | n+1 => points B+sums B n

theorem sums_add (B : Q → Set ℝ) (m n : ℕ) : sums B (m+n)=sums B m+sums B n := by
  induction m with
  | zero => simp [sums]
  | succ m ih => simpa only [Nat.succ_add,sums,ih] using (add_assoc (points B) (sums B m) (sums B n)).symm

theorem mem_sums_one {B : Q → Set ℝ} {x : ℝ} {q : Q} (hx : x∈B q) : (x,q)∈sums B 1 := by
  simpa [sums,points] using hx

theorem sums_add_mem {B : Q → Set ℝ} {m n : ℕ} {p q : ℝ × Q}
    (hp : p∈sums B m) (hq : q∈sums B n) : p+q∈sums B (m+n) := by
  rw [sums_add]
  exact Set.add_mem_add hp hq

theorem dense_symmetric_two {B : Q → Set ℝ} (hm : ∀ q,MeasurableSet (B q))
    {R : ℝ} (hR : 0≤R) (hlarge : R<(∫ x in -R..R,density B x)) (q : Q) :
    (0,q)∈sums B 2 := by
  by_contra hmiss
  have hh := pair_integral_bound hm (by linarith : -R≤R) q (by
    intro x hx g hg hh
    have hs := sums_add_mem (mem_sums_one hg) (mem_sums_one hh)
    have he : (x,g)+(-R+R-x,q-g)=(0,q) := by ext <;> simp
    rw [he] at hs
    exact hmiss hs)
  linarith

theorem dense_symmetric_three {B : Q → Set ℝ} (hm : ∀ q,MeasurableSet (B q))
    {R : ℝ} (hR : 0≤R) (hlarge : R<(∫ x in -R..R,density B x)) (q : Q) :
    (0,q)∈sums B 3 := by
  by_contra hmiss
  have hh := triple_integral_bound hm hR q (by
    intro x y z g h k hx hy hz ht hq
    have hs := sums_add_mem (sums_add_mem (mem_sums_one hx) (mem_sums_one hy)) (mem_sums_one hz)
    have he : ((x,g)+(y,h))+(z,k)=(0,q) := by ext <;> assumption
    rw [he] at hs
    exact hmiss hs)
  linarith

/-- All lengths at least two follow by combining lengths two and three. -/
theorem dense_symmetric_sums {B : Q → Set ℝ} (hm : ∀ q,MeasurableSet (B q))
    {R : ℝ} (hR : 0≤R) (hlarge : R<(∫ x in -R..R,density B x))
    (n : ℕ) (hn : 2≤n) (q : Q) : (0,q)∈sums B n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases h2 : n=2
    · subst n; exact dense_symmetric_two hm hR hlarge q
    by_cases h3 : n=3
    · subst n; exact dense_symmetric_three hm hR hlarge q
    have hn4 : 4≤n := by omega
    have hh := sums_add_mem (dense_symmetric_two hm hR hlarge (0:Q))
      (ih (n-2) (by omega) (by omega))
    simpa only [show 2+(n-2)=n by omega,Prod.mk_add_mk,zero_add] using hh

end Erdos361.W0CentralFilling
