module
public import W0Lean.TimeDirection
public import W0Lean.WindowSum
public import W0Lean.QuotientModel

@[expose] public section


/-! Semantic row interface, proved below for every original admissible model. -/
noncomputable section
open Set
namespace Erdos361.W0CertificateProfile
open Erdos361.W0Contract Erdos361.W0Completion Erdos361.W0Foundations
open Erdos361.W0RootWindows Erdos361.W0ReflectionMass Erdos361.W0Model
open Erdos361.W0QuotientModel

structure Profile (a : ℝ) (G : ℝ → ℝ) : Prop where
  a_pos : 0 < a
  a_half : a ≤ 1/2
  nonneg : ∀ t, 0 ≤ G t
  upper : ∀ t, t ≤ 1 → G t ≤ 1/2
  nonpos : ∀ t, t ≤ 0 → G t = 0
  minimum : G a = 0
  mono : ∀ x y, x ≤ y → G x - G y ≤ 0
  lip : ∀ x y, x ≤ y → G y - G x ≤ y-x
  reflection : ∀ t, 0 ≤ t → t ≤ 1 → G (1-t)-G t = 1/2-t
  window_sum : ∀ (n : ℕ), 0<n → ∀ x y, 0≤x → 0≤y → x+y≤1 →
    G x-G (x-n*a)+G y-G (y-n*a)-G (x+y)+G (x+y-n*a) ≤ 0
  window_mono : ∀ (n : ℕ) x y, x≤y →
    G x-G (x-n*a)-G y+G (y-n*a) ≤ 0
  prefix_sum : ∀ x y, a≤x → a≤y → G x+G y-G (x+y)+G (2*a) ≤ 0
  prefix_iterated : ∀ (n : ℕ) x, a≤x → n*G x-G (n*x)+G (n*a) ≤ 0
  anchored_sum : ∀ (r s : ℕ) x y, r*a≤x → s*a≤y →
    G x+G y-G (r*a)-G (s*a)-G (x+y)+G ((r+s)*a) ≤ 0
  dilate_slice : ∀ (n s : ℕ) x y, x≤y →
    n*G y-n*G x-G (n*y+s*a)+G (n*x+s*a) ≤ 0
  satellite_sum : ∀ (r n : ℕ) x y z, x≤y → G x<G y → r*a≤z →
    G y-G x+n*G z-n*G (r*a)-G (y+n*z)+G (x+n*(r*a)) ≤ 0

variable {Q : Type*} [Fintype Q] [AddCommGroup Q] {Ω : Q → Set ℝ}

/-- Every interface row follows from the actual completed model. -/
theorem of_model (hΩ : Admissible Ω)
    (hz : ∀ g : Q,(0:ℝ)∈Ω g → g=0) {a : ℝ} {σ : Q}
    (ha : 0<a) (hroot : a∈Ω σ) (ha2 : a≤1/2)
    (hmin : ∀ g t,t∈Ω g → 0<t → a≤t) :
    Profile a (prefixMass (completed Ω)) := by
  refine ⟨ha,ha2,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · exact prefixMass_nonneg _
  · exact fun t ht => mass_le_half hΩ ht
  · exact fun t ht => mass_nonpos ht
  · exact mass_at_minimum hΩ ha2 hmin
  · intro x y hxy
    exact sub_nonpos.mpr (prefixMass_mono _ hxy)
  · intro x y hxy
    have hh := prefixMass_lipschitz (completed Ω) hxy
    linarith
  · exact fun t ht ht1 => mass_reflection hΩ ht ht1
  · intro n hn x y hx hy hxy
    have hh := Erdos361.W0WindowSum.multiple_window_sum hΩ hz ha hroot n hn hx hy hxy
    linarith
  · intro n x y hxy
    have hh := multiple_window_monotone hΩ hz hroot n hxy
    linarith
  · intro x y hx hy
    have hh := Erdos361.W0TimeDirection.prefix_sum hΩ hz hroot ha2 hmin hx hy
    linarith
  · intro n x hx
    have hh := Erdos361.W0TimeDirection.prefix_iterated hΩ hz hroot ha2 hmin hx n
    linarith
  · intro r s x y hx hy
    have hh := Erdos361.W0TimeDirection.anchored_sum hΩ hz hroot r s hx hy
    linarith
  · intro n s x y hxy
    have hh := Erdos361.W0TimeDirection.dilate_slice hΩ hz hroot hxy n s
    linarith
  · intro r n x y z hxy hpos hrz
    have hh := Erdos361.W0TimeDirection.satellite_sum hΩ hz hroot hxy hpos r n hrz
    linarith

/-- The zero-time quotient supplies a profile with exactly the original mass on
[0,1/2], without an extra assumption on the original zero-time labels. -/
theorem exists_profile (hΩ : Admissible Ω) {a : ℝ} {σ : Q}
    (ha : 0<a) (hroot : a∈Ω σ) (ha2 : a≤1/2)
    (hmin : ∀ g t,t∈Ω g → 0<t → a≤t) :
    ∃ G : ℝ → ℝ, Profile a G ∧ ∀ d, d≤1/2 → G d=prefixMass Ω d := by
  have hq := quotient_admissible hΩ
  have hz : ∀ g,(0:ℝ)∈quotientFiber hΩ g → g=0 :=
    fun g hg => (quotient_zero_iff hΩ g).mp hg
  have hqr : a∈quotientFiber hΩ (QuotientAddGroup.mk' (zeroSubgroup hΩ) σ) :=
    ⟨σ,rfl,hroot⟩
  have hqm : ∀ g t,t∈quotientFiber hΩ g → 0<t → a≤t := by
    rintro g t ⟨q,hq,ht⟩ hpos
    exact hmin q t ht hpos
  refine ⟨prefixMass (completed (quotientFiber hΩ)),of_model hq hz ha hqr ha2 hqm,?_⟩
  intro d hd
  rw [completed_mass hq hd,quotient_mass]

/-- A universally certified profile bound transfers to the original model. -/
theorem model_bound (hΩ : Admissible Ω) {a d v : ℝ} {σ : Q}
    (ha : 0<a) (hroot : a∈Ω σ) (ha2 : a≤1/2)
    (hmin : ∀ g t,t∈Ω g → 0<t → a≤t) (hd : d≤1/2)
    (hc : ∀ G : ℝ → ℝ, Profile a G → G d≤v) : prefixMass Ω d≤v := by
  obtain ⟨G,hG,he⟩ := exists_profile hΩ ha hroot ha2 hmin
  rw [← he d hd]
  exact hc G hG


end Erdos361.W0CertificateProfile
