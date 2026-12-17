module
public import Shortcut.W8LOW.WL.Q4WindowLawIntegral
public import Shortcut.W8LOW.WL.RootTargetQuotient
public import Shortcut.W8LOW.WL.Q4WindowLawEstimates
public import W0Lean.EnvelopeLower
public import W0Lean.CentralFilling
public import Shortcut.W8LOW.WL.Q4AnchoredWindow
public import W0Lean.Propagation

@[expose] public section


/-! merged module `Q4WindowLawClosed` (cj_cluster): `Q4WindowLawTerminalMass`, `Q4WindowLawSmallMinimum`, `Q4WindowLawExtended`, `Q4WindowLawSmallCutoff`, `Q4WindowLawSingleBand`, `Q4WindowLawProfile`, `Q4WindowLawClosed` -/

section
-- from `Q4WindowLawTerminalMass`
@[expose] public section


/-! The terminal-window mass estimate, proved by two explicit integral bounds. -/
noncomputable section
open MeasureTheory Set
namespace Shortcut.W8LOW.WL.CoreJiaWindowLawTerminalMass
open Erdos361.W0Contract CoreJiaRootCompletion Erdos361.W0Foundations
open CoreJiaWindowLawEstimates CoreJiaWindowLawIntegral

/-- A monotone 1-Lipschitz profile lies above its initial value and its terminal
slope-one cone. Integrating the two pieces proves the required sharp bound. -/
theorem terminal_integral_lower {G : ℝ → ℝ} (hc : Continuous G) (hm : Monotone G)
    (hl : ∀ x y,x ≤ y → G y ≤ G x+(y-x)) {a : ℝ} (ha : 0 ≤ a) (d : ℝ) :
    a*G (d-a)+(G d-G (d-a))^2/2 ≤ ∫ t in d-a..d,G t := by
  let w := G d-G (d-a)
  have hw0 : 0 ≤ w := sub_nonneg.mpr (hm (by linarith : d-a ≤ d))
  have hwa : w ≤ a := by have hh := hl (d-a) d (by linarith); dsimp [w]; linarith
  have hleft := intervalIntegral.integral_mono_on (μ := volume) (show d-a ≤ d-w by linarith)
    (intervalIntegrable_const (c := G (d-a))) (hc.intervalIntegrable (d-a) (d-w))
    (fun t ht => hm ht.1)
  have hright := intervalIntegral.integral_mono_on (μ := volume) (show d-w ≤ d by linarith)
    ((continuous_const.add continuous_id).intervalIntegrable (d-w) d)
    (hc.intervalIntegrable (d-w) d) (show ∀ t∈Icc (d-w) d,G d-d+t ≤ G t from by
      intro t ht
      have hh := hl t d ht.2
      linarith)
  have hsum := intervalIntegral.integral_add_adjacent_intervals
    (hc.intervalIntegrable (μ := volume) (d-a) (d-w)) (hc.intervalIntegrable (d-w) d)
  change (∫ t in d-w..d,G d-d+t) ≤ ∫ t in d-w..d,G t at hright
  rw [intervalIntegral.integral_add (f := fun _ : ℝ => G d-d) (g := fun t : ℝ => t)
    (intervalIntegrable_const (c := G d-d)) (continuous_id.intervalIntegrable _ _),
    integral_id] at hright
  simp only [intervalIntegral.integral_const,smul_eq_mul] at hleft hright
  dsimp only [w] at *
  nlinarith

open Erdos361.Final
variable {Q : Type*} [Fintype Q] [AddCommGroup Q] {Ω : Q → Set ℝ} {ν : Q}

/-- The actual prefix mass differs from the integrated window by at most the
terminal concentration term a*(z-z²/2), z being the actual window density. -/
theorem terminal_mass_bound (hΩ : TargetAdmissible Ω ν) {a : ℝ} (ha : 0<a) (d : ℝ) :
    prefixMass (completed Ω ν) d-windowIntegral Ω ν a d ≤ 
      a*(normalizedWindow Ω ν a d-(normalizedWindow Ω ν a d)^2/2) := by
  have hi := terminal_integral_lower (mass_continuous hΩ) (fun _ _ h => prefixMass_mono _ h)
    (fun _ _ h => prefixMass_lipschitz _ h) ha.le d
  rw [← window_integral_strip hΩ ha d] at hi
  have he : a*normalizedWindow Ω ν a d=
      prefixMass (completed Ω ν) d-prefixMass (completed Ω ν) (d-a) := by
    unfold normalizedWindow
    rw [mul_div_cancel₀ _ ha.ne']
  rw [← he] at hi
  have hmul := congrArg (fun x : ℝ => a*x) he
  have hp : 0 ≤ a*(a*(normalizedWindow Ω ν a d-(normalizedWindow Ω ν a d)^2/2)-
      (prefixMass (completed Ω ν) d-windowIntegral Ω ν a d)) := by nlinarith
  exact sub_nonneg.mp ((mul_nonneg_iff_of_pos_left ha).mp hp)

end Shortcut.W8LOW.WL.CoreJiaWindowLawTerminalMass
end
end
end

section
-- from `Q4WindowLawSmallMinimum`
@[expose] public section


/-! The small-minimum estimate used at the 22 corners, from actual model mass. -/
noncomputable section
open MeasureTheory Set
namespace Shortcut.W8LOW.WL.CoreJiaWindowLawSmallMinimum
open Erdos361.W0Contract CoreJiaRootCompletion Erdos361.W0Foundations
open CoreJiaWindowLawEstimates CoreJiaWindowLawIntegral CoreJiaWindowLawTerminalMass
open CoreJiaRootWindows
open Erdos361.Final
variable {Q : Type*} [Fintype Q] [AddCommGroup Q] {Ω : Q → Set ℝ} {ν : Q}

private theorem parabola_mono {z u : ℝ} (hzu : z ≤ u) (hu : u ≤ 1) : z-z^2/2 ≤ u-u^2/2 := by
  have hh := mul_nonneg (sub_nonneg.mpr hzu) (show 0 ≤ 2-u-z by linarith)
  nlinarith

/-- Any positive integer k with k*d ≤ 1 is permitted; floor(1/d) is the sharpest
choice in this family. No abstract mass-profile assumptions are left. -/
theorem small_minimum_estimate (hΩ : TargetAdmissible Ω ν)
    (hz : ∀ g : Q,(0:ℝ)∈Ω g → g=0) {a d : ℝ} {σ : Q}
    (ha : 0<a) (hroot : a∈Ω σ) (hqual : CoreJiaAnchoredWindow.ExtendedLaw Ω ν a) (ha2 : a ≤ 1/2)
    (hmin : ∀ g t,t∈Ω g → 0<t → a ≤ t)
    (hd : 0<d) (hd2 : d ≤ 1/2) (k : ℕ) (hk : 0<k) (hkd : k*d ≤ 1) :
    prefixMass Ω d ≤ (1-a)*d^2/2+((2*(k:ℝ)-1)*a)/(2*(k:ℝ)^2) := by
  have hI := window_integral_bound hΩ hz ha hroot hqual ha2 hmin hd (by linarith)
  have hT := terminal_mass_bound hΩ ha d
  have hzle := window_le_inv hΩ hz ha hroot hqual hd.le k hk hkd
  have hkreal : (0:ℝ)<k := by exact_mod_cast hk
  have hk1 : (1:ℝ) ≤ k := by exact_mod_cast hk
  have hu : 1/(k:ℝ) ≤ 1 := (div_le_one hkreal).mpr hk1
  have hP := mul_le_mul_of_nonneg_left (parabola_mono hzle hu) ha.le
  have he : a*(1/(k:ℝ)-(1/(k:ℝ))^2/2)=((2*(k:ℝ)-1)*a)/(2*(k:ℝ)^2) := by
    field_simp
  rw [he] at hP
  rw [completed_mass hΩ hd2] at hT
  linarith


end Shortcut.W8LOW.WL.CoreJiaWindowLawSmallMinimum
end
end
end

section
-- from `Q4WindowLawExtended`
@[expose] public section


/-! Stronger cutoff exclusion used by the single-band argument.
The strict cutoff 1+s is essential: equality is not asserted. -/
noncomputable section
open MeasureTheory Set
namespace Shortcut.W8LOW.WL.CoreJiaWindowLawExtended

open Erdos361.W0Contract CoreJiaRootCompletion Erdos361.W0Foundations
open CoreJiaRootWindows CoreJiaWindowLawEstimates
open Erdos361.Final
variable {Q : Type*} [Fintype Q] [AddCommGroup Q] {Ω : Q → Set ℝ} {ν : Q}

/-- Integer window iteration remains valid up to the strict extended cutoff. -/
theorem window_iterated_extended (hΩ : TargetAdmissible Ω ν)
    (hz : ∀ g : Q, (0:ℝ)∈Ω g → g=0) {a : ℝ} {σ : Q}
    (ha : 0<a) (hroot : a∈Ω σ) (hqual : CoreJiaAnchoredWindow.ExtendedLaw Ω ν a) {t : ℝ} (ht : 0 ≤ t) (n : ℕ)
    (hnt : n*t<1+a) : n*normalizedWindow Ω ν a t ≤ normalizedWindow Ω ν a (n*t) := by
  induction n with
  | zero => simpa using window_nonneg (Ω := Ω) (ν := ν) ha 0
  | succ n ih =>
    have hn : (n:ℝ)*t<1+a := by
      simp only [Nat.cast_add,Nat.cast_one] at hnt
      nlinarith
    have hs := hqual
      (mul_nonneg (Nat.cast_nonneg n) ht) ht
      (by simpa only [Nat.cast_add,Nat.cast_one,add_mul,one_mul] using hnt)
    have hs' : normalizedWindow Ω ν a (n*t)+normalizedWindow Ω ν a t ≤ 
        normalizedWindow Ω ν a (n*t+t) := by
      unfold normalizedWindow
      rw [← add_div]
      exact div_le_div_of_nonneg_right hs ha.le
    have hi := ih hn
    simp only [Nat.cast_add,Nat.cast_one,add_mul,one_mul]
    linarith

/-- A prefix fitting in a single minimum-width strip has mass at most a/n. -/
theorem single_strip_prefix_strict (hΩ : TargetAdmissible Ω ν)
    (hz : ∀ g : Q, (0:ℝ)∈Ω g → g=0) {a b : ℝ} {σ : Q}
    (ha : 0<a) (hroot : a∈Ω σ) (hqual : CoreJiaAnchoredWindow.ExtendedLaw Ω ν a) (ha2 : a ≤ 1/2)
    (hmin : ∀ g t,t∈Ω g → 0<t → a ≤ t)
    (hb : 0 ≤ b) (hba : b ≤ 2*a) (n : ℕ) (hn : 0<n) (hnb : n*b<1+a) :
    prefixMass (completed Ω ν) b ≤ a/(n:ℝ) := by
  have hm := (window_iterated_extended hΩ hz ha hroot hqual hb n hnb).trans (window_le_one ha (n*b))
  have hz0 := mass_at_minimum hΩ ha2 hmin
  have hzero : prefixMass (completed Ω ν) (b-a)=0 := by
    apply le_antisymm _ (prefixMass_nonneg _ _)
    exact (prefixMass_mono _ (by linarith : b-a ≤ a)).trans_eq hz0
  unfold normalizedWindow at hm
  rw [hzero,sub_zero] at hm
  have hnreal : (0:ℝ)<n := by exact_mod_cast hn
  rw [le_div_iff₀ hnreal]
  have hp := (div_le_iff₀ ha).mp (show n*prefixMass (completed Ω ν) b/a ≤ 1 by simpa [mul_div_assoc] using hm)
  nlinarith

/-- Continuity supplies the non-strict boundary n*b=1+a; it does not assert
that the projected target is absent at that boundary. -/
theorem single_strip_prefix (hΩ : TargetAdmissible Ω ν)
    (hz : ∀ g : Q, (0:ℝ)∈Ω g → g=0) {a b : ℝ} {σ : Q}
    (ha : 0<a) (hroot : a∈Ω σ) (hqual : CoreJiaAnchoredWindow.ExtendedLaw Ω ν a) (ha2 : a ≤ 1/2)
    (hmin : ∀ g t,t∈Ω g → 0<t → a ≤ t)
    (hb : 0 ≤ b) (hba : b ≤ 2*a) (n : ℕ) (hn : 0<n) (hnb : n*b ≤ 1+a) :
    prefixMass (completed Ω ν) b ≤ a/(n:ℝ) := by
  apply le_of_forall_pos_le_add
  intro ε hε
  by_cases hbε : b ≤ ε
  · have hm := prefixMass_le (completed Ω ν) hb
    have hp : 0 ≤ a/(n:ℝ) := by positivity
    linarith
  · have hb' : 0 ≤ b-ε := by linarith
    have hnreal : (0:ℝ)<n := by exact_mod_cast hn
    have hp := single_strip_prefix_strict hΩ hz ha hroot hqual ha2 hmin hb'
      (by linarith : b-ε ≤ 2*a) n hn (by nlinarith)
    have hl := prefixMass_lipschitz (completed Ω ν) (d₁ := b-ε) (d₂ := b) (by linarith)
    linarith

/-- The first single-band estimate, uniform in every finite abelian label group. -/
theorem single_band_max_bound (hΩ : TargetAdmissible Ω ν)
    (hz : ∀ g : Q, (0:ℝ)∈Ω g → g=0) {a d : ℝ} {σ : Q}
    (ha : 0<a) (hroot : a∈Ω σ) (hqual : CoreJiaAnchoredWindow.ExtendedLaw Ω ν a) (ha2 : a ≤ 1/2)
    (hmin : ∀ g t,t∈Ω g → 0<t → a ≤ t)
    (hd : 0 ≤ d) (hd2 : d ≤ 1/2) (hda : d ≤ 2*a) (n : ℕ) (hn : 0<n) :
    prefixMass Ω d ≤ max (a/(n:ℝ)) (d-1/(n:ℝ)) := by
  have hnr : (0:ℝ)<n := by exact_mod_cast hn
  rw [← completed_mass hΩ hd2]
  by_cases hdcut : d ≤ (1+a)/(n:ℝ)
  · exact (single_strip_prefix hΩ hz ha hroot hqual ha2 hmin hd hda n hn
      (by have hh := (le_div_iff₀ hnr).mp hdcut; nlinarith)).trans (le_max_left _ _)
  · have hb : (1+a)/(n:ℝ) ≤ d := le_of_not_ge hdcut
    have hp := single_strip_prefix hΩ hz ha hroot hqual ha2 hmin (by positivity)
      (hb.trans hda) n hn (by field_simp; nlinarith)
    have hl := prefixMass_lipschitz (completed Ω ν) hb
    have he : a/(n:ℝ)+(d-(1+a)/(n:ℝ))=d-1/(n:ℝ) := by ring
    exact (show prefixMass (completed Ω ν) d ≤ d-1/(n:ℝ) by linarith).trans (le_max_right _ _)

end Shortcut.W8LOW.WL.CoreJiaWindowLawExtended
end
end
end

section
-- from `Q4WindowLawSmallCutoff`
@[expose] public section


/-! Small cutoffs with a minimum no larger than half the cutoff.
The other minimum range remains the separate single-band obligation. -/
noncomputable section
open Erdos361.Final
open MeasureTheory Set
namespace Shortcut.W8LOW.WL.CoreJiaWindowLawSmallCutoff
open Erdos361.W0Contract Erdos361.W0Foundations Erdos361.W0EnvelopeLower
open CoreJiaWindowLawEstimates

/-- One complete first gamma band gives a lower bound for the envelope. -/
theorem first_band_lower (k : ℕ) {d : ℝ} (hd : 0 ≤ d)
    (hk : 1/((k:ℝ)+1) ≤ d) :
    1/(((k:ℝ)+1)*((k:ℝ)+2)) ≤ envelope d := by
  have h1 : (0:ℝ)<(k:ℝ)+1 := by positivity
  have h2 : (0:ℝ)<(k:ℝ)+2 := by positivity
  have hh := intervals_le_envelope (n := 1) k hd
    (fun _ => 1/((k:ℝ)+2)) (fun _ => 1/((k:ℝ)+1))
    (fun _ => by positivity)
    (fun _ => (div_le_div_iff₀ h2 h1).mpr (by linarith)) (fun _ => hk)
    (fun _ x hx => Set.mem_iUnion.mpr ⟨0,by simpa using hx⟩)
    (fun i j hij => False.elim (hij (Subsingleton.elim i j)))
  simp only [Fin.sum_univ_one] at hh
  have he : 1/((k:ℝ)+1)-1/((k:ℝ)+2)=1/(((k:ℝ)+1)*((k:ℝ)+2)) := by
    field_simp
    ring
  rwa [he] at hh

/-- A uniform lower witness, obtained from floor(1/d) without an envelope formula. -/
theorem rational_envelope_lower {d : ℝ} (hd : 0<d) :
    d^2/((1+d)*(1+2*d)) ≤ envelope d := by
  let k : ℕ := ⌊1/d⌋₊
  have hk0 : (0:ℝ) ≤ k := Nat.cast_nonneg k
  have hklo : (k:ℝ) ≤ 1/d := Nat.floor_le (by positivity)
  have hkhi : 1/d<(k:ℝ)+1 := Nat.lt_floor_add_one _
  have hprod : (k:ℝ)*d ≤ 1 := (le_div_iff₀ hd).mp hklo
  have hprod' : 1<((k:ℝ)+1)*d := (div_lt_iff₀ hd).mp hkhi
  have h1 : (0:ℝ)<(k:ℝ)+1 := by positivity
  have h2 : (0:ℝ)<(k:ℝ)+2 := by positivity
  refine le_trans ?_ (first_band_lower k hd.le ((div_le_iff₀ h1).mpr (by nlinarith)))
  rw [div_le_div_iff₀ (by positivity : 0<(1+d)*(1+2*d)) (mul_pos h1 h2)]
  have hp1 : d*((k:ℝ)+1) ≤ 1+d := by nlinarith
  have hp2 : d*((k:ℝ)+2) ≤ 1+2*d := by nlinarith
  have hm := mul_le_mul hp1 hp2 (by positivity) (by positivity : 0 ≤ 1+d)
  nlinarith

/-- The small-cutoff branch of W0 for a minimum a ≤ d/2. -/
theorem w0_small_minimum {Q : Type*} [Fintype Q] [AddCommGroup Q]
    {Ω : Q → Set ℝ} {ν : Q} (hΩ : TargetAdmissible Ω ν)
    (hz : ∀ g : Q, (0:ℝ)∈Ω g → g=0) {a d : ℝ} {σ : Q}
    (ha : 0<a) (hroot : a∈Ω σ) (hqual : CoreJiaAnchoredWindow.ExtendedLaw Ω ν a)
    (hmin : ∀ g t,t∈Ω g → 0<t → a ≤ t)
    (hd : 0<d) (hdhi : d ≤ 1/20) (had : a ≤ d/2) :
    prefixMass Ω d ≤ envelope d := by
  refine (small_cutoff_mass hΩ hz ha hroot hqual hmin hd (by linarith) had).trans
    (le_trans ?_ (rational_envelope_lower hd))
  rw [div_le_div_iff₀ (by nlinarith : 0<4*(1-d)) (by positivity : 0<(1+d)*(1+2*d))]
  have hdsq : d^2 ≤ (1/20:ℝ)^2 := (sq_le_sq₀ hd.le (by norm_num)).mpr hdhi
  have hc : 3*((1+d)*(1+2*d)) ≤ 4*(1-d) := by nlinarith
  have hh := mul_le_mul_of_nonneg_left hc (sq_nonneg d)
  nlinarith

end Shortcut.W8LOW.WL.CoreJiaWindowLawSmallCutoff
end
end
end

section
-- from `Q4WindowLawSingleBand`
@[expose] public section


/-! The single-band bound for arbitrary finite abelian groups. -/
noncomputable section
open MeasureTheory Set
open scoped Pointwise
namespace Shortcut.W8LOW.WL.CoreJiaWindowLawSingleBand
open Erdos361.W0Contract CoreJiaRootCompletion Erdos361.W0Foundations
open Erdos361.W0CentralFilling CoreJiaRootWindows CoreJiaWindowLawExtended
open Erdos361.Final
variable {Q : Type*} [Fintype Q] [AddCommGroup Q] {Ω : Q → Set ℝ} {ν : Q}

def shifted (Ω : Q → Set ℝ) (ν : Q) (c : ℝ) (q : Q) : Set ℝ :=
  {t | t+c∈completed Ω ν q}

theorem shifted_measurable (hΩ : TargetAdmissible Ω ν) (c : ℝ) (q : Q) :
    MeasurableSet (shifted Ω ν c q) :=
  (completed_measurable hΩ q).preimage (measurable_id.add_const c)

theorem shifted_density (c t : ℝ) :
    Erdos361.W0MeasuredFibers.density (shifted Ω ν c) t=CoreJiaRootReflection.density Ω ν (t+c) := by
  classical
  simp only [Erdos361.W0MeasuredFibers.density,CoreJiaRootReflection.density]
  congr 1

theorem shifted_sums_mem (hΩ : TargetAdmissible Ω ν)
    (hz : ∀ g : Q, (0:ℝ)∈Ω g → g=0) (c : ℝ) (n : ℕ)
    {p : ℝ × Q} (hp : p∈sums (shifted Ω ν c) n) : p.1+n*c∈completed Ω ν p.2 := by
  induction n generalizing p with
  | zero =>
    have hp0 : p=0 := hp
    subst p
    simpa using completed_origin hΩ
  | succ n ih =>
    obtain ⟨u,hu,v,hv,rfl⟩ := hp
    have hh := completed_additive hΩ hz hu (ih hv)
    convert hh using 1 <;> simp only [Prod.fst_add,Prod.snd_add,Nat.cast_add,Nat.cast_one] <;> ring

/-- Every symmetric interval centred at 1/n has at most its half-length in mass.
This supplies the one-target filling bound, uniformly over all finite labels. -/
theorem centered_mass_bound (hΩ : TargetAdmissible Ω ν)
    (hz : ∀ g : Q, (0:ℝ)∈Ω g → g=0) (n : ℕ) (hn : 2 ≤ n)
    {R : ℝ} (hR : 0 ≤ R) :
    prefixMass (completed Ω ν) (1/(n:ℝ)+R)-prefixMass (completed Ω ν) (1/(n:ℝ)-R) ≤ R := by
  have hn0 : (n:ℝ)≠0 := by exact_mod_cast (show n≠0 by omega)
  let c : ℝ := 1/(n:ℝ)
  have he : (∫ x in -R..R,Erdos361.W0MeasuredFibers.density (shifted Ω ν c) x)=
      prefixMass (completed Ω ν) (c+R)-prefixMass (completed Ω ν) (c-R) := by
    simp_rw [shifted_density]
    rw [intervalIntegral.integral_comp_add_right,← slice_integral hΩ]
    congr 1 <;> congr 1 <;> ring
  by_contra hh
  have hlarge : R<(∫ x in -R..R,Erdos361.W0MeasuredFibers.density (shifted Ω ν c) x) := by
    rw [he]
    exact lt_of_not_ge hh
  have hp := dense_symmetric_sums (shifted_measurable hΩ c) hR hlarge n hn ν
  have hm := shifted_sums_mem hΩ hz c n hp
  have hnc : (n:ℝ)*c=1 := by dsimp [c]; field_simp
  simp only [Prod.fst,Prod.snd,zero_add,hnc] at hm
  exact completed_avoids hm

/-- One-target interval filling bound in terms of the model's actual mass. -/
theorem interval_mass_bound (hΩ : TargetAdmissible Ω ν)
    (hz : ∀ g : Q, (0:ℝ)∈Ω g → g=0) (n : ℕ) (hn : 2 ≤ n)
    {a d : ℝ} (had : a ≤ d) :
    prefixMass (completed Ω ν) d-prefixMass (completed Ω ν) a ≤ 
      max (1/(n:ℝ)-a) (d-1/(n:ℝ)) := by
  let R := max (1/(n:ℝ)-a) (d-1/(n:ℝ))
  have hR : 0 ≤ R := by
    have h1 := le_max_left (1/(n:ℝ)-a) (d-1/(n:ℝ))
    have h2 := le_max_right (1/(n:ℝ)-a) (d-1/(n:ℝ))
    dsimp [R]
    linarith
  have hlo : 1/(n:ℝ)-R ≤ a := by dsimp [R]; linarith [le_max_left (1/(n:ℝ)-a) (d-1/(n:ℝ))]
  have hhi : d ≤ 1/(n:ℝ)+R := by dsimp [R]; linarith [le_max_right (1/(n:ℝ)-a) (d-1/(n:ℝ))]
  have hh := centered_mass_bound hΩ hz n hn hR
  have hl := prefixMass_mono (completed Ω ν) hlo
  have hr := prefixMass_mono (completed Ω ν) hhi
  linarith

/-- The two gamma witnesses appearing in the single-band estimate. -/
theorem single_band_envelope (r : ℕ) (hr : 2 ≤ r) {d : ℝ} (hd : 0 ≤ d)
    (hlo : 1/(r:ℝ) ≤ d) (hhi : d ≤ 1/((r:ℝ)-1)) :
    max (1/((r:ℝ)*(r+1))) (d-1/(r:ℝ)) ≤ envelope d := by
  have hr0 : (0:ℝ)<r := by exact_mod_cast (show 0<r by omega)
  have hr1 : (((r-1:ℕ):ℝ)+1)=(r:ℝ) := by rw [Nat.cast_sub (by omega : 1 ≤ r)]; push_cast; ring
  have hr2 : (((r-1:ℕ):ℝ)+2)=(r:ℝ)+1 := by linarith
  have hA := CoreJiaWindowLawSmallCutoff.first_band_lower (r-1) hd (by simpa only [hr1] using hlo)
  rw [hr1,hr2] at hA
  have hr3 : (((r-2:ℕ):ℝ)+2)=(r:ℝ) := by rw [Nat.cast_sub hr]; push_cast; ring
  have hr4 : (((r-2:ℕ):ℝ)+1)=(r:ℝ)-1 := by linarith
  have hB := Erdos361.W0EnvelopeLower.intervals_le_envelope (n := 1) (r-2) hd
    (fun _ => 1/(r:ℝ)) (fun _ => d) (fun _ => by positivity) (fun _ => hlo) (fun _ => le_rfl)
    (fun _ x hx => Set.mem_iUnion.mpr ⟨0,by
      simp only [Nat.cast_zero,zero_add,hr3,hr4]
      exact ⟨hx.1,hx.2.trans_le hhi⟩⟩)
    (fun i j hij => False.elim (hij (Subsingleton.elim i j)))
  simp only [Fin.sum_univ_one] at hB
  exact max_le hA hB

/-- Exact single-band upper bound; the index need not be tied to d here. -/
theorem single_band_bound_index (hΩ : TargetAdmissible Ω ν)
    (hz : ∀ g : Q, (0:ℝ)∈Ω g → g=0) {a d : ℝ} {σ : Q}
    (ha : 0<a) (hroot : a∈Ω σ) (hqual : CoreJiaAnchoredWindow.ExtendedLaw Ω ν a)
    (hmin : ∀ g t,t∈Ω g → 0<t → a ≤ t)
    (hd : 0 ≤ d) (hd2 : d ≤ 1/2) (had : a ≤ d) (hda : d ≤ 2*a)
    (r : ℕ) (hr : 2 ≤ r) :
    prefixMass Ω d ≤ max (1/((r:ℝ)*(r+1))) (d-1/(r:ℝ)) := by
  have hr0 : (0:ℝ)<r := by exact_mod_cast (show 0<r by omega)
  have hrp : (0:ℝ)<(r:ℝ)+1 := by positivity
  by_cases hac : a ≤ 1/((r:ℝ)+1)
  · have hh := single_band_max_bound hΩ hz ha hroot hqual (had.trans hd2) hmin hd hd2 hda r (by omega)
    refine hh.trans (max_le_max ?_ le_rfl)
    have he : (1/((r:ℝ)+1))/(r:ℝ)=1/((r:ℝ)*(r+1)) := by rw [div_div,mul_comm]
    rw [← he]
    exact div_le_div_of_nonneg_right hac hr0.le
  · have hh := interval_mass_bound hΩ hz r hr had
    rw [mass_at_minimum hΩ (had.trans hd2) hmin,sub_zero,completed_mass hΩ hd2] at hh
    refine hh.trans (max_le_max ?_ le_rfl)
    have he : 1/(r:ℝ)-1/((r:ℝ)+1)=1/((r:ℝ)*(r+1)) := by field_simp; ring
    rw [← he]
    linarith

/-- The whole single-band branch of W0, including a=d/2 and a>d. -/
theorem w0_single_band (hΩ : TargetAdmissible Ω ν)
    (hz : ∀ g : Q, (0:ℝ)∈Ω g → g=0) {a d : ℝ} {σ : Q}
    (ha : 0<a) (hroot : a∈Ω σ) (hqual : CoreJiaAnchoredWindow.ExtendedLaw Ω ν a)
    (hmin : ∀ g t,t∈Ω g → 0<t → a ≤ t)
    (hd : 0<d) (hd2 : d ≤ 1/2) (hda : d ≤ 2*a) : prefixMass Ω d ≤ envelope d := by
  by_cases had : a ≤ d
  · let r : ℕ := ⌈1/d⌉₊
    have hrlo : 1/d ≤ (r:ℝ) := Nat.le_ceil _
    have hrhi : (r:ℝ)<1/d+1 := Nat.ceil_lt_add_one (by positivity)
    have h2 : (2:ℝ) ≤ 1/d := (le_div_iff₀ hd).mpr (by linarith)
    have hr : 2 ≤ r := by exact_mod_cast h2.trans hrlo
    have hr0 : (0:ℝ)<r := by exact_mod_cast (show 0<r by omega)
    have hrm : (0:ℝ)<(r:ℝ)-1 := by
      have : (2:ℝ) ≤ r := by exact_mod_cast hr
      linarith
    have hlo : 1/(r:ℝ) ≤ d := by
      rw [div_le_iff₀ hr0]
      have hh := (div_le_iff₀ hd).mp hrlo
      nlinarith
    have hhi : d ≤ 1/((r:ℝ)-1) := by
      rw [le_div_iff₀ hrm]
      have hh := (lt_div_iff₀ hd).mp (show (r:ℝ)-1<1/d by linarith)
      nlinarith
    exact (single_band_bound_index hΩ hz ha hroot hqual hmin hd.le hd2 had hda r hr).trans
      (single_band_envelope r hr hd.le hlo hhi)
  · rw [CoreJiaRootWindows.mass_zero_below_minimum hΩ hmin (le_of_not_ge had)]
    exact envelope_nonneg d

/-- The entire small-cutoff range, for models with a specified actual minimum. -/
theorem w0_small_cutoff (hΩ : TargetAdmissible Ω ν)
    (hz : ∀ g : Q, (0:ℝ)∈Ω g → g=0) {a d : ℝ} {σ : Q}
    (ha : 0<a) (hroot : a∈Ω σ) (hqual : CoreJiaAnchoredWindow.ExtendedLaw Ω ν a)
    (hmin : ∀ g t,t∈Ω g → 0<t → a ≤ t)
    (hd : 0<d) (hdhi : d ≤ 1/20) : prefixMass Ω d ≤ envelope d := by
  by_cases had : a ≤ d/2
  · exact CoreJiaWindowLawSmallCutoff.w0_small_minimum hΩ hz ha hroot hqual hmin hd hdhi had
  · exact w0_single_band hΩ hz ha hroot hqual hmin hd (by linarith) (by linarith)

end Shortcut.W8LOW.WL.CoreJiaWindowLawSingleBand
end
end
end

section
-- from `Q4WindowLawProfile`
@[expose] public section
noncomputable section
open Set
namespace Shortcut.W8LOW.WL.CoreJiaWindowLawProfile
open Erdos361.Final Erdos361.W0Contract Erdos361.W0Foundations
open Erdos361.W0CertificateProfile CoreJiaRootCompletion CoreJiaRootReflection CoreJiaRootWindows
variable {Q : Type*} [Fintype Q] [AddCommGroup Q] {Ω : Q → Set ℝ} {ν : Q}
/-- Every interface row follows from the actual completed model. -/
theorem of_model (hΩ : TargetAdmissible Ω ν)
    (hz : ∀ g : Q,(0:ℝ)∈Ω g → g=0) {a : ℝ} {σ : Q}
    (ha : 0<a) (hroot : a∈Ω σ) (ha2 : a≤1/2)
    (hmin : ∀ g t,t∈Ω g → 0<t → a≤t) (hqual : CoreJiaAnchoredWindow.ExtendedLaw Ω ν a) :
    Profile a (prefixMass (completed Ω ν)) := by
  refine ⟨ha,ha2,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · exact prefixMass_nonneg _
  · exact fun t ht => mass_le_half hΩ ht
  · exact fun t ht => mass_nonpos ht
  · exact mass_at_minimum hΩ ha2 hmin
  · intro x y hxy
    exact sub_nonpos.mpr (prefixMass_mono _ hxy)
  · intro x y hxy
    have hh := prefixMass_lipschitz (completed Ω ν) hxy
    linarith
  · exact fun t ht ht1 => mass_reflection hΩ ht ht1
  · intro n hn x y hx hy hxy
    have hh := CoreJiaAnchoredWindow.multiple_window_sum_of_law hΩ hz ha hroot hqual n hx hy hxy
    linarith
  · intro n x y hxy
    have hh := multiple_window_monotone hΩ hz hroot n hxy
    linarith
  · intro x y hx hy
    have hh := CoreJiaRootTimeDirection.prefix_sum hΩ hz hroot ha2 hmin hx hy
    linarith
  · intro n x hx
    have hh := CoreJiaRootTimeDirection.prefix_iterated hΩ hz hroot ha2 hmin hx n
    linarith
  · intro r s x y hx hy
    have hh := CoreJiaRootTimeDirection.anchored_sum hΩ hz hroot r s hx hy
    linarith
  · intro n s x y hxy
    have hh := CoreJiaRootTimeDirection.dilate_slice hΩ hz hroot hxy n s
    linarith
  · intro r n x y z hxy hpos hrz
    have hh := CoreJiaRootTimeDirection.satellite_sum hΩ hz hroot hxy hpos r n hrz
    linarith



end Shortcut.W8LOW.WL.CoreJiaWindowLawProfile
end
end
end

section
-- from `Q4WindowLawClosed`
@[expose] public section
noncomputable section
open Set
namespace Shortcut.W8LOW.WL.CoreJiaWindowLawClosed
open Erdos361.Final Erdos361.W0Contract Erdos361.W0Foundations
variable {Q : Type*} [Fintype Q] [AddCommGroup Q] {Ω : Q → Set ℝ} {ν : Q}
set_option maxHeartbeats 800000
/-- Full half-window bound for an actual qualified minimum. -/
theorem qualified_minimum_bound (hΩ : TargetAdmissible Ω ν)
    (hz : ∀ g : Q, (0:ℝ)∈Ω g → g=0) {a : ℝ} {σ : Q}
    (ha : 0<a) (hr : a∈Ω σ) (hqual : CoreJiaAnchoredWindow.ExtendedLaw Ω ν a)
    (hmin : ∀ g t,t∈Ω g → 0<t → a ≤ t)
    {d : ℝ} (hd : 0<d) (hd2 : d ≤ 1/2) : prefixMass Ω d ≤ envelope d := by
  by_cases ha2 : a ≤ 1/2
  swap
  · rw [CoreJiaRootWindows.mass_zero_below_minimum hΩ hmin (hd2.trans (le_of_not_ge ha2))]
    exact envelope_nonneg d
  by_cases hsmall : d ≤ 1/20
  · exact CoreJiaWindowLawSingleBand.w0_small_cutoff hΩ hz ha hr hqual hmin hd hsmall
  have hp := CoreJiaWindowLawProfile.of_model hΩ hz ha hr ha2 hmin hqual
  have hc0 : prefixMass Ω (11/210:ℝ) ≤ (1/420:ℝ) := by
    by_cases hlo : a ≤ (32129/1588019:ℝ)
    · have hs := CoreJiaWindowLawSmallMinimum.small_minimum_estimate hΩ hz ha hr hqual ha2 hmin
        (d := (11/210:ℝ)) (by norm_num) (by norm_num) 19 (by norm_num) (by norm_num)
      nlinarith
    by_cases hhi : (11/420:ℝ) ≤ a
    · have hs := CoreJiaWindowLawSingleBand.w0_single_band hΩ hz ha hr hqual hmin
        (d := (11/210:ℝ)) (by norm_num) (by norm_num) (by linarith)
      simpa only [Erdos361.W0AllCorners.envelope_11_210] using hs
    have hs := Erdos361.W0CertifiedCorners.profile_corner_11_210 hp (lt_of_not_ge hlo) (lt_of_not_ge hhi)
    rwa [CoreJiaRootCompletion.completed_mass hΩ (by norm_num)] at hs
  have hc1 : prefixMass Ω (21/380:ℝ) ≤ (1/380:ℝ) := by
    by_cases hlo : a ≤ (25839/1227779:ℝ)
    · have hs := CoreJiaWindowLawSmallMinimum.small_minimum_estimate hΩ hz ha hr hqual ha2 hmin
        (d := (21/380:ℝ)) (by norm_num) (by norm_num) 18 (by norm_num) (by norm_num)
      nlinarith
    by_cases hhi : (21/760:ℝ) ≤ a
    · have hs := CoreJiaWindowLawSingleBand.w0_single_band hΩ hz ha hr hqual hmin
        (d := (21/380:ℝ)) (by norm_num) (by norm_num) (by linarith)
      simpa only [Erdos361.W0AllCorners.envelope_21_380] using hs
    have hs := Erdos361.W0CertifiedCorners.profile_corner_21_380 hp (lt_of_not_ge hlo) (lt_of_not_ge hhi)
    rwa [CoreJiaRootCompletion.completed_mass hΩ (by norm_num)] at hs
  have hc2 : prefixMass Ω (10/171:ℝ) ≤ (1/342:ℝ) := by
    by_cases hlo : a ≤ (20519/936053:ℝ)
    · have hs := CoreJiaWindowLawSmallMinimum.small_minimum_estimate hΩ hz ha hr hqual ha2 hmin
        (d := (10/171:ℝ)) (by norm_num) (by norm_num) 17 (by norm_num) (by norm_num)
      nlinarith
    by_cases hhi : (5/171:ℝ) ≤ a
    · have hs := CoreJiaWindowLawSingleBand.w0_single_band hΩ hz ha hr hqual hmin
        (d := (10/171:ℝ)) (by norm_num) (by norm_num) (by linarith)
      simpa only [Erdos361.W0AllCorners.envelope_10_171] using hs
    have hs := Erdos361.W0CertifiedCorners.profile_corner_10_171 hp (lt_of_not_ge hlo) (lt_of_not_ge hhi)
    rwa [CoreJiaRootCompletion.completed_mass hΩ (by norm_num)] at hs
  have hc3 : prefixMass Ω (19/306:ℝ) ≤ (1/306:ℝ) := by
    by_cases hlo : a ≤ (16064/702575:ℝ)
    · have hs := CoreJiaWindowLawSmallMinimum.small_minimum_estimate hΩ hz ha hr hqual ha2 hmin
        (d := (19/306:ℝ)) (by norm_num) (by norm_num) 16 (by norm_num) (by norm_num)
      nlinarith
    by_cases hhi : (19/612:ℝ) ≤ a
    · have hs := CoreJiaWindowLawSingleBand.w0_single_band hΩ hz ha hr hqual hmin
        (d := (19/306:ℝ)) (by norm_num) (by norm_num) (by linarith)
      simpa only [Erdos361.W0AllCorners.envelope_19_306] using hs
    have hs := Erdos361.W0CertifiedCorners.profile_corner_19_306 hp (lt_of_not_ge hlo) (lt_of_not_ge hhi)
    rwa [CoreJiaRootCompletion.completed_mass hΩ (by norm_num)] at hs
  have hc4 : prefixMass Ω (9/136:ℝ) ≤ (1/272:ℝ) := by
    by_cases hlo : a ≤ (12375/518159:ℝ)
    · have hs := CoreJiaWindowLawSmallMinimum.small_minimum_estimate hΩ hz ha hr hqual ha2 hmin
        (d := (9/136:ℝ)) (by norm_num) (by norm_num) 15 (by norm_num) (by norm_num)
      nlinarith
    by_cases hhi : (9/272:ℝ) ≤ a
    · have hs := CoreJiaWindowLawSingleBand.w0_single_band hΩ hz ha hr hqual hmin
        (d := (9/136:ℝ)) (by norm_num) (by norm_num) (by linarith)
      simpa only [Erdos361.W0AllCorners.envelope_9_136] using hs
    have hs := Erdos361.W0CertifiedCorners.profile_corner_9_136 hp (lt_of_not_ge hlo) (lt_of_not_ge hhi)
    rwa [CoreJiaRootCompletion.completed_mass hΩ (by norm_num)] at hs
  have hc5 : prefixMass Ω (17/240:ℝ) ≤ (1/240:ℝ) := by
    by_cases hlo : a ≤ (9359/374639:ℝ)
    · have hs := CoreJiaWindowLawSmallMinimum.small_minimum_estimate hΩ hz ha hr hqual ha2 hmin
        (d := (17/240:ℝ)) (by norm_num) (by norm_num) 14 (by norm_num) (by norm_num)
      nlinarith
    by_cases hhi : (17/480:ℝ) ≤ a
    · have hs := CoreJiaWindowLawSingleBand.w0_single_band hΩ hz ha hr hqual hmin
        (d := (17/240:ℝ)) (by norm_num) (by norm_num) (by linarith)
      simpa only [Erdos361.W0AllCorners.envelope_17_240] using hs
    have hs := Erdos361.W0CertifiedCorners.profile_corner_17_240 hp (lt_of_not_ge hlo) (lt_of_not_ge hhi)
    rwa [CoreJiaRootCompletion.completed_mass hΩ (by norm_num)] at hs
  have hc6 : prefixMass Ω (8/105:ℝ) ≤ (1/210:ℝ) := by
    by_cases hlo : a ≤ (6929/264809:ℝ)
    · have hs := CoreJiaWindowLawSmallMinimum.small_minimum_estimate hΩ hz ha hr hqual ha2 hmin
        (d := (8/105:ℝ)) (by norm_num) (by norm_num) 13 (by norm_num) (by norm_num)
      nlinarith
    by_cases hhi : (4/105:ℝ) ≤ a
    · have hs := CoreJiaWindowLawSingleBand.w0_single_band hΩ hz ha hr hqual hmin
        (d := (8/105:ℝ)) (by norm_num) (by norm_num) (by linarith)
      simpa only [Erdos361.W0AllCorners.envelope_8_105] using hs
    have hs := Erdos361.W0CertifiedCorners.profile_corner_8_105 hp (lt_of_not_ge hlo) (lt_of_not_ge hhi)
    rwa [CoreJiaRootCompletion.completed_mass hΩ (by norm_num)] at hs
  have hc7 : prefixMass Ω (15/182:ℝ) ≤ (1/182:ℝ) := by
    by_cases hlo : a ≤ (5004/182363:ℝ)
    · have hs := CoreJiaWindowLawSmallMinimum.small_minimum_estimate hΩ hz ha hr hqual ha2 hmin
        (d := (15/182:ℝ)) (by norm_num) (by norm_num) 12 (by norm_num) (by norm_num)
      nlinarith
    by_cases hhi : (15/364:ℝ) ≤ a
    · have hs := CoreJiaWindowLawSingleBand.w0_single_band hΩ hz ha hr hqual hmin
        (d := (15/182:ℝ)) (by norm_num) (by norm_num) (by linarith)
      simpa only [Erdos361.W0AllCorners.envelope_15_182] using hs
    have hs := Erdos361.W0CertifiedCorners.profile_corner_15_182 hp (lt_of_not_ge hlo) (lt_of_not_ge hhi)
    rwa [CoreJiaRootCompletion.completed_mass hΩ (by norm_num)] at hs
  have hc8 : prefixMass Ω (7/78:ℝ) ≤ (1/156:ℝ) := by
    by_cases hlo : a ≤ (3509/121835:ℝ)
    · have hs := CoreJiaWindowLawSmallMinimum.small_minimum_estimate hΩ hz ha hr hqual ha2 hmin
        (d := (7/78:ℝ)) (by norm_num) (by norm_num) 11 (by norm_num) (by norm_num)
      nlinarith
    by_cases hhi : (7/156:ℝ) ≤ a
    · have hs := CoreJiaWindowLawSingleBand.w0_single_band hΩ hz ha hr hqual hmin
        (d := (7/78:ℝ)) (by norm_num) (by norm_num) (by linarith)
      simpa only [Erdos361.W0AllCorners.envelope_7_78] using hs
    have hs := Erdos361.W0CertifiedCorners.profile_corner_7_78 hp (lt_of_not_ge hlo) (lt_of_not_ge hhi)
    rwa [CoreJiaRootCompletion.completed_mass hΩ (by norm_num)] at hs
  have hc9 : prefixMass Ω (13/132:ℝ) ≤ (1/132:ℝ) := by
    by_cases hlo : a ≤ (2375/78539:ℝ)
    · have hs := CoreJiaWindowLawSmallMinimum.small_minimum_estimate hΩ hz ha hr hqual ha2 hmin
        (d := (13/132:ℝ)) (by norm_num) (by norm_num) 10 (by norm_num) (by norm_num)
      nlinarith
    by_cases hhi : (13/264:ℝ) ≤ a
    · have hs := CoreJiaWindowLawSingleBand.w0_single_band hΩ hz ha hr hqual hmin
        (d := (13/132:ℝ)) (by norm_num) (by norm_num) (by linarith)
      simpa only [Erdos361.W0AllCorners.envelope_13_132] using hs
    have hs := Erdos361.W0CertifiedCorners.profile_corner_13_132 hp (lt_of_not_ge hlo) (lt_of_not_ge hhi)
    rwa [CoreJiaRootCompletion.completed_mass hΩ (by norm_num)] at hs
  have hc10 : prefixMass Ω (6/55:ℝ) ≤ (1/110:ℝ) := by
    by_cases hlo : a ≤ (1539/48509:ℝ)
    · have hs := CoreJiaWindowLawSmallMinimum.small_minimum_estimate hΩ hz ha hr hqual ha2 hmin
        (d := (6/55:ℝ)) (by norm_num) (by norm_num) 9 (by norm_num) (by norm_num)
      nlinarith
    by_cases hhi : (3/55:ℝ) ≤ a
    · have hs := CoreJiaWindowLawSingleBand.w0_single_band hΩ hz ha hr hqual hmin
        (d := (6/55:ℝ)) (by norm_num) (by norm_num) (by linarith)
      simpa only [Erdos361.W0AllCorners.envelope_6_55] using hs
    have hs := Erdos361.W0CertifiedCorners.profile_corner_6_55 hp (lt_of_not_ge hlo) (lt_of_not_ge hhi)
    rwa [CoreJiaRootCompletion.completed_mass hΩ (by norm_num)] at hs
  have hc11 : prefixMass Ω (11/90:ℝ) ≤ (1/90:ℝ) := by
    by_cases hlo : a ≤ (944/28439:ℝ)
    · have hs := CoreJiaWindowLawSmallMinimum.small_minimum_estimate hΩ hz ha hr hqual ha2 hmin
        (d := (11/90:ℝ)) (by norm_num) (by norm_num) 8 (by norm_num) (by norm_num)
      nlinarith
    by_cases hhi : (11/180:ℝ) ≤ a
    · have hs := CoreJiaWindowLawSingleBand.w0_single_band hΩ hz ha hr hqual hmin
        (d := (11/90:ℝ)) (by norm_num) (by norm_num) (by linarith)
      simpa only [Erdos361.W0AllCorners.envelope_11_90] using hs
    have hs := Erdos361.W0CertifiedCorners.profile_corner_11_90 hp (lt_of_not_ge hlo) (lt_of_not_ge hhi)
    rwa [CoreJiaRootCompletion.completed_mass hΩ (by norm_num)] at hs
  have hc12 : prefixMass Ω (5/36:ℝ) ≤ (1/72:ℝ) := by
    by_cases hlo : a ≤ (539/15623:ℝ)
    · have hs := CoreJiaWindowLawSmallMinimum.small_minimum_estimate hΩ hz ha hr hqual ha2 hmin
        (d := (5/36:ℝ)) (by norm_num) (by norm_num) 7 (by norm_num) (by norm_num)
      nlinarith
    by_cases hhi : (5/72:ℝ) ≤ a
    · have hs := CoreJiaWindowLawSingleBand.w0_single_band hΩ hz ha hr hqual hmin
        (d := (5/36:ℝ)) (by norm_num) (by norm_num) (by linarith)
      simpa only [Erdos361.W0AllCorners.envelope_5_36] using hs
    have hs := Erdos361.W0CertifiedCorners.profile_corner_5_36 hp (lt_of_not_ge hlo) (lt_of_not_ge hhi)
    rwa [CoreJiaRootCompletion.completed_mass hΩ (by norm_num)] at hs
  have hc13 : prefixMass Ω (9/56:ℝ) ≤ (1/56:ℝ) := by
    by_cases hlo : a ≤ (279/7895:ℝ)
    · have hs := CoreJiaWindowLawSmallMinimum.small_minimum_estimate hΩ hz ha hr hqual ha2 hmin
        (d := (9/56:ℝ)) (by norm_num) (by norm_num) 6 (by norm_num) (by norm_num)
      nlinarith
    by_cases hhi : (9/112:ℝ) ≤ a
    · have hs := CoreJiaWindowLawSingleBand.w0_single_band hΩ hz ha hr hqual hmin
        (d := (9/56:ℝ)) (by norm_num) (by norm_num) (by linarith)
      simpa only [Erdos361.W0AllCorners.envelope_9_56] using hs
    have hs := Erdos361.W0CertifiedCorners.profile_corner_9_56 hp (lt_of_not_ge hlo) (lt_of_not_ge hhi)
    rwa [CoreJiaRootCompletion.completed_mass hΩ (by norm_num)] at hs
  have hc14 : prefixMass Ω (4/21:ℝ) ≤ (1/42:ℝ) := by
    by_cases hlo : a ≤ (125/3569:ℝ)
    · have hs := CoreJiaWindowLawSmallMinimum.small_minimum_estimate hΩ hz ha hr hqual ha2 hmin
        (d := (4/21:ℝ)) (by norm_num) (by norm_num) 5 (by norm_num) (by norm_num)
      nlinarith
    by_cases hhi : (2/21:ℝ) ≤ a
    · have hs := CoreJiaWindowLawSingleBand.w0_single_band hΩ hz ha hr hqual hmin
        (d := (4/21:ℝ)) (by norm_num) (by norm_num) (by linarith)
      simpa only [Erdos361.W0AllCorners.envelope_4_21] using hs
    have hs := Erdos361.W0CertifiedCorners.profile_corner_4_21 hp (lt_of_not_ge hlo) (lt_of_not_ge hhi)
    rwa [CoreJiaRootCompletion.completed_mass hΩ (by norm_num)] at hs
  have hc15 : prefixMass Ω (7/30:ℝ) ≤ (1/30:ℝ) := by
    by_cases hlo : a ≤ (44/1379:ℝ)
    · have hs := CoreJiaWindowLawSmallMinimum.small_minimum_estimate hΩ hz ha hr hqual ha2 hmin
        (d := (7/30:ℝ)) (by norm_num) (by norm_num) 4 (by norm_num) (by norm_num)
      nlinarith
    by_cases hhi : (7/60:ℝ) ≤ a
    · have hs := CoreJiaWindowLawSingleBand.w0_single_band hΩ hz ha hr hqual hmin
        (d := (7/30:ℝ)) (by norm_num) (by norm_num) (by linarith)
      simpa only [Erdos361.W0AllCorners.envelope_7_30] using hs
    have hs := Erdos361.W0CertifiedCorners.profile_corner_7_30 hp (lt_of_not_ge hlo) (lt_of_not_ge hhi)
    rwa [CoreJiaRootCompletion.completed_mass hΩ (by norm_num)] at hs
  have hc16 : prefixMass Ω (79/280:ℝ) ≤ (1/20:ℝ) := by
    by_cases hlo : a ≤ (351/8191:ℝ)
    · have hs := CoreJiaWindowLawSmallMinimum.small_minimum_estimate hΩ hz ha hr hqual ha2 hmin
        (d := (79/280:ℝ)) (by norm_num) (by norm_num) 3 (by norm_num) (by norm_num)
      nlinarith
    by_cases hhi : (79/560:ℝ) ≤ a
    · have hs := CoreJiaWindowLawSingleBand.w0_single_band hΩ hz ha hr hqual hmin
        (d := (79/280:ℝ)) (by norm_num) (by norm_num) (by linarith)
      simpa only [Erdos361.W0AllCorners.envelope_79_280] using hs
    have hs := Erdos361.W0CertifiedCorners.profile_corner_79_280 hp (lt_of_not_ge hlo) (lt_of_not_ge hhi)
    rwa [CoreJiaRootCompletion.completed_mass hΩ (by norm_num)] at hs
  have hc17 : prefixMass Ω (921/3080:ℝ) ≤ (3/56:ℝ) := by
    by_cases hlo : a ≤ (1513431/39797831:ℝ)
    · have hs := CoreJiaWindowLawSmallMinimum.small_minimum_estimate hΩ hz ha hr hqual ha2 hmin
        (d := (921/3080:ℝ)) (by norm_num) (by norm_num) 3 (by norm_num) (by norm_num)
      nlinarith
    by_cases hhi : (921/6160:ℝ) ≤ a
    · have hs := CoreJiaWindowLawSingleBand.w0_single_band hΩ hz ha hr hqual hmin
        (d := (921/3080:ℝ)) (by norm_num) (by norm_num) (by linarith)
      simpa only [Erdos361.W0AllCorners.envelope_921_3080] using hs
    have hs := Erdos361.W0CertifiedCorners.profile_corner_921_3080 hp (lt_of_not_ge hlo) (lt_of_not_ge hhi)
    rwa [CoreJiaRootCompletion.completed_mass hΩ (by norm_num)] at hs
  have hc18 : prefixMass Ω (67/220:ℝ) ≤ (3/55:ℝ) := by
    by_cases hlo : a ≤ (7119/201599:ℝ)
    · have hs := CoreJiaWindowLawSmallMinimum.small_minimum_estimate hΩ hz ha hr hqual ha2 hmin
        (d := (67/220:ℝ)) (by norm_num) (by norm_num) 3 (by norm_num) (by norm_num)
      nlinarith
    by_cases hhi : (67/440:ℝ) ≤ a
    · have hs := CoreJiaWindowLawSingleBand.w0_single_band hΩ hz ha hr hqual hmin
        (d := (67/220:ℝ)) (by norm_num) (by norm_num) (by linarith)
      simpa only [Erdos361.W0AllCorners.envelope_67_220] using hs
    have hs := Erdos361.W0CertifiedCorners.profile_corner_67_220 hp (lt_of_not_ge hlo) (lt_of_not_ge hhi)
    rwa [CoreJiaRootCompletion.completed_mass hΩ (by norm_num)] at hs
  have hc19 : prefixMass Ω (23/60:ℝ) ≤ (1/12:ℝ) := by
    by_cases hlo : a ≤ (71/2171:ℝ)
    · have hs := CoreJiaWindowLawSmallMinimum.small_minimum_estimate hΩ hz ha hr hqual ha2 hmin
        (d := (23/60:ℝ)) (by norm_num) (by norm_num) 2 (by norm_num) (by norm_num)
      nlinarith
    by_cases hhi : (23/120:ℝ) ≤ a
    · have hs := CoreJiaWindowLawSingleBand.w0_single_band hΩ hz ha hr hqual hmin
        (d := (23/60:ℝ)) (by norm_num) (by norm_num) (by linarith)
      simpa only [Erdos361.W0AllCorners.envelope_23_60] using hs
    have hs := Erdos361.W0CertifiedCorners.profile_corner_23_60 hp (lt_of_not_ge hlo) (lt_of_not_ge hhi)
    rwa [CoreJiaRootCompletion.completed_mass hΩ (by norm_num)] at hs
  have hc20 : prefixMass Ω (59/140:ℝ) ≤ (1/10:ℝ) := by
    by_cases hlo : a ≤ (439/11219:ℝ)
    · have hs := CoreJiaWindowLawSmallMinimum.small_minimum_estimate hΩ hz ha hr hqual ha2 hmin
        (d := (59/140:ℝ)) (by norm_num) (by norm_num) 2 (by norm_num) (by norm_num)
      nlinarith
    by_cases hhi : (59/280:ℝ) ≤ a
    · have hs := CoreJiaWindowLawSingleBand.w0_single_band hΩ hz ha hr hqual hmin
        (d := (59/140:ℝ)) (by norm_num) (by norm_num) (by linarith)
      simpa only [Erdos361.W0AllCorners.envelope_59_140] using hs
    have hs := Erdos361.W0CertifiedCorners.profile_corner_59_140 hp (lt_of_not_ge hlo) (lt_of_not_ge hhi)
    rwa [CoreJiaRootCompletion.completed_mass hΩ (by norm_num)] at hs
  have hc21 : prefixMass Ω (37/84:ℝ) ≤ (3/28:ℝ) := by
    by_cases hlo : a ≤ (143/3923:ℝ)
    · have hs := CoreJiaWindowLawSmallMinimum.small_minimum_estimate hΩ hz ha hr hqual ha2 hmin
        (d := (37/84:ℝ)) (by norm_num) (by norm_num) 2 (by norm_num) (by norm_num)
      nlinarith
    by_cases hhi : (37/168:ℝ) ≤ a
    · have hs := CoreJiaWindowLawSingleBand.w0_single_band hΩ hz ha hr hqual hmin
        (d := (37/84:ℝ)) (by norm_num) (by norm_num) (by linarith)
      simpa only [Erdos361.W0AllCorners.envelope_37_84] using hs
    have hs := Erdos361.W0CertifiedCorners.profile_corner_37_84 hp (lt_of_not_ge hlo) (lt_of_not_ge hhi)
    rwa [CoreJiaRootCompletion.completed_mass hΩ (by norm_num)] at hs
  exact Erdos361.W0Propagation.propagate (prefixMass Ω)
    (fun _ _ h => prefixMass_mono Ω h) (fun _ _ h => prefixMass_lipschitz Ω h)
    hc0 hc1 hc2 hc3 hc4 hc5 hc6 hc7 hc8 hc9 hc10 hc11 hc12 hc13 hc14 hc15 hc16 hc17 hc18 hc19 hc20 hc21 d (le_of_not_ge hsmall) hd2


end Shortcut.W8LOW.WL.CoreJiaWindowLawClosed
end
end
end
