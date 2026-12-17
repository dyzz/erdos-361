module
public import W0Lean.WindowEstimates
public import W0Lean.EnvelopeLower

@[expose] public section


/-! Small cutoffs with a minimum no larger than half the cutoff.
The other minimum range remains the separate single-band obligation. -/
noncomputable section
open MeasureTheory Set
namespace Erdos361.W0SmallCutoff
open Erdos361.W0Contract Erdos361.W0Foundations Erdos361.W0EnvelopeLower
open Erdos361.W0WindowEstimates

/-- One complete first gamma band gives a lower bound for the envelope. -/
theorem first_band_lower (k : ℕ) {d : ℝ} (hd : 0≤d)
    (hk : 1/((k:ℝ)+1)≤d) :
    1/(((k:ℝ)+1)*((k:ℝ)+2))≤envelope d := by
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
    d^2/((1+d)*(1+2*d))≤envelope d := by
  let k : ℕ := ⌊1/d⌋₊
  have hk0 : (0:ℝ)≤k := Nat.cast_nonneg k
  have hklo : (k:ℝ)≤1/d := Nat.floor_le (by positivity)
  have hkhi : 1/d<(k:ℝ)+1 := Nat.lt_floor_add_one _
  have hprod : (k:ℝ)*d≤1 := (le_div_iff₀ hd).mp hklo
  have hprod' : 1<((k:ℝ)+1)*d := (div_lt_iff₀ hd).mp hkhi
  have h1 : (0:ℝ)<(k:ℝ)+1 := by positivity
  have h2 : (0:ℝ)<(k:ℝ)+2 := by positivity
  refine le_trans ?_ (first_band_lower k hd.le ((div_le_iff₀ h1).mpr (by nlinarith)))
  rw [div_le_div_iff₀ (by positivity : 0<(1+d)*(1+2*d)) (mul_pos h1 h2)]
  have hp1 : d*((k:ℝ)+1)≤1+d := by nlinarith
  have hp2 : d*((k:ℝ)+2)≤1+2*d := by nlinarith
  have hm := mul_le_mul hp1 hp2 (by positivity) (by positivity : 0≤1+d)
  nlinarith

/-- The small-cutoff branch of W0 for a minimum a≤d/2. -/
theorem w0_small_minimum {Q : Type*} [Fintype Q] [AddCommGroup Q]
    {Ω : Q → Set ℝ} (hΩ : Admissible Ω)
    (hz : ∀ g : Q, (0:ℝ)∈Ω g → g=0) {a d : ℝ} {σ : Q}
    (ha : 0<a) (hroot : a∈Ω σ)
    (hmin : ∀ g t,t∈Ω g → 0<t → a≤t)
    (hd : 0<d) (hdhi : d≤1/20) (had : a≤d/2) :
    prefixMass Ω d≤envelope d := by
  refine (small_cutoff_mass hΩ hz ha hroot hmin hd (by linarith) had).trans
    (le_trans ?_ (rational_envelope_lower hd))
  rw [div_le_div_iff₀ (by nlinarith : 0<4*(1-d)) (by positivity : 0<(1+d)*(1+2*d))]
  have hdsq : d^2≤(1/20:ℝ)^2 := (sq_le_sq₀ hd.le (by norm_num)).mpr hdhi
  have hc : 3*((1+d)*(1+2*d))≤4*(1-d) := by nlinarith
  have hh := mul_le_mul_of_nonneg_left hc (sq_nonneg d)
  nlinarith

end Erdos361.W0SmallCutoff
