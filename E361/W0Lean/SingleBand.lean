module
public import W0Lean.ExtendedWindow
public import W0Lean.CentralFilling
public import W0Lean.SmallCutoff

@[expose] public section


/-! The single-band bound for arbitrary finite abelian groups. -/
noncomputable section
open MeasureTheory Set
open scoped Pointwise
namespace Erdos361.W0SingleBand
open Erdos361.W0Contract Erdos361.W0Completion Erdos361.W0Foundations
open Erdos361.W0CentralFilling Erdos361.W0RootWindows Erdos361.W0ExtendedWindow
variable {Q : Type*} [Fintype Q] [AddCommGroup Q] {Ω : Q → Set ℝ}

def shifted (Ω : Q → Set ℝ) (c : ℝ) (q : Q) : Set ℝ :=
  {t | t+c∈completed Ω q}

theorem shifted_measurable (hΩ : Admissible Ω) (c : ℝ) (q : Q) :
    MeasurableSet (shifted Ω c q) :=
  (completed_measurable hΩ q).preimage (measurable_id.add_const c)

theorem shifted_density (c t : ℝ) :
    Erdos361.W0MeasuredFibers.density (shifted Ω c) t=Erdos361.W0ReflectionMass.density Ω (t+c) := by
  classical
  simp only [Erdos361.W0MeasuredFibers.density,Erdos361.W0ReflectionMass.density]
  congr 1

theorem shifted_sums_mem (hΩ : Admissible Ω)
    (hz : ∀ g : Q, (0:ℝ)∈Ω g → g=0) (c : ℝ) (n : ℕ)
    {p : ℝ × Q} (hp : p∈sums (shifted Ω c) n) : p.1+n*c∈completed Ω p.2 := by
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
theorem centered_mass_bound (hΩ : Admissible Ω)
    (hz : ∀ g : Q, (0:ℝ)∈Ω g → g=0) (n : ℕ) (hn : 2≤n)
    {R : ℝ} (hR : 0≤R) :
    prefixMass (completed Ω) (1/(n:ℝ)+R)-prefixMass (completed Ω) (1/(n:ℝ)-R)≤R := by
  have hn0 : (n:ℝ)≠0 := by exact_mod_cast (show n≠0 by omega)
  let c : ℝ := 1/(n:ℝ)
  have he : (∫ x in -R..R,Erdos361.W0MeasuredFibers.density (shifted Ω c) x)=
      prefixMass (completed Ω) (c+R)-prefixMass (completed Ω) (c-R) := by
    simp_rw [shifted_density]
    rw [intervalIntegral.integral_comp_add_right,← slice_integral hΩ]
    congr 1 <;> congr 1 <;> ring
  by_contra hh
  have hlarge : R<(∫ x in -R..R,Erdos361.W0MeasuredFibers.density (shifted Ω c) x) := by
    rw [he]
    exact lt_of_not_ge hh
  have hp := dense_symmetric_sums (shifted_measurable hΩ c) hR hlarge n hn (0:Q)
  have hm := shifted_sums_mem hΩ hz c n hp
  have hnc : (n:ℝ)*c=1 := by dsimp [c]; field_simp
  simp only [Prod.fst,Prod.snd,zero_add,hnc] at hm
  exact completed_avoids hm

/-- One-target interval filling bound in terms of the model's actual mass. -/
theorem interval_mass_bound (hΩ : Admissible Ω)
    (hz : ∀ g : Q, (0:ℝ)∈Ω g → g=0) (n : ℕ) (hn : 2≤n)
    {a d : ℝ} (had : a≤d) :
    prefixMass (completed Ω) d-prefixMass (completed Ω) a≤
      max (1/(n:ℝ)-a) (d-1/(n:ℝ)) := by
  let R := max (1/(n:ℝ)-a) (d-1/(n:ℝ))
  have hR : 0≤R := by
    have h1 := le_max_left (1/(n:ℝ)-a) (d-1/(n:ℝ))
    have h2 := le_max_right (1/(n:ℝ)-a) (d-1/(n:ℝ))
    dsimp [R]
    linarith
  have hlo : 1/(n:ℝ)-R≤a := by dsimp [R]; linarith [le_max_left (1/(n:ℝ)-a) (d-1/(n:ℝ))]
  have hhi : d≤1/(n:ℝ)+R := by dsimp [R]; linarith [le_max_right (1/(n:ℝ)-a) (d-1/(n:ℝ))]
  have hh := centered_mass_bound hΩ hz n hn hR
  have hl := prefixMass_mono (completed Ω) hlo
  have hr := prefixMass_mono (completed Ω) hhi
  linarith

/-- The two gamma witnesses appearing in the single-band estimate. -/
theorem single_band_envelope (r : ℕ) (hr : 2≤r) {d : ℝ} (hd : 0≤d)
    (hlo : 1/(r:ℝ)≤d) (hhi : d≤1/((r:ℝ)-1)) :
    max (1/((r:ℝ)*(r+1))) (d-1/(r:ℝ))≤envelope d := by
  have hr0 : (0:ℝ)<r := by exact_mod_cast (show 0<r by omega)
  have hr1 : (((r-1:ℕ):ℝ)+1)=(r:ℝ) := by rw [Nat.cast_sub (by omega : 1≤r)]; push_cast; ring
  have hr2 : (((r-1:ℕ):ℝ)+2)=(r:ℝ)+1 := by linarith
  have hA := Erdos361.W0SmallCutoff.first_band_lower (r-1) hd (by simpa only [hr1] using hlo)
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
theorem single_band_bound_index (hΩ : Admissible Ω)
    (hz : ∀ g : Q, (0:ℝ)∈Ω g → g=0) {a d : ℝ} {σ : Q}
    (ha : 0<a) (hroot : a∈Ω σ)
    (hmin : ∀ g t,t∈Ω g → 0<t → a≤t)
    (hd : 0≤d) (hd2 : d≤1/2) (had : a≤d) (hda : d≤2*a)
    (r : ℕ) (hr : 2≤r) :
    prefixMass Ω d≤max (1/((r:ℝ)*(r+1))) (d-1/(r:ℝ)) := by
  have hr0 : (0:ℝ)<r := by exact_mod_cast (show 0<r by omega)
  have hrp : (0:ℝ)<(r:ℝ)+1 := by positivity
  by_cases hac : a≤1/((r:ℝ)+1)
  · have hh := single_band_max_bound hΩ hz ha hroot (had.trans hd2) hmin hd hd2 hda r (by omega)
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
theorem w0_single_band (hΩ : Admissible Ω)
    (hz : ∀ g : Q, (0:ℝ)∈Ω g → g=0) {a d : ℝ} {σ : Q}
    (ha : 0<a) (hroot : a∈Ω σ)
    (hmin : ∀ g t,t∈Ω g → 0<t → a≤t)
    (hd : 0<d) (hd2 : d≤1/2) (hda : d≤2*a) : prefixMass Ω d≤envelope d := by
  by_cases had : a≤d
  · let r : ℕ := ⌈1/d⌉₊
    have hrlo : 1/d≤(r:ℝ) := Nat.le_ceil _
    have hrhi : (r:ℝ)<1/d+1 := Nat.ceil_lt_add_one (by positivity)
    have h2 : (2:ℝ)≤1/d := (le_div_iff₀ hd).mpr (by linarith)
    have hr : 2≤r := by exact_mod_cast h2.trans hrlo
    have hr0 : (0:ℝ)<r := by exact_mod_cast (show 0<r by omega)
    have hrm : (0:ℝ)<(r:ℝ)-1 := by
      have : (2:ℝ)≤r := by exact_mod_cast hr
      linarith
    have hlo : 1/(r:ℝ)≤d := by
      rw [div_le_iff₀ hr0]
      have hh := (div_le_iff₀ hd).mp hrlo
      nlinarith
    have hhi : d≤1/((r:ℝ)-1) := by
      rw [le_div_iff₀ hrm]
      have hh := (lt_div_iff₀ hd).mp (show (r:ℝ)-1<1/d by linarith)
      nlinarith
    exact (single_band_bound_index hΩ hz ha hroot hmin hd.le hd2 had hda r hr).trans
      (single_band_envelope r hr hd.le hlo hhi)
  · rw [Erdos361.W0Model.mass_zero_below_minimum hΩ hmin (le_of_not_ge had)]
    exact envelope_nonneg d

/-- The entire small-cutoff range, for models with a specified actual minimum. -/
theorem w0_small_cutoff (hΩ : Admissible Ω)
    (hz : ∀ g : Q, (0:ℝ)∈Ω g → g=0) {a d : ℝ} {σ : Q}
    (ha : 0<a) (hroot : a∈Ω σ)
    (hmin : ∀ g t,t∈Ω g → 0<t → a≤t)
    (hd : 0<d) (hdhi : d≤1/20) : prefixMass Ω d≤envelope d := by
  by_cases had : a≤d/2
  · exact Erdos361.W0SmallCutoff.w0_small_minimum hΩ hz ha hroot hmin hd hdhi had
  · exact w0_single_band hΩ hz ha hroot hmin hd (by linarith) (by linarith)

end Erdos361.W0SingleBand
