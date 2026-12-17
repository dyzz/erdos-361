module
public import BearingGap.Certificates.C00
public import BearingGap.Certificates.C02
public import BearingGap.Certificates.C04
public import BearingGap.Certificates.C11
public import BearingGap.Certificates.C12
public import BearingGap.LargeRoots
public import BearingGap.Core
public import BearingGap.Coverage
public import BearingGap.Transfer
public import BearingGap.Far
public import BearingGap.Candidates
public import BearingGap.Completion
public import BearingGap.ReflectionMass
public import BearingGap.TimeDirection
public import BearingGap.CarrierAlgebra
public import BearingGap.WindowSum
public import BearingGap.Realization
public import BearingGap.OutsideTemplates

@[expose] public section


noncomputable section
open Set MeasureTheory
namespace Erdos361.LocalStability
open Erdos361.W0Contract Erdos361.W0Foundations Erdos361.ZeroFibre
open Erdos361.W0MeasuredFibers
variable {Q : Type*} [Fintype Q] [AddCommGroup Q] {Ω : Q → Set ℝ} {nu : Q}

def band (Ω : Q → Set ℝ) (l r : ℝ) : ℝ := prefixMass Ω r-prefixMass Ω l
def hole (Ω : Q → Set ℝ) (l r : ℝ) : ℝ := r-l-band Ω l r

theorem hole_nonneg {l r : ℝ} (hlr : l≤r) : 0≤hole Ω l r := by
  have := prefixMass_lipschitz Ω hlr
  unfold hole band
  linarith

theorem slice_integral (hΩ : TargetAdmissible Ω nu) {l r : ℝ} (hl : 0≤l) (hlr : l≤r) :
    (∫ t in l..r,density Ω t)=band Ω l r := by
  have hm := fun g => (hΩ.closed g).measurableSet
  have hh := intervalIntegral.integral_add_adjacent_intervals
    (density_integrable hm 0 l) (density_integrable hm l r)
  rw [integral_eq_prefix hm hl,integral_eq_prefix hm (hl.trans hlr)] at hh
  unfold band
  linarith

theorem subband_lower {l r u v : ℝ} (hlu : l≤u) (hvr : v≤r) :
    v-u-hole Ω l r ≤ band Ω u v := by
  have h1 := prefixMass_lipschitz Ω hlu
  have h2 := prefixMass_lipschitz Ω hvr
  unfold hole band
  linarith

/-- A strict overlap larger than twice the total hole contains every sum label. -/
theorem dense_pair_interior (hΩ : TargetAdmissible Ω nu) {l r s : ℝ}
    (hl : 0≤l) (hlr : l≤r)
    (hsL : 2*(l+hole Ω l r)<s) (hsR : s<2*(r-hole Ω l r)) (g : Q) : s∈Ω g := by
  have hh := hole_nonneg (Ω := Ω) hlr
  by_contra hn
  have hm := fun g => (hΩ.closed g).measurableSet
  by_cases hs : s≤l+r
  · have hls : l≤s-l := by linarith
    have hp := pair_integral_bound hm hls g (by
      intro x _ q hx hy
      have ha := hΩ.additive q (g-q) x (l+(s-l)-x) hx hy
      exact hn (by simpa using ha))
    rw [slice_integral hΩ hl hls] at hp
    have hb := subband_lower (Ω := Ω) (l := l) (r := r) (u := l) (v := s-l) le_rfl (by linarith)
    linarith
  · have hsr : s-r≤r := by linarith
    have hs0 : 0≤s-r := by linarith
    have hp := pair_integral_bound hm hsr g (by
      intro x _ q hx hy
      have ha := hΩ.additive q (g-q) x ((s-r)+r-x) hx hy
      exact hn (by simpa using ha))
    rw [slice_integral hΩ hs0 hsr] at hp
    have hb := subband_lower (Ω := Ω) (l := l) (r := r) (u := s-r) (v := r) (by linarith) le_rfl
    linarith

def Filled (Ω : Q → Set ℝ) (l r : ℝ) : Prop := ∀ g t,l≤t → t≤r → t∈Ω g

theorem closed_fill (hΩ : TargetAdmissible Ω nu) {l r : ℝ} (hlr : l<r)
    (hi : ∀ g t,l<t → t<r → t∈Ω g) : Filled Ω l r := by
  intro g t hlt htr
  have hs : Ioo l r⊆Ω g := fun x hx => hi g x hx.1 hx.2
  have hc := closure_minimal hs (hΩ.closed g)
  rw [closure_Ioo hlr.ne] at hc
  exact hc ⟨hlt,htr⟩

theorem dense_pair (hΩ : TargetAdmissible Ω nu) {l r : ℝ}
    (hl : 0≤l) (hh : hole Ω l r<(r-l)/4) (hlr : l≤r) :
    Filled Ω (2*(l+hole Ω l r)) (2*(r-hole Ω l r)) := by
  apply closed_fill hΩ (by have := hole_nonneg (Ω := Ω) hlr; linarith)
  exact fun g t ht ht' => dense_pair_interior hΩ hl hlr ht ht' g

/-- Dense filling of every integer sum, without a minimum-root hypothesis. -/
theorem dense_fill (hΩ : TargetAdmissible Ω nu) {l r : ℝ}
    (hl : 0≤l) (hlr : l≤r) (hh : hole Ω l r<(r-l)/4)
    (q : ℕ) (hq : 2≤q) :
    Filled Ω (q*(l+hole Ω l r)) (q*(r-hole Ω l r)) := by
  induction q, hq using Nat.le_induction with
  | base => simpa using dense_pair hΩ hl hh hlr
  | succ q hq ih =>
    have hnon := hole_nonneg (Ω := Ω) hlr
    have hqr : (2:ℝ)≤q := by exact_mod_cast hq
    apply closed_fill hΩ (by
      have hp := mul_pos (show (0:ℝ)<q+1 by linarith) (show 0<r-l-2*hole Ω l r by linarith)
      push_cast
      nlinarith)
    intro g t htL htR
    let u := max l (t-q*(r-hole Ω l r))
    let v := min r (t-q*(l+hole Ω l r))
    have hspan : hole Ω l r<v-u := by
      have hp := mul_nonneg (show (0:ℝ)≤q-2 by linarith)
        (show 0≤r-l-2*hole Ω l r by linarith)
      simp only [Nat.cast_add,Nat.cast_one,add_mul] at htL htR
      dsimp [u,v]
      by_cases hu : l≤t-q*(r-hole Ω l r)
      · by_cases hv : r≤t-q*(l+hole Ω l r)
        · rw [max_eq_right hu,min_eq_left hv]; nlinarith
        · rw [max_eq_right hu,min_eq_right (le_of_not_ge hv)]; nlinarith
      · by_cases hv : r≤t-q*(l+hole Ω l r)
        · rw [max_eq_left (le_of_not_ge hu),min_eq_left hv]; nlinarith
        · rw [max_eq_left (le_of_not_ge hu),min_eq_right (le_of_not_ge hv)]; nlinarith
    have hul : l≤u := le_max_left _ _
    have hvr : v≤r := min_le_left _ _
    have huv : u≤v := by linarith
    have hmass : prefixMass Ω u<prefixMass Ω v := by
      have hb := subband_lower (Ω := Ω) hul hvr
      unfold band at hb
      linarith
    obtain ⟨a,s,hs,hus,hsv⟩ := Erdos361.BearingGap.positive_slice_point hΩ
      (hl.trans hul) huv hmass
    have hrem : t-s∈Ω (g-a) := ih (g-a) (t-s) (by
      have := hsv.trans_le (min_le_right _ _); linarith)
      (by have := (le_max_right _ _).trans hus.le; linarith)
    have ha := hΩ.additive a (g-a) s (t-s) hs hrem
    simpa using ha

theorem filled_forbidden (hΩ : TargetAdmissible Ω nu) {l r t : ℝ}
    (hf : Filled Ω l r) (htL : 1-r≤t) (htR : t≤1-l) (g : Q) : t∉Ω g := by
  intro ht
  have hh := hf (nu-g) (1-t) (by linarith) (by linarith)
  have ha := hΩ.additive g (nu-g) t (1-t) ht hh
  exact hΩ.avoids (by simpa using ha)

/-- An actual dense first band excludes points even before the first forbidden strip. -/
theorem early_forbidden (hΩ : TargetAdmissible Ω nu) {l h : ℝ} {k : ℕ}
    (hh : 0≤h) (hk : 0<(k:ℝ)) (hsmall : 3*k*h≤l)
    (hgap : ∀ g t,k*h≤t → t≤l-k*h → t∉Ω g)
    {t : ℝ} (ht : 0<t) (htu : t≤l-k*h) (g : Q) : t∉Ω g := by
  by_cases htL : k*h≤t
  · exact hgap g t htL htu
  intro hm
  let n : ℕ := ⌈k*h/t⌉₊
  have hnL := Nat.le_ceil (k*h/t)
  have hnR := Nat.ceil_lt_add_one (div_nonneg (mul_nonneg hk.le hh) ht.le)
  change k*h/t≤(n:ℝ) at hnL
  change (n:ℝ)<k*h/t+1 at hnR
  have hntL : k*h≤n*t := (div_le_iff₀ ht).mp hnL
  have hntR : n*t<k*h+t := by
    have hp := (mul_lt_mul_iff_right₀ ht).mpr hnR
    field_simp at hp
    nlinarith
  have hnmem := Erdos361.BearingRootWindows.multiple_mem hΩ hm n
  exact hgap (n • g) (n*t) hntL (by linarith) hnmem

end Erdos361.LocalStability
