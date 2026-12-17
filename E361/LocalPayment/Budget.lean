module
public import LocalPayment.Dense

@[expose] public section


noncomputable section
open Set MeasureTheory
namespace Erdos361.LocalStability
open Erdos361.W0Contract Erdos361.W0Foundations Erdos361.ZeroFibre
open Erdos361.BearingCompletion
variable {Q : Type*} [Fintype Q] [AddCommGroup Q] {Ω : Q → Set ℝ} {nu : Q}

theorem hole_mono {l r u v : ℝ} (hlu : l≤u) (hvr : v≤r) :
    hole Ω u v≤hole Ω l r := by
  have h1 := prefixMass_lipschitz Ω hlu
  have h2 := prefixMass_lipschitz Ω hvr
  unfold hole band
  linarith

theorem holes_pair {l a b r : ℝ} (hab : a≤b) :
    hole Ω l a+hole Ω b r≤hole Ω l r := by
  have hh := hole_nonneg (Ω := Ω) hab
  unfold hole band at *
  linarith

theorem slice_zero (hΩ : TargetAdmissible Ω nu) {l r : ℝ}
    (hl : 0≤l) (hlr : l≤r) (he : ∀ g t,l<t → t<r → t∉Ω g) : band Ω l r=0 := by
  have hm := prefixMass_mono Ω hlr
  have hh : ¬prefixMass Ω l<prefixMass Ω r := by
    intro hp
    obtain ⟨g,t,ht,hlT,htR⟩ := Erdos361.BearingGap.positive_slice_point hΩ hl hlr hp
    exact he g t hlT htR ht
  unfold band
  linarith

theorem prefix_zero (hΩ : TargetAdmissible Ω nu) {r : ℝ} (hr : 0≤r)
    (he : ∀ g t,0<t → t≤r → t∉Ω g) : prefixMass Ω r=0 := by
  have hh := slice_zero hΩ (l := 0) le_rfl hr (fun g t ht htR => he g t ht htR.le)
  have h0 : prefixMass Ω 0=0 := by simp [prefixMass,intervalMass_nonpos]
  unfold band at hh
  linarith

theorem dense_gap (hΩ : TargetAdmissible Ω nu) {l r : ℝ}
    (hl : 0≤l) (hlr : l≤r) (hh : hole Ω l r<(r-l)/4) (q : ℕ) (hq : 2≤q)
    {t : ℝ} (htL : 1-q*(r-hole Ω l r)≤t) (htR : t≤1-q*(l+hole Ω l r))
    (g : Q) : t∉Ω g :=
  filled_forbidden hΩ (dense_fill hΩ hl hlr hh q hq) htL htR g

theorem dense_early (hΩ : TargetAdmissible Ω nu) {l r : ℝ}
    (hl : 0≤l) (hlr : l≤r) (hh : hole Ω l r<(r-l)/4) (k : ℕ) (hk : 2≤k)
    (hkr : (k:ℝ)*r=1) (hkl : (k:ℝ)*l=1-l)
    (hsmall : 3*k*hole Ω l r≤l) {t : ℝ} (ht : 0<t)
    (htu : t≤l-k*hole Ω l r) (g : Q) : t∉Ω g := by
  apply early_forbidden hΩ (hole_nonneg hlr) (by exact_mod_cast (by omega : 0<k)) hsmall
    (fun g t hL hR => dense_gap hΩ hl hlr hh k hk
      (by nlinarith) (by nlinarith) g) ht htu g

/-- A pure actual-source word forces an observed reflected hole. Empty sources
are handled by their zero mass, never by a nonempty sumset assumption. -/
theorem word_hole (hΩ : TargetAdmissible Ω nu)
    (hz : ∀ g : Q,(0:ℝ)∈Ω g → g=0) {x y u v : ℝ}
    (hx : 0≤x) (hxy : x≤y) (hy : y≤1/2) (n : ℕ)
    (hnx : 1/2≤n*x) (hny : n*y≤1)
    (hu : u≤1-n*y) (hv : 1-n*x≤v) : n*band Ω x y≤hole Ω u v := by
  have hn : (0:ℝ)≤n := Nat.cast_nonneg n
  have hnxy := mul_le_mul_of_nonneg_left hxy hn
  have huv : u≤v := by linarith
  by_cases hpos : 0<band Ω x y
  · obtain ⟨g,t,ht,hxt,hty⟩ := Erdos361.BearingGap.positive_slice_point hΩ hx hxy (sub_pos.mp hpos)
    have hs := Erdos361.BearingTimeDirection.slice_iterated hΩ hz
      (show ∃ g t,t∈completed Ω nu g ∧ x≤t ∧ t≤y from
        ⟨g,t,completed_contains hΩ g ht,hxt.le,hty.le⟩) n
    rw [completed_mass hΩ hy,completed_mass hΩ (hxy.trans hy)] at hs
    have hX := Erdos361.BearingReflectionMass.mass_reflection hΩ
      (show 0≤(n:ℝ)*x by linarith) (show (n:ℝ)*x≤1 by linarith)
    have hY := Erdos361.BearingReflectionMass.mass_reflection hΩ
      (show 0≤(n:ℝ)*y by linarith) hny
    rw [completed_mass hΩ (by linarith : 1-(n:ℝ)*x≤1/2)] at hX
    rw [completed_mass hΩ (by linarith : 1-(n:ℝ)*y≤1/2)] at hY
    have hp : n*band Ω x y≤hole Ω (1-n*y) (1-n*x) := by
      unfold hole band
      linarith
    exact hp.trans (hole_mono hu hv)
  · have hb : band Ω x y≤0 := le_of_not_gt hpos
    have hh := mul_nonpos_of_nonneg_of_nonpos hn hb
    exact hh.trans (hole_nonneg huv)

/-- A genuine mixed word pays into another observed hole; both source masses
are positive, providing actual membership witnesses. -/
theorem mixed_hole (hΩ : TargetAdmissible Ω nu)
    (hz : ∀ g : Q,(0:ℝ)∈Ω g → g=0) {x y a b u v : ℝ}
    (hx : 0≤x) (hxy : x≤y) (hy : y≤1/2)
    (ha : 0≤a) (hab : a≤b) (hb : b≤1/2)
    (hA : 0<band Ω x y) (hB : 0<band Ω a b)
    (hlo : 1/2≤x+a) (hhi : y+b≤1)
    (hu : u≤1-(y+b)) (hv : 1-(x+a)≤v) :
    band Ω x y+band Ω a b≤hole Ω u v := by
  obtain ⟨g,t,ht,hxt,hty⟩ := Erdos361.BearingGap.positive_slice_point hΩ hx hxy (sub_pos.mp hA)
  obtain ⟨q,s,hs,has,hsb⟩ := Erdos361.BearingGap.positive_slice_point hΩ ha hab (sub_pos.mp hB)
  have hh := Erdos361.BearingTimeDirection.slice_sum hΩ hz
    (show ∃ g t,t∈completed Ω nu g ∧ x≤t ∧ t≤y from
      ⟨g,t,completed_contains hΩ g ht,hxt.le,hty.le⟩)
    (show ∃ q s,s∈completed Ω nu q ∧ a≤s ∧ s≤b from
      ⟨q,s,completed_contains hΩ q hs,has.le,hsb.le⟩)
  rw [completed_mass hΩ hy,completed_mass hΩ (hxy.trans hy),
    completed_mass hΩ hb,completed_mass hΩ (hab.trans hb)] at hh
  have hX := Erdos361.BearingReflectionMass.mass_reflection hΩ
    (show 0≤x+a by linarith) (show x+a≤1 by linarith)
  have hY := Erdos361.BearingReflectionMass.mass_reflection hΩ
    (show 0≤y+b by linarith) hhi
  rw [completed_mass hΩ (by linarith : 1-(x+a)≤1/2)] at hX
  rw [completed_mass hΩ (by linarith : 1-(y+b)≤1/2)] at hY
  have hp : band Ω x y+band Ω a b≤hole Ω (1-(y+b)) (1-(x+a)) := by
    unfold hole band
    linarith
  exact hp.trans (hole_mono hu hv)

end Erdos361.LocalStability
