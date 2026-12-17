module
public import Shortcut.W8LOW.WL.RootTargetCarrier

@[expose] public section

@[expose] public section
noncomputable section
open Set MeasureTheory
open scoped Pointwise
namespace Shortcut.W8LOW.WL.CoreJiaAnchoredWindow
open Erdos361.Final Erdos361.W0Contract Erdos361.W0Foundations
open CoreJiaRootCarrier CoreJiaRootCompletion
open Erdos361.W0AnchorProjection Erdos361.W0CarrierAlgebra

theorem borel_missing_pair {Q : Type*} [Fintype Q] [AddCommGroup Q]
    {T : ℝ} [Fact (0<T)] (C D Y : Q → Set (AddCircle T))
    (hCm : ∀ q, MeasurableSet (C q)) (hDm : ∀ q, MeasurableSet (D q))
    {α β : Q} {c d ξ : AddCircle T} (hc : c∈C α) (hd : d∈D β)
    (hadd : ∀ g h z w,z∈C g → w∈D h → z+w∈Y (g+h))
    (hmiss : ξ∉Y (α+β)) :
    (∑ q : Q,(volume (C q)).toReal)+(∑ q : Q,(volume (D q)).toReal)
      ≤∑ q : Q,(volume (Y q)).toReal := by
  let C' : Q → Set (AddCircle T) := fun q => (fun z => z+c) ⁻¹' C (q+α)
  let D' : Q → Set (AddCircle T) := fun q => (fun z => z+d) ⁻¹' D (q+β)
  let Y' : Q → Set (AddCircle T) := fun q => (fun z => z+c+d) ⁻¹' Y (q+α+β)
  have hC' : (0:AddCircle T)∈C' 0 := by simpa [C'] using hc
  have hD' : (0:AddCircle T)∈D' 0 := by simpa [D'] using hd
  have hCm' (q : Q) : MeasurableSet (C' q) := (hCm _).preimage (measurable_id.add_const c)
  have hDm' (q : Q) : MeasurableSet (D' q) := (hDm _).preimage (measurable_id.add_const d)
  have ha : ∀ g h z w,z∈C' g → w∈D' h → z+w∈Y' (g+h) := by
    intro g h z w hz hw
    have he := hadd (g+α) (h+β) (z+c) (w+d) hz hw
    change (z+w)+c+d ∈ Y ((g+h)+α+β)
    convert he using 1 <;> abel_nf
  have hm : ξ-c-d ∉ Y' 0 := by
    change ξ-c-d+c+d ∉ Y (0+α+β)
    have he : ξ-c-d+c+d=ξ := by abel
    simpa only [he,zero_add] using hmiss
  have hh := Erdos361.W0PeriodKneser.borel_missing_axis C' D' Y' hCm' hDm' hC' hD' ha (ξ-c-d) hm
  have hmass (A : Q → Set (AddCircle T)) (v : Q) (u : AddCircle T) :
      (∑ q : Q,(volume ((fun z => z+u) ⁻¹' A (q+v))).toReal) =
        ∑ q : Q,(volume (A q)).toReal := by
    simp_rw [measure_preimage_add_right]
    exact Equiv.sum_comp (Equiv.addRight v) (fun q => (volume (A q)).toReal)
  have hY : (∑ q : Q,(volume (Y' q)).toReal) = ∑ q : Q,(volume (Y q)).toReal := by
    have he := hmass Y (α+β) (c+d)
    simpa [Y',add_assoc] using he
  change (∑ q : Q,(volume (C' q)).toReal)+(∑ q : Q,(volume (D' q)).toReal) ≤ _ at hh
  rw [show (∑ q : Q,(volume (C' q)).toReal)=∑ q : Q,(volume (C q)).toReal from hmass C α c,
      show (∑ q : Q,(volume (D' q)).toReal)=∑ q : Q,(volume (D q)).toReal from hmass D β d,hY] at hh
  exact hh


/-- Two actual source anchors and an optional actual supplement replace
single-root target qualification. The strict cutoff is preserved. -/
theorem anchored_window_sum {Q : Type*} [Fintype Q] [AddCommGroup Q]
    {Ω : Q → Set ℝ} {ν : Q} (hΩ : TargetAdmissible Ω ν)
    (hz : ∀ g : Q, (0:ℝ)∈Ω g → g=0) {a : ℝ} {σ : Q}
    (ha : 0<a) (hr : a∈Ω σ)
    {c d e x y : ℝ} {α β γ : Q}
    (hc : c∈Ω α) (hd : d∈Ω β) (he : e∈Ω γ)
    (hcx : c≤x) (hdy : d≤y) (k : ℤ) (hk : ν=α+β+γ+k • σ)
    (hxy : x+y+e<1+a) :
    (prefixMass (completed Ω ν) x-prefixMass (completed Ω ν) (x-a))+
      (prefixMass (completed Ω ν) y-prefixMass (completed Ω ν) (y-a)) ≤
      prefixMass (completed Ω ν) (x+y)-prefixMass (completed Ω ν) (x+y-a) := by
  let n := Fintype.card Q
  have hn : 0<n := Fintype.card_pos
  have hnr : (0:ℝ)<n := by exact_mod_cast hn
  have hnσ : n • σ=0 := card_nsmul_eq_zero
  let T : ℝ := n*a
  have hT : 0<T := mul_pos hnr ha
  let : Fact (0<T) := ⟨hT⟩
  let C := windowCarrier T Ω ν a σ n x
  let D := windowCarrier T Ω ν a σ n y
  let Y := windowCarrier T Ω ν a σ n (x+y)
  have hm (t : ℝ) (q : Q) : MeasurableSet (windowCarrier T Ω ν a σ n t q) :=
    windowCarrier_measurable hΩ ha σ n rfl t q
  have hsource := CoreJiaRootGeometry.completed_source hΩ hz
  have hroot := completed_contains hΩ σ hr
  have hanchor {u v : ℝ} {g : Q} (hu : u∈Ω g) (huv : u≤v) :
      (u:AddCircle T)∈windowCarrier T Ω ν a σ n v g := by
    rw [CoreJiaRootCarrier.carrier_iff σ hn rfl hnσ,carrierMap_coe,
      CoreJiaRootGeometry.window_eq_prefix hsource ha hroot]
    exact ⟨u,g,completed_contains hΩ g hu,huv,rfl⟩
  have hadd (g q : Q) (z w : AddCircle T) (hzc : z∈C g) (hwd : w∈D q) :
      z+w∈Y (g+q) := by
    change z+w∈windowCarrier T Ω ν a σ n (x+y) (g+q)
    rw [CoreJiaRootCarrier.carrier_iff σ hn rfl hnσ]
    change carrierMap σ n rfl hnσ ((z,g)+(w,q))∈_
    rw [map_add]
    exact CoreJiaRootGeometry.window_add hsource ha hroot x y
      (Set.add_mem_add ((CoreJiaRootCarrier.carrier_iff σ hn rfl hnσ Ω ν x z g).mp hzc)
        ((CoreJiaRootCarrier.carrier_iff σ hn rfl hnσ Ω ν y w q).mp hwd))
  have hmiss : ((↑(1-e-(k:ℝ)*a)):AddCircle T)∉Y (α+β) := by
    intro hmem
    change _∈windowCarrier T Ω ν a σ n (x+y) (α+β) at hmem
    rw [CoreJiaRootCarrier.carrier_iff σ hn rfl hnσ,carrierMap_coe,
      CoreJiaRootGeometry.window_eq_prefix hsource ha hroot] at hmem
    obtain ⟨u,g,hu,huxy,hup⟩ := hmem
    have hzroot : project a σ (k • (a,σ))=0 := by
      rw [map_zsmul,project_root,zsmul_zero]
    have htarget : project a σ (1,ν)=
        project a σ (1-e-(k:ℝ)*a,α+β)+project a σ (e,γ) := by
      have hi : (1,ν)=(1-e-(k:ℝ)*a,α+β)+(e,γ)+k • (a,σ) := by
        ext
        · simp only [Prod.fst_add,Prod.smul_fst,zsmul_eq_mul]; ring
        · simpa only [Prod.snd_add,Prod.smul_snd] using hk
      rw [hi,map_add,hzroot,add_zero,map_add]
    apply CoreJiaRootGeometry.target_missing_extended hsource ha hroot hxy
    refine ⟨u+e,g+γ,hsource.additive _ _ _ _ hu (completed_contains hΩ γ he),by linarith,?_⟩
    change project a σ ((u,g)+(e,γ))=project a σ (1,ν)
    rw [map_add,hup,← htarget]
  have hh := borel_missing_pair C D Y (hm x) (hm y)
    (hanchor hc hcx) (hanchor hd hdy) hadd hmiss
  dsimp only [C,D,Y] at hh
  rw [windowCarrier_mass hΩ ha σ n rfl x,
    windowCarrier_mass hΩ ha σ n rfl y,
    windowCarrier_mass hΩ ha σ n rfl (x+y),← mul_add] at hh
  exact (mul_le_mul_iff_right₀ (mul_pos hnr (card_pos' (Q := Q)))).mp hh




def ExtendedLaw {Q : Type*} [Fintype Q] [AddCommGroup Q]
    (Ω : Q → Set ℝ) (ν : Q) (a : ℝ) : Prop :=
  ∀ {x y : ℝ}, 0≤x → 0≤y → x+y<1+a →
    (prefixMass (completed Ω ν) x-prefixMass (completed Ω ν) (x-a))+
      (prefixMass (completed Ω ν) y-prefixMass (completed Ω ν) (y-a)) ≤
      prefixMass (completed Ω ν) (x+y)-prefixMass (completed Ω ν) (x+y-a)

theorem multiple_window_sum_of_law {Q : Type*} [Fintype Q] [AddCommGroup Q]
    {Ω : Q → Set ℝ} {ν : Q} (hΩ : TargetAdmissible Ω ν)
    (hz : ∀ g : Q, (0:ℝ)∈Ω g → g=0) {a : ℝ} {σ : Q}
    (ha : 0<a) (hr : a∈Ω σ) (hW : ExtendedLaw Ω ν a) (n : ℕ)
    {x y : ℝ} (hx : 0≤x) (hy : 0≤y) (hxy : x+y≤1) :
    (prefixMass (completed Ω ν) x-prefixMass (completed Ω ν) (x-n*a))+
      (prefixMass (completed Ω ν) y-prefixMass (completed Ω ν) (y-n*a)) ≤
      prefixMass (completed Ω ν) (x+y)-prefixMass (completed Ω ν) (x+y-n*a) := by
  let F := prefixMass (completed Ω ν)
  let H := fun t => F t-F (t-a)
  have hm : Monotone H := fun _ _ h => CoreJiaRootWindows.window_monotone hΩ hz hr h
  have hnn : ∀ t, 0≤H t := fun t => sub_nonneg.mpr (prefixMass_mono _ (by linarith))
  have hzH : ∀ t, t≤0 → H t=0 := by
    intro t ht
    dsimp [H,F]
    rw [CoreJiaRootWindows.mass_nonpos ht,CoreJiaRootWindows.mass_nonpos (by linarith),sub_self]
  have hsuper : ∀ u v, 0≤u → 0≤v → u+v≤1 → H u+H v≤H (u+v) := by
    intro u v hu hv huv
    exact hW hu hv (by linarith)
  have h := CoreJiaRootAudit.all_multiple_windows H 1 a x y n hnn hm hzH hsuper ha.le hx hy hxy
  dsimp only [H] at h
  simp_rw [CoreJiaRootAudit.telescope_window] at h
  exact h

end Shortcut.W8LOW.WL.CoreJiaAnchoredWindow
