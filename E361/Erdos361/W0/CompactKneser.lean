module
public import Erdos361.W0.CircleGrid
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Metric

@[expose] public section


/-! Compact circle-by-finite-label Kneser bridge, via exact finite cell covers. -/
noncomputable section
open MeasureTheory Metric Set Filter
open scoped Pointwise Topology
namespace Erdos361.W0CompactKneser
open Erdos361.W0CircleGrid Erdos361.W0FiniteKneser
variable {Q : Type*} [Fintype Q] [AddCommGroup Q] [DecidableEq Q]

/-- Unnormalised Haar mass in the finite-label representation. -/
def mass (C : Q → Set UnitAddCircle) : ℝ := ∑ q : Q, (volume (C q)).toReal

def sumset (C D : Q → Set UnitAddCircle) (q : Q) : Set UnitAddCircle :=
  ⋃ g : Q, C g + D (q-g)

def grid (p : ℕ) [NeZero p] (C : Q → Set UnitAddCircle) : Finset (ZMod p × Q) := by
  classical
  exact Finset.univ.filter (fun i => (cell i.1 ∩ C i.2).Nonempty)

def enlarged {p : ℕ} [NeZero p] (S : Finset (ZMod p × Q)) (q : Q) : Set UnitAddCircle :=
  ⋃ i : ZMod p, ⋃ (_ : (i,q)∈S), cell i

theorem mass_mono {C D : Q → Set UnitAddCircle} (h : ∀ q,C q⊆D q) : mass C≤mass D :=
  Finset.sum_le_sum (fun q _ => ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono (h q)))

private theorem bucket_card {p : ℕ} [NeZero p] (S : Finset (ZMod p × Q)) :
    ∑ q : Q, (Finset.univ.filter (fun i : ZMod p => (i,q)∈S)).card = S.card := by
  classical
  simp only [Finset.card_eq_sum_ones,Finset.sum_filter]
  rw [Finset.sum_comm,← Fintype.sum_prod_type (fun z : ZMod p × Q => if z∈S then (1:ℕ) else 0)]
  simp

theorem enlarged_mass {p : ℕ} [NeZero p] (S : Finset (ZMod p × Q)) :
    mass (enlarged S) = (S.card:ℝ)/(p:ℝ) := by
  classical
  have hp : (0:ℝ)<p := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne p)
  have hq (q : Q) : (volume (enlarged S q)).toReal =
      ((Finset.univ.filter (fun i : ZMod p => (i,q)∈S)).card:ℝ)/(p:ℝ) := by
    have hh := cells_volume (Finset.univ.filter (fun i : ZMod p => (i,q)∈S))
    have he : enlarged S q = ⋃ i∈Finset.univ.filter (fun i : ZMod p => (i,q)∈S),cell i := by
      ext x
      simp [enlarged]
    rw [he,hh,ENNReal.toReal_ofReal (div_nonneg (Nat.cast_nonneg _) hp.le)]
  unfold mass
  simp_rw [hq]
  rw [← Finset.sum_div,← Nat.cast_sum,bucket_card]

theorem subset_enlarged_grid {p : ℕ} [NeZero p] (C : Q → Set UnitAddCircle) (q : Q) :
    C q⊆enlarged (grid p C) q := by
  classical
  intro x hx
  obtain ⟨i,hi⟩ := exists_cell (p := p) x
  have hm : (i,q)∈grid p C := by simp [grid]; exact ⟨x,hi,hx⟩
  exact Set.mem_iUnion.mpr ⟨i,Set.mem_iUnion.mpr ⟨hm,hi⟩⟩

theorem mass_le_grid {p : ℕ} [NeZero p] (C : Q → Set UnitAddCircle) :
    mass C≤((grid p C).card:ℝ)/(p:ℝ) :=
  (mass_mono (subset_enlarged_grid C)).trans_eq (enlarged_mass _)

theorem grid_zero {p : ℕ} [NeZero p] {C : Q → Set UnitAddCircle} (hC : 0∈C 0) :
    (0:ZMod p × Q)∈grid p C := by
  classical
  simp only [grid,Finset.mem_filter,Finset.mem_univ,true_and]
  exact ⟨0,zero_mem_cell,hC⟩

theorem enlarged_sum_nearby {p : ℕ} [NeZero p] (C D : Q → Set UnitAddCircle)
    {q : Q} {z : UnitAddCircle} (hz : z∈enlarged (grid p C+grid p D) q) :
    ∃ w∈sumset C D q, dist z w≤3*radius p := by
  classical
  obtain ⟨i,hz⟩ := Set.mem_iUnion.mp hz
  obtain ⟨hi,hz⟩ := Set.mem_iUnion.mp hz
  obtain ⟨u,hu,v,hv,huv⟩ := Finset.mem_add.mp hi
  obtain ⟨x,hxi,hxC⟩ := (Finset.mem_filter.mp hu).2
  obtain ⟨y,hyj,hyD⟩ := (Finset.mem_filter.mp hv).2
  have hidx : u.1+v.1=i := congrArg Prod.fst huv
  have hlabel : u.2+v.2=q := congrArg Prod.snd huv
  have hzcell : z∈cell (u.1+v.1) := by rwa [hidx]
  have hd := sum_close hxi hyj hzcell
  have hq : q-u.2=v.2 := by rw [← hlabel]; abel
  have hsum : x+y∈sumset C D q := by
    apply Set.mem_iUnion.mpr
    refine ⟨u.2,?_⟩
    rw [hq]
    exact Set.add_mem_add hxC hyD
  exact ⟨x+y,hsum,hd⟩

theorem enlarged_sum_subset {p : ℕ} [NeZero p] (C D : Q → Set UnitAddCircle) (q : Q) :
    enlarged (grid p C+grid p D) q ⊆ cthickening (3*radius p) (sumset C D q) := by
  intro z hz
  obtain ⟨w,hw,hd⟩ := enlarged_sum_nearby C D hz
  exact mem_cthickening_of_dist_le z w _ _ hw hd

theorem grid_missing {p : ℕ} [NeZero p] (C D : Q → Set UnitAddCircle)
    (ξ : UnitAddCircle) {δ : ℝ} (hgap : ∀ w∈sumset C D 0,δ≤dist ξ w)
    (hp : 3*radius p<δ) : ∃ i : ZMod p,(i,(0:Q))∉grid p C+grid p D := by
  obtain ⟨i,hi⟩ := exists_cell (p := p) ξ
  refine ⟨i,?_⟩
  intro hm
  have hh : ξ∈enlarged (grid p C+grid p D) 0 :=
    Set.mem_iUnion.mpr ⟨i,Set.mem_iUnion.mpr ⟨hm,hi⟩⟩
  obtain ⟨w,hw,hd⟩ := enlarged_sum_nearby C D hh
  have h := hgap w hw
  linarith

theorem finite_grid_bound {p : ℕ} [Fact p.Prime]
    (C D : Q → Set UnitAddCircle) (hC : 0∈C 0) (hD : 0∈D 0)
    (ξ : UnitAddCircle) {δ : ℝ} (hgap : ∀ w∈sumset C D 0,δ≤dist ξ w)
    (hp : 3*radius p<δ) :
    mass C+mass D ≤ mass (fun q => cthickening (3*radius p) (sumset C D q)) +
      (Fintype.card Q:ℝ)/(p:ℝ) := by
  have hp0 : (0:ℝ)<p := by exact_mod_cast (Fact.out : p.Prime).pos
  obtain ⟨i,hi⟩ := grid_missing C D ξ hgap hp
  have hk := missing_axis_bound (grid p C) (grid p D) (grid_zero hC) (grid_zero hD) i hi
  have hkr : ((grid p C).card:ℝ)+(grid p D).card ≤
      (grid p C+grid p D).card+Fintype.card Q := by exact_mod_cast hk
  have hm := mass_mono (enlarged_sum_subset (p := p) C D)
  rw [enlarged_mass] at hm
  calc mass C+mass D ≤ ((grid p C).card:ℝ)/p+((grid p D).card:ℝ)/p :=
      add_le_add (mass_le_grid C) (mass_le_grid D)
    _ ≤ ((grid p C+grid p D).card:ℝ)/p+(Fintype.card Q:ℝ)/p := by
      rw [← add_div,← add_div]
      exact div_le_div_of_nonneg_right hkr hp0.le
    _ ≤ _ := by linarith

/-- The finite error can be made arbitrarily small inside any prescribed
neighbourhood. No assertion about solver accuracy or floating-point limits is used. -/
theorem neighborhood_bound (C D : Q → Set UnitAddCircle) (hC : 0∈C 0) (hD : 0∈D 0)
    (ξ : UnitAddCircle) {δ r : ℝ} (hgap : ∀ w∈sumset C D 0,δ≤dist ξ w)
    (hr : 0<r) (hrδ : r<δ) :
    mass C+mass D ≤ mass (fun q => cthickening r (sumset C D q)) := by
  apply le_of_forall_pos_le_add
  intro ε hε
  let M : ℝ := 3/(2*r)+(Fintype.card Q:ℝ)/ε
  obtain ⟨p,hple,hprime⟩ := Nat.exists_infinite_primes (⌈M⌉₊+1)
  letI : Fact p.Prime := ⟨hprime⟩
  have hp0 : (0:ℝ)<p := by exact_mod_cast hprime.pos
  have hple' : (⌈M⌉₊:ℝ)+1≤p := by exact_mod_cast hple
  have hMp : M<(p:ℝ) := by have hh := Nat.le_ceil M; linarith
  have hc0 : (0:ℝ)≤Fintype.card Q := Nat.cast_nonneg _
  have hm0 : 0<3/(2*r) := by positivity
  have hm1 : 0≤(Fintype.card Q:ℝ)/ε := div_nonneg hc0 hε.le
  have hmesh0 : 3/(2*r)<(p:ℝ) := by dsimp [M] at hMp; linarith
  have herr0 : (Fintype.card Q:ℝ)/ε<(p:ℝ) := by dsimp [M] at hMp; linarith
  have hmesh1 : 3<(p:ℝ)*(2*r) := (div_lt_iff₀ (by positivity)).mp hmesh0
  have hmesh : 3*radius p<r := by
    have he : 3*radius p=3/(2*(p:ℝ)) := by unfold radius; ring
    rw [he]
    apply (div_lt_iff₀ (by positivity)).mpr
    nlinarith
  have herr1 : (Fintype.card Q:ℝ)<(p:ℝ)*ε := (div_lt_iff₀ hε).mp herr0
  have herr : (Fintype.card Q:ℝ)/(p:ℝ)<ε := (div_lt_iff₀ hp0).mpr (by nlinarith)
  have hb := finite_grid_bound (p := p) C D hC hD ξ hgap (hmesh.trans hrδ)
  have hm := mass_mono (fun q => cthickening_mono hmesh.le (sumset C D q))
  linarith

/-- Rooted Kneser on the unit circle times any finite abelian label group.
Both compact families contain the group identity, and their sum omits a point
on the identity circle. The conclusion has no cardinality error. -/
theorem compact_missing_axis (C D : Q → Set UnitAddCircle)
    (hCc : ∀ q,IsCompact (C q)) (hDc : ∀ q,IsCompact (D q))
    (hC : 0∈C 0) (hD : 0∈D 0) (ξ : UnitAddCircle) (hmiss : ξ∉sumset C D 0) :
    mass C+mass D≤mass (sumset C D) := by
  have hSc : ∀ q,IsCompact (sumset C D q) := fun q =>
    isCompact_iUnion (fun g => (hCc g).add (hDc (q-g)))
  obtain ⟨δ,hδ,hball⟩ := Metric.mem_nhds_iff.mp
    ((hSc 0).isClosed.isOpen_compl.mem_nhds hmiss)
  have hgap : ∀ w∈sumset C D 0,δ≤dist ξ w := by
    intro w hw
    apply le_of_not_gt
    intro hd
    have hm : w∈ball ξ δ := by simpa [Metric.mem_ball,dist_comm] using hd
    exact (hball hm) hw
  have hl : Tendsto (fun r : ℝ => mass (fun q => cthickening r (sumset C D q)))
      (𝓝 0) (𝓝 (mass (sumset C D))) := by
    unfold mass
    apply tendsto_finsetSum
    intro q _
    exact (ENNReal.tendsto_toReal (measure_ne_top _ _)).comp
      (tendsto_measure_cthickening_of_isCompact (hSc q))
  apply ge_of_tendsto (hl.mono_left (nhdsWithin_le_nhds (s := Ioi (0:ℝ))))
  filter_upwards [Ioo_mem_nhdsGT hδ] with r hr
  exact neighborhood_bound C D hC hD ξ hgap hr.1 hr.2

theorem sumset_mono {C D A B : Q → Set UnitAddCircle}
    (hC : ∀ q,C q⊆A q) (hD : ∀ q,D q⊆B q) (q : Q) :
    sumset C D q⊆sumset A B q := by
  apply Set.iUnion_mono
  intro g
  exact Set.add_subset_add (hC g) (hD (q-g))

/-- Simultaneous compact approximation in every finite label fiber. -/
theorem compact_approximation (C : Q → Set UnitAddCircle) (hC : ∀ q,MeasurableSet (C q))
    {ε : ℝ} (hε : 0<ε) :
    ∃ K : Q → Set UnitAddCircle, (∀ q,K q⊆C q) ∧ (∀ q,IsCompact (K q)) ∧
      mass C≤mass K+ε := by
  have hn : (0:ℝ)<Fintype.card Q := by exact_mod_cast Fintype.card_pos
  let δ : ℝ := ε/(Fintype.card Q:ℝ)
  have hδ : 0<δ := div_pos hε hn
  have he (q : Q) := (hC q).exists_isCompact_lt_add (measure_ne_top volume (C q))
    (ne_of_gt (ENNReal.ofReal_pos.mpr hδ))
  choose K hKC hKc hKm using he
  refine ⟨K,hKC,hKc,?_⟩
  have hq (q : Q) : (volume (C q)).toReal≤(volume (K q)).toReal+δ := by
    have h := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr
      ⟨measure_ne_top _ _,ENNReal.ofReal_ne_top⟩) (hKm q).le
    simpa [ENNReal.toReal_add,ENNReal.toReal_ofReal hδ.le] using h
  have hh := Finset.sum_le_sum (fun q (_ : q∈(Finset.univ : Finset Q)) => hq q)
  simp only [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at hh
  have heq : (Fintype.card Q:ℝ)*δ=ε := by dsimp [δ]; field_simp
  simpa only [heq,mass] using hh

/-- Measurable input families and any containing output family. This is the
inner-regular extension needed for Borel windows; no measurability of their
Minkowski sum is silently assumed. -/
theorem borel_missing_axis (C D Y : Q → Set UnitAddCircle)
    (hCm : ∀ q,MeasurableSet (C q)) (hDm : ∀ q,MeasurableSet (D q))
    (hC : 0∈C 0) (hD : 0∈D 0)
    (hadd : ∀ q,sumset C D q⊆Y q) (ξ : UnitAddCircle) (hmiss : ξ∉Y 0) :
    mass C+mass D≤mass Y := by
  apply le_of_forall_pos_le_add
  intro ε hε
  obtain ⟨K,hKC,hKc,hKm⟩ := compact_approximation C hCm (half_pos hε)
  obtain ⟨L,hLD,hLc,hLm⟩ := compact_approximation D hDm (half_pos hε)
  let K' : Q → Set UnitAddCircle := fun q => if q=0 then insert 0 (K q) else K q
  let L' : Q → Set UnitAddCircle := fun q => if q=0 then insert 0 (L q) else L q
  have hKK (q : Q) : K q⊆K' q := by dsimp [K']; split_ifs <;> simp
  have hLL (q : Q) : L q⊆L' q := by dsimp [L']; split_ifs <;> simp
  have hK'C (q : Q) : K' q⊆C q := by
    dsimp [K']; split_ifs with hq
    · subst q; exact Set.insert_subset hC (hKC 0)
    · exact hKC q
  have hL'D (q : Q) : L' q⊆D q := by
    dsimp [L']; split_ifs with hq
    · subst q; exact Set.insert_subset hD (hLD 0)
    · exact hLD q
  have hK'c (q : Q) : IsCompact (K' q) := by
    dsimp [K']; split_ifs
    · exact (hKc q).insert 0
    · exact hKc q
  have hL'c (q : Q) : IsCompact (L' q) := by
    dsimp [L']; split_ifs
    · exact (hLc q).insert 0
    · exact hLc q
  have hK'0 : 0∈K' 0 := by simp [K']
  have hL'0 : 0∈L' 0 := by simp [L']
  have hsub (q : Q) : sumset K' L' q⊆Y q := (sumset_mono hK'C hL'D q).trans (hadd q)
  have hk := compact_missing_axis K' L' hK'c hL'c hK'0 hL'0 ξ
    (fun hm => hmiss (hsub 0 hm))
  have hmK := mass_mono hKK
  have hmL := mass_mono hLL
  have hmY := mass_mono hsub
  linarith

end Erdos361.W0CompactKneser
