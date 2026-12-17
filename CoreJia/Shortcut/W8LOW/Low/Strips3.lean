module
public import Shortcut.W8LOW.Low.Class
public import Shortcut.G33G36.Window.Kneser
public import W0Lean.Vendor.Kneser

@[expose] public section


/-! # W8LOW: lem:cj-d23-classstrips (iii) — part 1: compact clock orbits and three-fold avoidance

`corb t g = {x + ja mod T : j < n, x ∈ Ω_{g-jσ} ∩ [0,t]}` is the fibre `X_t(g)` of lem:cj-winquot (b) in its
compact form; it equals the window orbit `orb t g` (`corb_eq`), so its length is given by `orb_volume`. -/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

open MeasureTheory Set
open scoped Pointwise

namespace Shortcut.W8LOW.Low

open Erdos361.Final Erdos361.W0RootOrbit Erdos361.W0CircleProjection

variable {Q : Type*} [Fintype Q] [AddCommGroup Q]

section Corb

variable (Ω : Q → Set ℝ) (a T : ℝ) (σ : Q)

/-- compact clock orbit `X_t(g)` -/
def corb (t : ℝ) (g : Q) : Set (AddCircle T) :=
  ⋃ j ∈ Finset.range (Fintype.card Q),
    (fun x : ℝ => (((x + j * a : ℝ)) : AddCircle T)) '' (Ω (g - j • σ) ∩ Icc 0 t)

variable {Ω a T σ}

theorem corb_compact {ν : Q} (hΩ : TargetAdmissible Ω ν) (t : ℝ) (g : Q) : IsCompact (corb Ω a T σ t g) := by
  apply (Finset.range _).isCompact_biUnion
  intro j _
  exact (isCompact_Icc.inter_left (hΩ.closed _)).image
    ((AddCircle.continuous_mk' T).comp (continuous_id.add continuous_const))

theorem mem_corb {t : ℝ} {g : Q} {z : AddCircle T} (hz : z ∈ corb Ω a T σ t g) :
    ∃ j : ℕ, ∃ x ∈ Ω (g - j • σ), 0 ≤ x ∧ x ≤ t ∧ (((x + j * a : ℝ)) : AddCircle T) = z := by
  obtain ⟨j, hz⟩ := mem_iUnion.1 hz
  obtain ⟨_, x, ⟨hx, h0, ht⟩, rfl⟩ := mem_iUnion.1 hz
  exact ⟨j, x, hx, h0, ht, rfl⟩

theorem self_mem_corb {t : ℝ} {g : Q} {x : ℝ} (hx : x ∈ Ω g) (h0 : 0 ≤ x) (ht : x ≤ t) :
    ((x : ℝ) : AddCircle T) ∈ corb Ω a T σ t g := by
  refine mem_iUnion.2 ⟨0, mem_iUnion.2 ⟨Finset.mem_range.2 Fintype.card_pos, x, ⟨by simpa using hx, h0, ht⟩, ?_⟩⟩
  simp

/-- `X_t(g)` is the window orbit -/
theorem corb_eq [Fact (0 < T)] {ν : Q} (hΩ : TargetAdmissible Ω ν) (ha : 0 < a) (hσ : a ∈ Ω σ)
    (hT : (Fintype.card Q : ℝ) * a = T) (t : ℝ) (g : Q) : corb Ω a T σ t g = orb Ω a T σ t g := by
  set n := Fintype.card Q
  have hn : 0 < n := Fintype.card_pos
  ext z
  constructor
  · intro hz
    obtain ⟨j, x, hx, h0, ht, rfl⟩ := mem_corb hz
    -- shift `x` by `m` clocks into the window
    set c := (t - x) / a
    have hc0 : 0 ≤ c := div_nonneg (by linarith) ha.le
    set m := ⌊c⌋₊
    have hm1 : (m : ℝ) ≤ c := Nat.floor_le hc0
    have hm2 : c < m + 1 := Nat.lt_floor_add_one c
    have hxm : x + m * a ≤ t := by
      have := mul_le_mul_of_nonneg_right hm1 ha.le
      rw [div_mul_cancel₀ _ ha.ne'] at this; linarith
    have hxm' : t - a < x + m * a := by
      have := mul_lt_mul_of_pos_right hm2 ha
      rw [div_mul_cancel₀ _ ha.ne'] at this; linarith
    have hΩ' := clock_shift hΩ hσ hx m
    -- new index `j' = (j - m) mod n`
    set j' : ℕ := ((j : ℤ) - m).toNat % n with hj'
    set r : ℤ := ((j : ℤ) - m) % n
    have hr0 : 0 ≤ r := Int.emod_nonneg _ (by exact_mod_cast hn.ne')
    have hrn : r < n := Int.emod_lt_of_pos _ (by exact_mod_cast hn)
    obtain ⟨q, hq⟩ : ∃ q : ℤ, (j : ℤ) - m = q * n + r := ⟨((j : ℤ) - m) / n, by
      simp only [r]; rw [mul_comm]; exact (Int.mul_ediv_add_emod _ _).symm⟩
    obtain ⟨j'', hj''⟩ := Int.eq_ofNat_of_zero_le hr0
    have hj''n : j'' < n := by omega
    refine ⟨((x + m * a) + j'' * a : ℝ), mem_iUnion.2 ⟨j'', mem_iUnion.2 ⟨Finset.mem_range.2 hj''n,
      x + m * a, ⟨?_, hxm', hxm⟩, rfl⟩⟩, ?_⟩
    · convert hΩ' using 2
      -- `g - j''σ = g - jσ + mσ`
      have hnσ : n • σ = 0 := card_nsmul_eq_zero
      have h1 : ((j'' : ℤ) - j + m) • σ = 0 := by
        rw [show (j'' : ℤ) - j + m = -q * n by rw [← hj'']; linarith, mul_zsmul, natCast_zsmul, hnσ,
          zsmul_zero]
      rw [add_zsmul, sub_zsmul] at h1
      simp only [natCast_zsmul] at h1
      calc g - j'' • σ = g - j • σ + m • σ - (j'' • σ - j • σ + m • σ) := by abel
        _ = g - j • σ + m • σ := by rw [show j'' • σ - j • σ + m • σ = j'' • σ + -(j • σ) + m • σ by abel,
              h1, sub_zero]
    · -- same point of the circle
      show (((x + m * a + j'' * a : ℝ)) : AddCircle T) = (((x + j * a : ℝ)) : AddCircle T)
      rw [QuotientAddGroup.eq_iff_sub_mem, AddSubgroup.mem_zmultiples_iff]
      refine ⟨-q, ?_⟩
      rw [zsmul_eq_mul, ← hT]
      have : ((j'' : ℤ) : ℝ) = (j : ℝ) - m - q * n := by
        rw [← hj'']; push_cast [show r = (j : ℤ) - m - q * n by linarith]; ring
      push_cast at this
      push_cast
      rw [this]; ring
  · intro hz
    obtain ⟨r, hr, rfl⟩ := hz
    obtain ⟨j0, hr⟩ := mem_iUnion.1 hr
    obtain ⟨hj0, y, ⟨hy, hy1, hy2⟩, rfl⟩ := mem_iUnion.1 hr
    exact mem_iUnion.2 ⟨j0, mem_iUnion.2 ⟨hj0, y, ⟨hy, hΩ.nonnegative _ _ hy, hy2⟩, rfl⟩⟩

/-- the single avoidance step: no point of `Ω_{ν - jσ}` below `1 + a` sits over `1` on the circle -/
theorem circ_avoid {ν : Q} (hΩ : TargetAdmissible Ω ν) (ha : 0 < a) (hσ : a ∈ Ω σ)
    (hT : (Fintype.card Q : ℝ) * a = T) {j : ℕ} {x : ℝ} (hx : x ∈ Ω (ν - j • σ)) (hx1 : x < 1 + a)
    (hc : (((x + j * a : ℝ)) : AddCircle T) = ((1 : ℝ) : AddCircle T)) : False := by
  obtain ⟨k, hk⟩ := AddSubgroup.mem_zmultiples_iff.1 (QuotientAddGroup.eq_iff_sub_mem.1 hc)
  rw [zsmul_eq_mul, ← hT] at hk
  set n := Fintype.card Q
  have hJ0 : 0 ≤ (j : ℤ) - k * n := by
    by_contra hneg
    have : (((j : ℤ) - k * n : ℤ) : ℝ) ≤ -1 := by exact_mod_cast (show (j : ℤ) - k * n ≤ -1 by omega)
    push_cast at this
    have hx0 := hΩ.nonnegative _ _ hx
    nlinarith
  obtain ⟨N, hN⟩ := Int.eq_ofNat_of_zero_le hJ0
  have h1 := clock_shift hΩ hσ hx N
  have htime : x + N * a = 1 := by
    have : ((N : ℤ) : ℝ) = j - k * n := by rw [← hN]; push_cast; ring
    push_cast at this; rw [this]; linarith
  have hlabel : ν - j • σ + N • σ = ν := by
    have hnσ : n • σ = 0 := card_nsmul_eq_zero
    have h0 : ((N : ℤ) - j) • σ = 0 := by
      rw [show (N : ℤ) - j = -k * n by rw [← hN]; ring, mul_zsmul, natCast_zsmul, hnσ, zsmul_zero]
    rw [sub_zsmul] at h0
    simp only [natCast_zsmul] at h0
    calc ν - j • σ + N • σ = ν + (N • σ + -(j • σ)) := by abel
      _ = ν := by rw [h0, add_zero]
  rw [htime, hlabel] at h1
  exact hΩ.avoids h1


/-- **three-fold shift avoidance with a shift point** (lem:cj-winquot (c), `(x,g) = (e,γ)`) -/
theorem corb_avoid3g {ν : Q} (hΩ : TargetAdmissible Ω ν) (ha : 0 < a) (hσ : a ∈ Ω σ)
    (hT : (Fintype.card Q : ℝ) * a = T) {t1 t2 t3 e : ℝ} {γ : Q} (he : e ∈ Ω γ)
    (h3t : t1 + t2 + t3 + e < 1 + a) {g1 g2 g3 : Q} (hg : g1 + g2 + g3 + γ = ν)
    {z1 z2 z3 : AddCircle T} (h1 : z1 ∈ corb Ω a T σ t1 g1) (h2 : z2 ∈ corb Ω a T σ t2 g2)
    (h3 : z3 ∈ corb Ω a T σ t3 g3) (hz : z1 + z2 + z3 + ((e : ℝ) : AddCircle T) = ((1 : ℝ) : AddCircle T)) :
    False := by
  obtain ⟨j1, x1, hx1, _, hx1t, rfl⟩ := mem_corb h1
  obtain ⟨j2, x2, hx2, _, hx2t, rfl⟩ := mem_corb h2
  obtain ⟨j3, x3, hx3, _, hx3t, rfl⟩ := mem_corb h3
  have hx := hΩ.additive _ _ _ _ (hΩ.additive _ _ _ _ (hΩ.additive _ _ _ _ hx1 hx2) hx3) he
  have hl : g1 - j1 • σ + (g2 - j2 • σ) + (g3 - j3 • σ) + γ = ν - (j1 + j2 + j3) • σ := by
    rw [← hg, add_nsmul, add_nsmul]; abel
  rw [hl] at hx
  refine circ_avoid hΩ ha hσ hT hx (by linarith) ?_
  rw [← hz]
  simp only [← AddCircle.coe_add]
  congr 1; push_cast; ring

end Corb

/-- **lem:cj-winquot (a)** for three summands (iterated Kneser):
`Σ |S_i + K| ≤ |S| + 2|K|`, `S = S_1 + S_2 + S_3`, `K = Stab(S)`. -/
theorem kneser3 {G : Type*} [AddCommGroup G] [DecidableEq G] {S1 S2 S3 : Finset G} (h1 : S1.Nonempty)
    (h2 : S2.Nonempty) (h3 : S3.Nonempty) :
    (S1 + (S1 + S2 + S3).addStab).card + (S2 + (S1 + S2 + S3).addStab).card +
      (S3 + (S1 + S2 + S3).addStab).card ≤ (S1 + S2 + S3).card + 2 * (S1 + S2 + S3).addStab.card := by
  set S := S1 + S2 + S3
  set K := S.addStab with hK
  set P := S1 + S2 + K
  have hKK : K + K = K := Finset.addStab_add_addStab _
  have hPS : P + S3 = S := by
    simp only [P]
    rw [add_right_comm, Finset.add_addStab]
  have h12 : (S1 + S2).Nonempty := h1.add h2
  have hstabP : P.addStab = K := by
    apply le_antisymm
    · have := Finset.subset_addStab_add_left (s := P) h3
      rwa [hPS] at this
    · have := Finset.subset_addStab_add_right (t := K) h12
      rwa [Finset.addStab_idem] at this
  have hPK : P + K = P := by simp only [P]; rw [add_assoc, hKK]
  have k1 := Finset.add_kneser P S3
  rw [hPS] at k1
  have hP12 : (S1 + K) + (S2 + K) = P := by
    simp only [P]
    rw [add_add_add_comm, hKK]
  have k2 := Finset.add_kneser (S1 + K) (S2 + K)
  rw [hP12, hstabP, add_assoc, hKK, add_assoc, hKK] at k2
  rw [← hK, hPK] at k1
  omega

/-- a sum over the subgroup `H` of a label translate is a class sum -/
theorem sum_subgroup_lab {H : AddSubgroup Q} [Fintype H] (g : Q) (f : Q → ℝ) :
    ∑ h : H, f (g + h) = ∑ g' ∈ lab H (g : Q ⧸ H), f g' := by
  classical
  apply Finset.sum_nbij' (fun h : H => g + (h : Q)) (fun g' => if hg : -g + g' ∈ H then ⟨-g + g', hg⟩ else 0)
  · intro h _
    rw [mem_lab]
    exact (QuotientAddGroup.eq.2 (by rw [show -g + (g + (h : Q)) = h by abel]; exact h.2)).symm
  · intro g' _; exact Finset.mem_univ _
  · intro h _
    have : -g + (g + (h : Q)) ∈ H := by rw [show -g + (g + (h : Q)) = h by abel]; exact h.2
    simp only [dif_pos this]
    ext; simp
  · intro g' hg'
    rw [mem_lab] at hg'
    have : -g + g' ∈ H := QuotientAddGroup.eq.1 hg'.symm
    simp only [dif_pos this]
    abel
  · intro h _; rfl

/-- class sum of compact orbits: `Σ_{h ∈ H} |X_t(g + h)| = n · Σ_{g' ∈ ḡ} |Ω_{g'} ∩ (t-a,t]|` -/
theorem sum_corb {T : ℝ} [Fact (0 < T)] {Ω : Q → Set ℝ} {a : ℝ} {σ ν : Q} (hΩ : TargetAdmissible Ω ν) (ha : 0 < a)
    (hσ : a ∈ Ω σ) (hT : (Fintype.card Q : ℝ) * a = T) {H : AddSubgroup Q} [Fintype H] (hσH : σ ∈ H)
    (t : ℝ) (g : Q) :
    ∑ h : H, (volume (corb Ω a T σ t (g + h))).toReal =
      Fintype.card Q * ∑ g' ∈ lab H (g : Q ⧸ H), (volume (win Ω a t g')).toReal := by
  rw [sum_subgroup_lab g (fun g' => (volume (corb Ω a T σ t g')).toReal)]
  simp_rw [corb_eq hΩ ha hσ hT]
  exact sum_orb_volume hΩ ha hT hσH _ t

theorem vol_le_T {T : ℝ} [hT : Fact (0 < T)] (A : Set (AddCircle T)) : (volume A).toReal ≤ T := by
  have h := measure_mono (μ := volume) (subset_univ A)
  rw [AddCircle.measure_univ] at h
  exact ENNReal.toReal_le_of_le_ofReal hT.out.le h

/-- **lem:cj-d23-classstrips (iii)**. `t ≥ 0`, `3t < 1 + a`, classes `c₁ + c₂ + c₃ = ν̄` each with a label
carrying a point of `[0,t]`; with `o_k = I·str(k;t)/a`, if `o_{c₁} > 1/2` then
`2o_{c₂} + o_{c₃} ≤ 1` and `o_{c₂} + 2o_{c₃} ≤ 1`. -/
theorem classstrips_iii_gen {Ω : Q → Set ℝ} {a : ℝ} {σ ν : Q} (hΩ : TargetAdmissible Ω ν) (ha : 0 < a)
    (hσ : a ∈ Ω σ) {H : AddSubgroup Q} (hσH : σ ∈ H) {t1 t2 t3 e : ℝ} {γ : Q} (he : e ∈ Ω γ)
    (h3t : t1 + t2 + t3 + e < 1 + a)
    (c1 c2 c3 : Q ⧸ H) (hc : c1 + c2 + c3 + (γ : Q ⧸ H) = (ν : Q ⧸ H))
    (hn1 : ∃ g ∈ lab H c1, (Ω g ∩ Icc 0 t1).Nonempty) (hn2 : ∃ g ∈ lab H c2, (Ω g ∩ Icc 0 t2).Nonempty)
    (hn3 : ∃ g ∈ lab H c3, (Ω g ∩ Icc 0 t3).Nonempty)
    (ho : 1 / 2 < H.index * str Ω a H c1 t1 / a) :
    2 * (H.index * str Ω a H c2 t2 / a) + H.index * str Ω a H c3 t3 / a ≤ 1 ∧
      H.index * str Ω a H c2 t2 / a + 2 * (H.index * str Ω a H c3 t3 / a) ≤ 1 := by
  classical
  set I : ℝ := (H.index : ℝ)
  have hI : 0 < I := index_pos H
  set o1 := I * str Ω a H c1 t1 / a
  set o2 := I * str Ω a H c2 t2 / a
  set o3 := I * str Ω a H c3 t3 / a
  have ho2 : 0 ≤ o2 := div_nonneg (mul_nonneg hI.le (str_nonneg H c2 t2)) ha.le
  have ho3 : 0 ≤ o3 := div_nonneg (mul_nonneg hI.le (str_nonneg H c3 t3)) ha.le
  by_cases hle : o1 + o2 + o3 ≤ 1
  · constructor <;> linarith
  push Not at hle
  set n := Fintype.card Q
  have hnpos : (0 : ℝ) < n := card_pos'
  set T : ℝ := n * a
  have hTpos : 0 < T := mul_pos hnpos ha
  have : Fact (0 < T) := ⟨hTpos⟩
  have hT : (n : ℝ) * a = T := rfl
  -- `|H| · I = n`
  have hHI : (Fintype.card H : ℝ) * I = n := by
    have := card_lab_mul_index H c1
    rw [card_lab, Nat.card_eq_fintype_card] at this
    exact this
  -- representatives
  obtain ⟨g1, rfl⟩ := QuotientAddGroup.mk_surjective c1
  obtain ⟨g2, rfl⟩ := QuotientAddGroup.mk_surjective c2
  set g3 := ν - γ - g1 - g2 with hg3
  have hc3 : (g3 : Q ⧸ H) = c3 := by
    simp only [g3]
    rw [QuotientAddGroup.mk_sub, QuotientAddGroup.mk_sub, QuotientAddGroup.mk_sub, ← hc]; abel
  subst hc3
  have hg : g1 + g2 + g3 + γ = ν := by simp only [g3]; abel
  -- the families on `𝕋 × H`
  let Z : ℝ → Q → H → Set (AddCircle T) := fun s g h => corb Ω a T σ s (g + h)
  have hZc : ∀ s g h, IsCompact (Z s g h) := fun s g h => corb_compact hΩ s _
  let Y1 : H → Set (AddCircle T) := fun h =>
    ⋃ p ∈ (Finset.univ.filter fun p : H × H => p.1 + p.2 = h), Z t1 g1 p.1 + Z t2 g2 p.2
  have hY1c : ∀ h, IsCompact (Y1 h) := fun h =>
    Finset.isCompact_biUnion _ fun p _ => (hZc _ _ _).add (hZc _ _ _)
  have hadd1 : ∀ h1 h2 z w, z ∈ Z t1 g1 h1 → w ∈ Z t2 g2 h2 → z + w ∈ Y1 (h1 + h2) := fun h1 h2 z w hz hw =>
    mem_iUnion₂.2 ⟨(h1, h2), by simp, Set.add_mem_add hz hw⟩
  let Y : H → Set (AddCircle T) := fun h =>
    ⋃ p ∈ (Finset.univ.filter fun p : H × H => p.1 + p.2 = h), Y1 p.1 + Z t3 g3 p.2
  have hadd2 : ∀ h1 h2 z w, z ∈ Y1 h1 → w ∈ Z t3 g3 h2 → z + w ∈ Y (h1 + h2) := fun h1 h2 z w hz hw =>
    mem_iUnion₂.2 ⟨(h1, h2), by simp, Set.add_mem_add hz hw⟩
  -- the fibre over `0` misses `1 - e`
  have hmiss : ((1 - e : ℝ) : AddCircle T) ∉ Y 0 := by
    intro h1
    obtain ⟨p, hp, hz⟩ := mem_iUnion₂.1 h1
    obtain ⟨y, hy, z3, hz3, hyz⟩ := hz
    obtain ⟨q, hq, hy'⟩ := mem_iUnion₂.1 hy
    obtain ⟨z1, hz1, z2, hz2, rfl⟩ := hy'
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp hq
    have hlab : (g1 + (q.1 : Q)) + (g2 + (q.2 : Q)) + (g3 + (p.2 : Q)) + γ = ν := by
      have e1 : ((q.1 : Q) + q.2 + p.2) = 0 := by
        have := congrArg (fun x : H => (x : Q)) (show q.1 + q.2 + p.2 = 0 by rw [hq, hp])
        simpa using this
      rw [← hg]
      calc (g1 + (q.1 : Q)) + (g2 + (q.2 : Q)) + (g3 + (p.2 : Q)) + γ
          = g1 + g2 + g3 + γ + ((q.1 : Q) + q.2 + p.2) := by abel
        _ = g1 + g2 + g3 + γ := by rw [e1, add_zero]
    refine corb_avoid3g hΩ ha hσ hT he h3t hlab hz1 hz2 hz3 ?_
    have hyz' : z1 + z2 + z3 = ((1 - e : ℝ) : AddCircle T) := hyz
    rw [hyz', ← AddCircle.coe_add]; congr 1; ring
  -- masses
  have hmass : ∀ (s : ℝ) (g : Q), ∑ h : H, (volume (Z s g h)).toReal =
      T * Fintype.card H * (I * str Ω a H (g : Q ⧸ H) s / a) := by
    intro s g
    rw [sum_corb hΩ ha hσ hT hσH s g]
    unfold str
    field_simp
    rw [← hT, ← hHI]; ring
  have hfib : ∀ h, (volume (Y h)).toReal ≤ T := fun h => vol_le_T _
  -- either the masses are superadditive twice (impossible) or the occupied fibres of `Y` are full
  have hfull : ∀ h1 h2 h3 : H, (Z t1 g1 h1).Nonempty → (Z t2 g2 h2).Nonempty → (Z t3 g3 h3).Nonempty →
      Y (h1 + h2 + h3) = univ := by
    intro h1 h2 h3 ⟨z1, hz1⟩ ⟨z2, hz2⟩ ⟨z3, hz3⟩
    rcases Shortcut.G33G36.Win.kneser_alt Y1 (Z t3 g3) Y hY1c (hZc t3 g3) hadd2 with A2 | B2
    · rcases Shortcut.G33G36.Win.kneser_alt (Z t1 g1) (Z t2 g2) Y1 (hZc t1 g1) (hZc t2 g2) hadd1 with A1 | B1
      · exfalso
        have hsumY : ∑ h : H, (volume (Y h)).toReal ≤ Fintype.card H * T := by
          have := Finset.sum_le_sum (fun h (_ : h ∈ Finset.univ) => hfib h)
          simpa using this
        rw [hmass t1 g1, hmass t2 g2] at A1
        rw [hmass t3 g3] at A2
        have hH : (0 : ℝ) < Fintype.card H := by exact_mod_cast Fintype.card_pos
        have : T * Fintype.card H * 1 < T * Fintype.card H * (o1 + o2 + o3) :=
          mul_lt_mul_of_pos_left hle (mul_pos hTpos hH)
        nlinarith
      · apply eq_univ_of_forall
        intro z
        have hfull1 := B1 h1 h2 ⟨z1, hz1⟩ ⟨z2, hz2⟩
        have hzz : z - z3 ∈ Y1 (h1 + h2) := by rw [hfull1]; trivial
        have := hadd2 _ _ _ _ hzz hz3
        simpa using this
    · exact B2 (h1 + h2) h3 ⟨z1 + z2, hadd1 _ _ _ _ hz1 hz2⟩ ⟨z3, hz3⟩
  -- supports
  let Sup : ℝ → Q → Finset H := fun s g => Finset.univ.filter fun h => (Z s g h).Nonempty
  have hSup_ne : ∀ (s : ℝ) (g : Q), (∃ g' ∈ lab H (g : Q ⧸ H), (Ω g' ∩ Icc 0 s).Nonempty) →
      (Sup s g).Nonempty := by
    rintro s g ⟨g', hg', x, hx, hx0, hxt⟩
    rw [mem_lab] at hg'
    have hm : -g + g' ∈ H := QuotientAddGroup.eq.1 hg'.symm
    refine ⟨⟨-g + g', hm⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, ⟨(x : AddCircle T), ?_⟩⟩⟩
    show _ ∈ corb Ω a T σ s (g + (-g + g'))
    rw [show g + (-g + g') = g' by abel]
    exact self_mem_corb hx hx0 hxt
  have hS1 := hSup_ne t1 g1 hn1
  have hS2 := hSup_ne t2 g2 hn2
  have hS3 := hSup_ne t3 g3 hn3
  set S := Sup t1 g1 + Sup t2 g2 + Sup t3 g3
  have hSne : S.Nonempty := (hS1.add hS2).add hS3
  have h0S : (0 : H) ∉ S := by
    intro h0
    obtain ⟨x, hx, h3, hh3, hx3⟩ := Finset.mem_add.1 h0
    obtain ⟨h1, hh1, h2, hh2, rfl⟩ := Finset.mem_add.1 hx
    simp only [Sup, Finset.mem_filter, Finset.mem_univ, true_and] at hh1 hh2 hh3
    have := hfull h1 h2 h3 hh1 hh2 hh3
    rw [hx3] at this
    exact hmiss (this ▸ trivial)
  set K := S.addStab with hK
  have hKne : K.Nonempty := hSne.addStab
  have h0K : (0 : H) ∈ K := hSne.zero_mem_addStab
  have hSK : S + K = S := Finset.add_addStab S
  have hdisj : Disjoint S K := by
    rw [Finset.disjoint_left]
    intro k hkS hkK
    have hneg : -k ∈ K := by
      have hc := Finset.coe_addStab hSne
      have : k ∈ (K : Set H) := hkK
      rw [hc] at this
      have h2 := (AddAction.stabilizer H (S : Set H)).neg_mem this
      have h3 : (-k) ∈ (S.addStab : Set H) := by rw [hc]; exact h2
      exact h3
    apply h0S
    rw [← hSK]
    exact Finset.mem_add.2 ⟨k, hkS, -k, hneg, by simp⟩
  have hcardSK : S.card + K.card ≤ Fintype.card H := by
    rw [← Finset.card_union_of_disjoint hdisj]; exact Finset.card_le_univ _
  have hkn := kneser3 hS1 hS2 hS3
  rw [← hK] at hkn
  -- `|H| o_i ≤ |S_i + K|`
  have hbound : ∀ (s : ℝ) (g : Q),
      (Fintype.card H : ℝ) * (I * str Ω a H (g : Q ⧸ H) s / a) ≤ (Sup s g + K).card := by
    intro s g
    have h1 : ∑ h : H, (volume (Z s g h)).toReal ≤ (Sup s g).card * T := by
      calc ∑ h : H, (volume (Z s g h)).toReal ≤ ∑ h : H, (if h ∈ Sup s g then T else 0) := by
            apply Finset.sum_le_sum; intro h _
            split_ifs with hh
            · exact vol_le_T _
            · simp only [Sup, Finset.mem_filter, Finset.mem_univ, true_and, not_nonempty_iff_eq_empty] at hh
              simp [hh]
        _ = (Sup s g).card * T := by
            rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]
    have h2 : (Sup s g).card ≤ (Sup s g + K).card :=
      Finset.card_le_card (fun x hx => Finset.mem_add.2 ⟨x, hx, 0, h0K, add_zero x⟩)
    rw [hmass s g] at h1
    have h2' : ((Sup s g).card : ℝ) ≤ (Sup s g + K).card := by exact_mod_cast h2
    have : T * (Fintype.card H * (I * str Ω a H (g : Q ⧸ H) s / a)) ≤ T * (Sup s g + K).card := by
      nlinarith
    exact le_of_mul_le_mul_left this hTpos
  -- divisibility by `|K|`
  have hdK : ∀ (s : ℝ) (g : Q), K.card ∣ (Sup s g + K).card := fun s g =>
    Finset.card_addStab_dvd_card_add_addStab _ _
  have hdH : K.card ∣ Fintype.card H := by
    have := Finset.card_addStab_dvd_card_add_addStab (Finset.univ : Finset H) S
    rwa [← hK, show (Finset.univ : Finset H) + K = Finset.univ from
      Finset.eq_univ_of_forall fun x => Finset.mem_add.2 ⟨x, Finset.mem_univ _, 0, h0K, add_zero x⟩,
      Finset.card_univ] at this
  obtain ⟨R1, hR1⟩ := hdK t1 g1
  obtain ⟨R2, hR2⟩ := hdK t2 g2
  obtain ⟨R3, hR3⟩ := hdK t3 g3
  obtain ⟨J, hJ⟩ := hdH
  have hKpos : 0 < K.card := hKne.card_pos
  have hKr : (0 : ℝ) < K.card := by exact_mod_cast hKpos
  -- integer inequalities
  have hsumR : R1 + R2 + R3 ≤ J + 1 := by
    have : K.card * (R1 + R2 + R3) ≤ K.card * (J + 1) := by
      rw [hR1, hR2, hR3] at hkn; rw [hJ] at hcardSK; nlinarith
    exact Nat.le_of_mul_le_mul_left this hKpos
  have hRpos : ∀ (s : ℝ) (g : Q), (Sup s g).Nonempty → ∀ R, (Sup s g + K).card = K.card * R → 1 ≤ R := by
    intro s g hne R hR
    have : K.card ≤ (Sup s g + K).card := by
      obtain ⟨x, hx⟩ := hne
      calc K.card = ({x} + K).card := by rw [Finset.singleton_add, Finset.card_vadd_finset]
        _ ≤ (Sup s g + K).card := Finset.card_le_card (Finset.add_subset_add_right (by simpa using hx))
    rw [hR] at this
    by_contra h; push Not at h
    interval_cases R; omega
  have hR2' := hRpos t2 g2 hS2 R2 hR2
  have hR3' := hRpos t3 g3 hS3 R3 hR3
  -- real inequalities `J o_i ≤ R_i`
  have hJo : ∀ (s : ℝ) (g : Q), ∀ R : ℕ, (Sup s g + K).card = K.card * R →
      (J : ℝ) * (I * str Ω a H (g : Q ⧸ H) s / a) ≤ R := by
    intro s g R hR
    have := hbound s g
    rw [hR, hJ] at this
    push_cast at this
    have : (K.card : ℝ) * (J * (I * str Ω a H (g : Q ⧸ H) s / a)) ≤ K.card * R := by nlinarith
    exact le_of_mul_le_mul_left this hKr
  have j1 := hJo t1 g1 R1 hR1
  have j2 := hJo t2 g2 R2 hR2
  have j3 := hJo t3 g3 R3 hR3
  have hJpos : (0 : ℝ) < J := by
    have : 0 < J := by
      rcases Nat.eq_zero_or_pos J with h | h
      · rw [h, mul_zero] at hJ; exact absurd hJ (Fintype.card_pos.ne')
      · exact h
    exact_mod_cast this
  -- `o₁ > 1/2` ⇒ `2R₁ ≥ J + 1`
  have h2R1 : J + 1 ≤ 2 * R1 := by
    have : (J : ℝ) < 2 * R1 := by nlinarith
    have : J < 2 * R1 := by exact_mod_cast this
    omega
  have hA : 2 * R2 + R3 ≤ J := by omega
  have hB : R2 + 2 * R3 ≤ J := by omega
  have hA' : ((2 * R2 + R3 : ℕ) : ℝ) ≤ J := by exact_mod_cast hA
  have hB' : ((R2 + 2 * R3 : ℕ) : ℝ) ≤ J := by exact_mod_cast hB
  push_cast at hA' hB'
  constructor
  · have : (J : ℝ) * (2 * o2 + o3) ≤ J * 1 := by nlinarith
    exact le_of_mul_le_mul_left this hJpos
  · have : (J : ℝ) * (o2 + 2 * o3) ≤ J * 1 := by nlinarith
    exact le_of_mul_le_mul_left this hJpos


end Shortcut.W8LOW.Low

#print axioms Shortcut.W8LOW.Low.classstrips_iii_gen
