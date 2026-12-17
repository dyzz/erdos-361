module
public import Shortcut.W8LOW.Low.Strips3

@[expose] public section


/-! # W8LOW: lem:cj-winquot (a) for `k` summands and (d) (window Kneser, quotient cardinality bound)

`Q` finite Abelian, `Ω` target-admissible with target `ν`, clock `0 < a ∈ Ω_σ`. For a list of times `t_1,…,t_k ≥ 0`
with `Σ t_i ≤ 1 + a` and `Σ w(t_i) > 1` (`w(t) = Σ_g |Ω_g ∩ (t-a,t]| / (|Q| a)`):
* `winquot_d_avoid`: `ν ∉ S := Σ_i A(t_i) + ⟨σ⟩` (as `Σ_i A(t_i) + {jσ : j < |Q|}`);
* `winquot_d`: with `J = Stab(S)`: `σ ∈ J`, `ν ∉ J`, and `Σ_i |A(t_i)+J| + 2|J| ≤ |Q| + k|J|`
  (the paper's `Σ_i (|A(t_i)+J|/|J| - 1) ≤ [Q:J] - 2`).
The proof iterates G33G36's compact Kneser alternative (`kneser_alt`) along the list of fibrewise sumsets on
`ℝ/(|Q|a)ℤ × Q` (`lsum_alt`), and uses `kneserL` (= (a) for `k` summands). -/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

open MeasureTheory Set
open scoped Pointwise

namespace Shortcut.W8LOW.Low

open Erdos361.Final Erdos361.W0RootOrbit Erdos361.W0CircleProjection

/-! ### (a) for `k` summands -/

/-- **lem:cj-winquot (a)**: for nonempty `S_1,…,S_k` and `K = Stab(ΣS_i)`, `Σ|S_i+K| ≤ |ΣS_i| + (k-1)|K|`
(stated as `Σ|S_i+K| + |K| ≤ |ΣS_i| + k|K|`). -/
theorem kneserL {G : Type*} [AddCommGroup G] [DecidableEq G] :
    ∀ (L : List (Finset G)), L ≠ [] → (∀ S ∈ L, S.Nonempty) →
      (L.map fun S => (S + L.sum.addStab).card).sum + L.sum.addStab.card ≤ L.sum.card + L.length * L.sum.addStab.card
  | [], h, _ => absurd rfl h
  | [S], _, _ => by
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, List.length_singleton, one_mul]
    rw [Finset.add_addStab]
  | S :: S' :: L, _, hne => by
    set L' := S' :: L with hL'
    have hS : S.Nonempty := hne S (by simp)
    have hL'ne : ∀ X ∈ L', X.Nonempty := fun X hX => hne X (List.mem_cons_of_mem _ hX)
    have hsumne : ∀ M : List (Finset G), (∀ X ∈ M, X.Nonempty) → M.sum.Nonempty := by
      intro M hM
      induction M with
      | nil => simp
      | cons X M ih =>
        rw [List.sum_cons]
        exact (hM X (by simp)).add (ih fun Y hY => hM Y (List.mem_cons_of_mem _ hY))
    have hL'sne := hsumne L' hL'ne
    set Stot := S + L'.sum with hStot
    have htot : (S :: L').sum = Stot := List.sum_cons
    rw [htot]
    set K := Stot.addStab with hK
    have hKK : K + K = K := Finset.addStab_add_addStab _
    set P := L'.sum + K with hP
    have hPS : S + P = Stot := by rw [hP, ← add_assoc, Finset.add_addStab]
    have hstabP : P.addStab = K := by
      apply le_antisymm
      · have := Finset.subset_addStab_add_left (s := P) hS
        rwa [add_comm, hPS] at this
      · have := Finset.subset_addStab_add_right (t := K) hL'sne
        rwa [Finset.addStab_idem] at this
    -- the shifted tail
    set M := L'.map (· + K) with hM
    have hMsum : ∀ N : List (Finset G), N ≠ [] → (N.map (· + K)).sum = N.sum + K := by
      intro N hN
      induction N with
      | nil => exact absurd rfl hN
      | cons X N ih =>
        by_cases hN' : N = []
        · subst hN'; simp
        · rw [List.map_cons, List.sum_cons, ih hN', List.sum_cons]
          rw [add_add_add_comm, hKK]
    have hMP : M.sum = P := hMsum L' (by simp [hL'])
    have hMne : ∀ X ∈ M, X.Nonempty := by
      intro X hX
      obtain ⟨Y, hY, rfl⟩ := List.mem_map.1 hX
      exact (hL'ne Y hY).add (hS.add hL'sne).addStab
    have ih := kneserL M (by simp [hM, hL']) hMne
    rw [hMP, hstabP] at ih
    have hmapM : (M.map fun X => (X + K).card) = L'.map fun X => (X + K).card := by
      rw [hM, List.map_map]
      congr 1
      funext X
      simp [add_assoc, hKK]
    rw [hmapM] at ih
    have hlen : M.length = L'.length := by simp [hM]
    rw [hlen] at ih
    -- Kneser for `S + P`
    have k1 := Finset.add_kneser S P
    rw [hPS, ← hK] at k1
    have hPK : P + K = P := by rw [hP, add_assoc, hKK]
    rw [hPK] at k1
    simp only [List.map_cons, List.sum_cons, List.length_cons] at ih ⊢
    have : (L'.length + 1) * K.card = L'.length * K.card + K.card := by ring
    rw [this]
    omega
termination_by L => L.length
decreasing_by all_goals simp_wf

variable {Q : Type*} [Fintype Q] [AddCommGroup Q]

/-! ### The circle families -/

section Circle

variable (Ω : Q → Set ℝ) (a T : ℝ) (σ : Q)

open scoped Classical in
/-- fibrewise sumset of the compact orbits along a list of times (`[]` ↦ the point `(0,0)`) -/
def lsum : List ℝ → Q → Set (AddCircle T)
  | [], g => if g = 0 then {0} else ∅
  | t :: ts, g => ⋃ h : Q, corb Ω a T σ t h + lsum ts (g - h)

/-- `λ` of a family -/
def mass [Fact (0 < T)] (C : Q → Set (AddCircle T)) : ℝ := ∑ g, (volume (C g)).toReal

variable {Ω a T σ}

theorem lsum_compact {ν : Q} (hΩ : TargetAdmissible Ω ν) : ∀ (ts : List ℝ) (g : Q), IsCompact (lsum Ω a T σ ts g)
  | [], g => by
    simp only [lsum]; split_ifs
    · exact isCompact_singleton
    · exact isCompact_empty
  | t :: ts, g => isCompact_iUnion fun h => (corb_compact hΩ t h).add (lsum_compact hΩ ts _)

theorem mem_lsum_cons {t : ℝ} {ts : List ℝ} {g h : Q} {z w : AddCircle T} (hz : z ∈ corb Ω a T σ t g)
    (hw : w ∈ lsum Ω a T σ ts h) : z + w ∈ lsum Ω a T σ (t :: ts) (g + h) :=
  mem_iUnion.2 ⟨g, by rw [add_sub_cancel_left]; exact Set.add_mem_add hz hw⟩

/-- the iterated Kneser alternative: superadditive masses, or every occupied fibre is full -/
theorem lsum_alt [Fact (0 < T)] {ν : Q} (hΩ : TargetAdmissible Ω ν) :
    ∀ ts : List ℝ, (ts.map fun t => mass T (corb Ω a T σ t)).sum ≤ mass T (lsum Ω a T σ ts) ∨
      ∀ g, (lsum Ω a T σ ts g).Nonempty → lsum Ω a T σ ts g = univ
  | [] => by
    left
    simp only [List.map_nil, List.sum_nil, mass]
    exact Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg
  | t :: ts => by
    have hfull_of : ∀ g', (lsum Ω a T σ (t :: ts) g').Nonempty →
        ∃ h, (corb Ω a T σ t h).Nonempty ∧ (lsum Ω a T σ ts (g' - h)).Nonempty := by
      rintro g' ⟨y, hy⟩
      obtain ⟨h, hy⟩ := mem_iUnion.1 hy
      obtain ⟨z, hz, w, hw, rfl⟩ := hy
      exact ⟨h, ⟨z, hz⟩, ⟨w, hw⟩⟩
    classical
    rcases lsum_alt hΩ ts with ih | ih
    · rcases Shortcut.G33G36.Win.kneser_alt (corb Ω a T σ t) (lsum Ω a T σ ts) (lsum Ω a T σ (t :: ts))
        (corb_compact hΩ t) (lsum_compact hΩ ts) (fun g h z w hz hw => mem_lsum_cons hz hw) with A | B
      · left
        simp only [List.map_cons, List.sum_cons]
        unfold mass at *
        linarith
      · right
        intro g' hg'
        obtain ⟨h, h1, h2⟩ := hfull_of g' hg'
        have := B h (g' - h) h1 h2
        rwa [add_sub_cancel] at this
    · right
      intro g' hg'
      obtain ⟨h, ⟨z, hz⟩, h2⟩ := hfull_of g' hg'
      have hu := ih _ h2
      apply eq_univ_of_forall
      intro y
      have : y - z ∈ lsum Ω a T σ ts (g' - h) := by rw [hu]; trivial
      have := mem_lsum_cons hz this
      rwa [add_sub_cancel, add_sub_cancel] at this

/-- points of `lsum`: an actual point of `Ω_{g - jσ}` of time `≤ Σ t_i`, shifted by `j` clocks -/
theorem lsum_point {ν : Q} (hΩ : TargetAdmissible Ω ν) :
    ∀ (ts : List ℝ) (g : Q) (z : AddCircle T), z ∈ lsum Ω a T σ ts g →
      ∃ j : ℕ, ∃ x ∈ Ω (g - j • σ), 0 ≤ x ∧ x ≤ ts.sum ∧ (((x + j * a : ℝ)) : AddCircle T) = z
  | [], g, z, hz => by
    simp only [lsum] at hz
    split_ifs at hz with hg
    · rw [mem_singleton_iff] at hz
      subst hz hg
      exact ⟨0, 0, by simpa using hΩ.origin, le_rfl, by simp, by simp⟩
    · exact absurd hz (by simp)
  | t :: ts, g, z, hz => by
    obtain ⟨h, hz⟩ := mem_iUnion.1 hz
    obtain ⟨z1, hz1, z2, hz2, rfl⟩ := hz
    obtain ⟨j1, x1, hx1, h10, h1t, rfl⟩ := mem_corb hz1
    obtain ⟨j2, x2, hx2, h20, h2t, rfl⟩ := lsum_point hΩ ts _ _ hz2
    refine ⟨j1 + j2, x1 + x2, ?_, by linarith, by simp only [List.sum_cons]; linarith, ?_⟩
    · have := hΩ.additive _ _ _ _ hx1 hx2
      convert this using 2
      rw [add_nsmul]; abel
    · simp only [← AddCircle.coe_add]; congr 1; push_cast; ring

/-- avoidance at a general time `τ ∉ Ω_ν` -/
theorem circ_avoid' {ν : Q} (hΩ : TargetAdmissible Ω ν) (ha : 0 < a) (hσ : a ∈ Ω σ)
    (hT : (Fintype.card Q : ℝ) * a = T) {τ : ℝ} (hτ : τ ∉ Ω ν) {j : ℕ} {x : ℝ} (hx : x ∈ Ω (ν - j • σ))
    (hx1 : x < τ + a) (hc : (((x + j * a : ℝ)) : AddCircle T) = ((τ : ℝ) : AddCircle T)) : False := by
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
  have htime : x + N * a = τ := by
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
  exact hτ h1

/-- total mass of a compact orbit family: `λ(X_t) = |Q| Σ_g |Ω_g ∩ (t-a,t]|` -/
theorem mass_corb [Fact (0 < T)] {ν : Q} (hΩ : TargetAdmissible Ω ν) (ha : 0 < a) (hσ : a ∈ Ω σ)
    (hT : (Fintype.card Q : ℝ) * a = T) (t : ℝ) :
    mass T (corb Ω a T σ t) = Fintype.card Q * ∑ g, (volume (win Ω a t g)).toReal := by
  unfold mass
  simp_rw [corb_eq hΩ ha hσ hT, orb_volume hΩ ha hT]
  rw [Finset.sum_comm]
  have : ∀ j : ℕ, ∑ g : Q, (volume (win Ω a t (g - j • σ))).toReal = ∑ g : Q, (volume (win Ω a t g)).toReal :=
    fun j => Fintype.sum_equiv (Equiv.subRight (j • σ)) _ _ (fun _ => rfl)
  simp_rw [this]
  simp

end Circle

/-! ### (d) -/

section D
open scoped Classical

open scoped Classical in
/-- `A(t)`: labels occurring by time `t` -/
def At (Ω : Q → Set ℝ) (t : ℝ) : Finset Q := Finset.univ.filter fun g => (Ω g ∩ Icc 0 t).Nonempty

/-- `w(t) = (F(t) - F(t-a))/a` -/
def wq (Ω : Q → Set ℝ) (a t : ℝ) : ℝ := (∑ g, (volume (win Ω a t g)).toReal) / (Fintype.card Q * a)

open scoped Classical in
/-- `⟨σ⟩` as a finset -/
def cyc (σ : Q) : Finset Q := (Finset.range (Fintype.card Q)).image fun j => j • σ

theorem lsum_nonempty {Ω : Q → Set ℝ} {a T : ℝ} {σ ν : Q} (hΩ : TargetAdmissible Ω ν) :
    ∀ (ts : List ℝ) (g : Q), g ∈ (ts.map (At Ω)).sum → (lsum Ω a T σ ts g).Nonempty
  | [], g, hg => by
    simp only [List.map_nil, List.sum_nil, Finset.mem_zero] at hg
    subst hg; simp [lsum]
  | t :: ts, g, hg => by
    rw [List.map_cons, List.sum_cons] at hg
    obtain ⟨g1, hg1, g2, hg2, rfl⟩ := Finset.mem_add.1 hg
    obtain ⟨x, hx, hx0, hxt⟩ := (Finset.mem_filter.1 hg1).2
    obtain ⟨w, hw⟩ := lsum_nonempty hΩ ts g2 hg2
    exact ⟨_, mem_lsum_cons (self_mem_corb hx hx0 hxt) hw⟩

theorem mem_cyc (σ : Q) (g : Q) : g ∈ cyc σ ↔ g ∈ AddSubgroup.zmultiples σ := by
  classical
  unfold cyc
  rw [Finset.mem_image]
  constructor
  · rintro ⟨j, _, rfl⟩; exact AddSubgroup.nsmul_mem_zmultiples σ j
  · rintro ⟨k, rfl⟩
    set n := Fintype.card Q
    have hn : 0 < n := Fintype.card_pos
    refine ⟨(k % (n : ℤ)).toNat, Finset.mem_range.2 ?_, ?_⟩
    · have h1 := Int.emod_lt_of_pos k (by exact_mod_cast hn : (0 : ℤ) < n)
      have h2 := Int.emod_nonneg k (by exact_mod_cast hn.ne' : (n : ℤ) ≠ 0)
      omega
    · have h2 := Int.emod_nonneg k (by exact_mod_cast hn.ne' : (n : ℤ) ≠ 0)
      show ((k % (n : ℤ)).toNat) • σ = k • σ
      rw [← natCast_zsmul, Int.toNat_of_nonneg h2]
      have hnσ : (n : ℤ) • σ = 0 := by rw [natCast_zsmul]; exact card_nsmul_eq_zero
      have hz : ((n : ℤ) * (k / n)) • σ = 0 := by rw [mul_comm, ← smul_smul, hnσ, smul_zero]
      conv_rhs => rw [← Int.emod_add_mul_ediv k n, add_zsmul, hz, add_zero]

/-- **lem:cj-winquot (d)**, avoidance: `ν ∉ Σ_i A(t_i) + ⟨σ⟩` -/
theorem winquot_d_avoid {Ω : Q → Set ℝ} {a : ℝ} {σ ν : Q} (hΩ : TargetAdmissible Ω ν) (ha : 0 < a)
    (hσ : a ∈ Ω σ) (ts : List ℝ) (hsum : ts.sum ≤ 1 + a) (hw : 1 < (ts.map (wq Ω a)).sum) :
    ν ∉ (ts.map (At Ω)).sum + cyc σ := by
  classical
  set n := Fintype.card Q
  have hnpos : (0 : ℝ) < n := card_pos'
  set T : ℝ := n * a
  have hTpos : 0 < T := mul_pos hnpos ha
  have : Fact (0 < T) := ⟨hTpos⟩
  have hT : (n : ℝ) * a = T := rfl
  -- a time `τ > 1` outside `Ω_ν`
  obtain ⟨τ, hτ1, hτ⟩ : ∃ τ : ℝ, 1 < τ ∧ τ ∉ Ω ν := by
    have hop : IsOpen (Ω ν)ᶜ := (hΩ.closed ν).isOpen_compl
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hop 1 hΩ.avoids
    refine ⟨1 + ε / 2, by linarith, hball ?_⟩
    rw [Metric.mem_ball, Real.dist_eq]
    rw [abs_of_pos (by linarith)]; linarith
  -- masses exceed the total
  have hmass : (ts.map fun t => mass T (corb Ω a T σ t)).sum = n * T * (ts.map (wq Ω a)).sum := by
    rw [← List.sum_map_mul_left ts (wq Ω a) (n * T)]
    congr 1
    apply List.map_congr_left
    intro t _
    rw [mass_corb hΩ ha hσ hT, wq]
    simp only [T, n]
    field_simp
  have hle : mass T (lsum Ω a T σ ts) ≤ n * T := by
    unfold mass
    calc ∑ g, (volume (lsum Ω a T σ ts g)).toReal ≤ ∑ _g : Q, T :=
          Finset.sum_le_sum fun g _ => vol_le_T _
      _ = n * T := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hfull : ∀ g, (lsum Ω a T σ ts g).Nonempty → lsum Ω a T σ ts g = univ := by
    rcases lsum_alt (a := a) (σ := σ) (T := T) hΩ ts with A | B
    · exfalso
      rw [hmass] at A
      have : n * T * 1 < n * T * (ts.map (wq Ω a)).sum := mul_lt_mul_of_pos_left hw (mul_pos hnpos hTpos)
      linarith
    · exact B
  intro hν
  obtain ⟨g, hg, s, hs, hgs⟩ := Finset.mem_add.1 hν
  obtain ⟨m, hm, rfl⟩ := Finset.mem_image.1 hs
  -- `ts` is nonempty
  cases ts with
  | nil => simp at hw; linarith
  | cons t ts' =>
    rw [List.map_cons, List.sum_cons] at hg
    obtain ⟨g1, hg1, g2, hg2, rfl⟩ := Finset.mem_add.1 hg
    obtain ⟨x, hx, hx0, hxt⟩ := (Finset.mem_filter.1 hg1).2
    obtain ⟨w, hw2⟩ := lsum_nonempty (a := a) (T := T) (σ := σ) hΩ ts' g2 hg2
    have hz : (((x + m * a : ℝ)) : AddCircle T) ∈ corb Ω a T σ t (g1 + m • σ) := by
      refine mem_iUnion.2 ⟨m, mem_iUnion.2 ⟨hm, x, ⟨by simpa using hx, hx0, hxt⟩, rfl⟩⟩
    have hne := mem_lsum_cons hz hw2
    rw [show g1 + m • σ + g2 = g1 + g2 + m • σ by abel, hgs] at hne
    have hu := hfull _ ⟨_, hne⟩
    have hτmem : ((τ : ℝ) : AddCircle T) ∈ lsum Ω a T σ (t :: ts') ν := by rw [hu]; trivial
    obtain ⟨j, y, hy, hy0, hyt, hyz⟩ := lsum_point hΩ _ _ _ hτmem
    exact circ_avoid' hΩ ha hσ hT hτ hy (by linarith) hyz

/-- **lem:cj-winquot (d)**, quotient cardinality bound: `J = Stab(S)` contains `σ`, avoids `ν`, and
`Σ_i |A(t_i)+J| + 2|J| ≤ |Q| + k|J|` -/
theorem winquot_card {Ω : Q → Set ℝ} {σ ν : Q} (hΩ : TargetAdmissible Ω ν)
    (ts : List ℝ) (hts : ∀ t ∈ ts, 0 ≤ t) (hνS : ν ∉ (ts.map (At Ω)).sum + cyc σ) :
    let S := (ts.map (At Ω)).sum + cyc σ
    σ ∈ S.addStab ∧ ν ∉ S.addStab ∧
      (ts.map fun t => (At Ω t + S.addStab).card).sum + 2 * S.addStab.card ≤
        Fintype.card Q + ts.length * S.addStab.card := by
  classical
  intro S
  have h0A : ∀ t ∈ ts, (0 : Q) ∈ At Ω t := fun t ht =>
    Finset.mem_filter.2 ⟨Finset.mem_univ _, 0, hΩ.origin, le_rfl, hts t ht⟩
  have h0sum : ∀ M : List ℝ, (∀ t ∈ M, 0 ≤ t) → (0 : Q) ∈ (M.map (At Ω)).sum := by
    intro M hM
    induction M with
    | nil => simp
    | cons t M ih =>
      rw [List.map_cons, List.sum_cons]
      exact Finset.mem_add.2 ⟨0, Finset.mem_filter.2 ⟨Finset.mem_univ _, 0, hΩ.origin, le_rfl, hM t (by simp)⟩,
        0, ih fun s hs => hM s (List.mem_cons_of_mem _ hs), add_zero 0⟩
  have h0cyc : (0 : Q) ∈ cyc σ := (mem_cyc σ 0).2 (AddSubgroup.zero_mem _)
  have h0S : (0 : Q) ∈ S := Finset.mem_add.2 ⟨0, h0sum ts hts, 0, h0cyc, add_zero 0⟩
  have hSne : S.Nonempty := ⟨0, h0S⟩
  set J := S.addStab with hJ
  have hJS : J ⊆ S := by
    intro x hx
    have : x + 0 ∈ S + J := Finset.mem_add.2 ⟨0, h0S, x, hx, by rw [zero_add, add_zero]⟩
    rw [add_zero, Finset.add_addStab] at this
    exact this
  -- `σ ∈ J`: `S + σ = S`
  have hσJ : σ ∈ J := by
    rw [Finset.mem_addStab' hSne]
    have hcyc : ∀ x, x ∈ cyc σ → σ + x ∈ cyc σ := fun x hx => by
      rw [mem_cyc] at hx ⊢
      exact AddSubgroup.add_mem _ (AddSubgroup.mem_zmultiples σ) hx
    intro b hb
    obtain ⟨u, hu, v, hv, rfl⟩ := Finset.mem_add.1 hb
    exact Finset.mem_add.2 ⟨u, hu, σ + v, hcyc v hv, by simp only [vadd_eq_add]; abel⟩
  refine ⟨hσJ, fun h => hνS (hJS h), ?_⟩
  -- Kneser for the list `A(t_1), …, A(t_k), ⟨σ⟩`
  set L := (ts.map (At Ω)) ++ [cyc σ] with hL
  have hLsum : L.sum = S := by rw [hL, List.sum_append]; simp [S]
  have hLne : ∀ X ∈ L, X.Nonempty := by
    intro X hX
    rcases List.mem_append.1 hX with h | h
    · obtain ⟨t, ht, rfl⟩ := List.mem_map.1 h; exact ⟨0, h0A t ht⟩
    · rw [List.mem_singleton] at h; subst h; exact ⟨0, h0cyc⟩
  have hk := kneserL L (by simp [hL]) hLne
  rw [hLsum, ← hJ] at hk
  have hcycJ : (cyc σ + J).card = J.card := by
    have : cyc σ + J = J := by
      apply le_antisymm
      · intro y hy
        obtain ⟨u, hu, v, hv, rfl⟩ := Finset.mem_add.1 hy
        rw [mem_cyc] at hu
        obtain ⟨k, rfl⟩ := hu
        have hσJ' : σ ∈ (J : Set Q) := hσJ
        rw [Finset.coe_addStab hSne] at hσJ'
        have hk : k • σ ∈ AddAction.stabilizer Q (S : Set Q) := AddSubgroup.zsmul_mem _ hσJ' k
        have hv' : v ∈ (J : Set Q) := hv
        rw [Finset.coe_addStab hSne] at hv'
        have := AddSubgroup.add_mem _ hk hv'
        have h3 : (k • σ + v) ∈ (J : Set Q) := by rw [Finset.coe_addStab hSne]; exact this
        exact h3
      · intro y hy
        exact Finset.mem_add.2 ⟨0, h0cyc, y, hy, zero_add y⟩
    rw [this]
  have hmap : (L.map fun X => (X + J).card).sum =
      (ts.map fun t => (At Ω t + J).card).sum + J.card := by
    rw [hL, List.map_append, List.sum_append, List.map_map]
    simp [hcycJ]
    rfl
  rw [hmap] at hk
  have hlen : L.length = ts.length + 1 := by simp [hL]
  rw [hlen] at hk
  -- `|S| + |J| ≤ |Q|` (`J ⊆ S + J = S`, `ν + J` disjoint from `S`)
  have hdisj : Disjoint S (ν +ᵥ J) := by
    rw [Finset.disjoint_left]
    intro y hyS hyJ
    obtain ⟨k, hk, rfl⟩ := Finset.mem_vadd_finset.1 hyJ
    apply hνS
    have hnegk : -k ∈ J := by
      have hk' : k ∈ (J : Set Q) := hk
      rw [Finset.coe_addStab hSne] at hk'
      have h2 := (AddAction.stabilizer Q (S : Set Q)).neg_mem hk'
      have h3 : (-k) ∈ (J : Set Q) := by rw [Finset.coe_addStab hSne]; exact h2
      exact h3
    have : (ν +ᵥ k) + -k ∈ S + J := Finset.add_mem_add hyS hnegk
    rw [Finset.add_addStab] at this
    simpa [vadd_eq_add] using this
  have hcard : S.card + J.card ≤ Fintype.card Q := by
    rw [← Finset.card_vadd_finset ν J, ← Finset.card_union_of_disjoint hdisj]
    exact Finset.card_le_univ _
  have : (ts.length + 1) * J.card = ts.length * J.card + J.card := by ring
  rw [this] at hk
  omega


end D

end Shortcut.W8LOW.Low

#print axioms Shortcut.W8LOW.Low.kneserL
#print axioms Shortcut.W8LOW.Low.winquot_d_avoid
#print axioms Shortcut.W8LOW.Low.winquot_card
