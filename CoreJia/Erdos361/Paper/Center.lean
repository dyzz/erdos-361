module
public import Erdos361.Paper.SafeDivisor
public import Erdos361.W0.CentralFilling

@[expose] public section


/-!
# The centre bound and the rows it produces (E361_Unified §5, §7, §8)

* `center_bound`: the centre bound of §5 ("中心界"): a measurable family of mass exceeding
  `max (c-a) (b-c)` on the window `[a,b]` has `(n c, q)` as an `n`-fold sum for every `n ≥ 2`
  and every label `q`.
* `divisor_bound_top`, `divisor_bound`: formula (2) of §4 for a relative source with a hole
  at time `T` (the general form needed in §§7–8).
* `row_center`, `row_center'`, `row_center_self`: formula (R) of §8, the three fields
  `center`, `center'`, `center_self` of `Rows`.
* `row_pair`: the reflection gap `P` of §7, the field `pair` of `UpperRows`.
-/

set_option autoImplicit false
noncomputable section
open Set MeasureTheory
open Erdos361.Final Erdos361.W0Contract
open CoreJia.RealFiniteGrowth (mass)
open CoreJiaR7 (RelSource safe relSup)
open CoreJiaR7Counted

namespace Erdos361.Paper

/-! ## The centre bound -/

section Centre
variable {Q : Type*} [Fintype Q] [AddCommGroup Q]

omit [AddCommGroup Q] in
private theorem mass_nonneg (A : Q → Set ℝ) : 0 ≤ mass A :=
  div_nonneg (Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg) (Nat.cast_nonneg _)

omit [AddCommGroup Q] in
/-- The integral of the density over a window equals the (averaged) mass of the window. -/
private theorem density_window_integral {B : Q → Set ℝ} (hm : ∀ q, MeasurableSet (B q))
    {u v : ℝ} (huv : u ≤ v) :
    (∫ t in u..v, Erdos361.W0MeasuredFibers.density B t) = mass (fun q => B q ∩ Icc u v) := by
  classical
  have hi (q : Q) : IntervalIntegrable (Erdos361.W0MeasuredFibers.occupancy B q) volume u v := by
    apply intervalIntegrable_iff.mpr
    exact (intervalIntegrable_const (c := (1 : ℝ)) (μ := volume) (a := u)
      (b := v)).def'.indicator (hm q)
  unfold Erdos361.W0MeasuredFibers.density mass
  rw [intervalIntegral.integral_div, intervalIntegral.integral_finsetSum (fun q _ => hi q)]
  congr 1
  apply Finset.sum_congr rfl
  intro q _
  rw [intervalIntegral.integral_of_le huv]
  unfold Erdos361.W0MeasuredFibers.occupancy
  rw [setIntegral_indicator (hm q), setIntegral_const]
  simp only [smul_eq_mul, mul_one, Measure.real]
  congr 1
  apply measure_congr
  filter_upwards [Ioc_ae_eq_Icc (μ := volume) (a := u) (b := v)] with t ht
  change (t ∈ Ioc u v ∧ t ∈ B q) ↔ (t ∈ B q ∧ t ∈ Icc u v)
  rw [ht]; tauto

omit [Fintype Q] in
private theorem sums_translate {B C : Q → Set ℝ} {c : ℝ}
    (hBC : ∀ q x, x ∈ B q → x + c ∈ C q) :
    ∀ (n : ℕ) (p : ℝ × Q), p ∈ Erdos361.W0CentralFilling.sums B n →
      (p.1 + (n : ℝ) * c, p.2) ∈ Erdos361.W0CentralFilling.sums C n := by
  intro n
  induction n with
  | zero =>
    intro p hp
    have hp0 : p = 0 := hp
    subst hp0
    simp [Erdos361.W0CentralFilling.sums, Prod.ext_iff]
  | succ n ih =>
    rintro p ⟨u, hu, v, hv, rfl⟩
    have hu' : u.1 + c ∈ C u.2 := hBC _ _ hu
    have hv' := ih v hv
    have hmem : ((u.1 + c, u.2) : ℝ × Q) ∈ Erdos361.W0CentralFilling.points C := hu'
    have hsum := Set.add_mem_add hmem hv'
    have heq : ((u.1 + c, u.2) + (v.1 + (n : ℝ) * c, v.2) : ℝ × Q) =
        ((u + v).1 + ((n + 1 : ℕ) : ℝ) * c, (u + v).2) := by
      simp only [Prod.mk_add_mk, Prod.fst_add, Prod.snd_add, Prod.mk.injEq]
      refine ⟨by push_cast; ring, ?_⟩
      trivial
    rw [heq] at hsum
    exact hsum

/-- **The centre bound** (§5).  If a measurable family has, on the window `[a,b]`, more mass
than `max (c-a) (b-c)`, then every label is reached at time `n c` by an `n`-fold sum of points
of the family inside the window, for every `n ≥ 2`. -/
theorem center_bound {B : Q → Set ℝ} (hm : ∀ q, MeasurableSet (B q)) {a b c : ℝ} (hab : a ≤ b)
    (hlarge : max (c - a) (b - c) < mass (fun q => B q ∩ Icc a b))
    {n : ℕ} (hn : 2 ≤ n) (q : Q) :
    ((n : ℝ) * c, q) ∈ Erdos361.W0CentralFilling.sums (fun q => B q ∩ Icc a b) n := by
  classical
  set R : ℝ := max (c - a) (b - c) with hRdef
  have hR : 0 ≤ R := by
    rcases le_total c a with h | h
    · exact le_trans (by linarith) (le_max_right _ _)
    · exact le_trans (by linarith) (le_max_left _ _)
  set C : Q → Set ℝ := fun q => B q ∩ Icc a b with hC
  set B' : Q → Set ℝ := fun q => (fun x : ℝ => x + c) ⁻¹' C q with hB'
  have hm' : ∀ q, MeasurableSet (B' q) :=
    fun q => (measurable_add_const c) ((hm q).inter measurableSet_Icc)
  have hsub : ∀ q, B' q ⊆ Icc (-R) R := by
    intro q x hx
    have h1 : a ≤ x + c := hx.2.1
    have h2 : x + c ≤ b := hx.2.2
    have hl : c - a ≤ R := le_max_left _ _
    have hr : b - c ≤ R := le_max_right _ _
    exact ⟨by linarith, by linarith⟩
  have hvol : ∀ q, volume (B' q) = volume (C q) := fun q => measure_preimage_add_right volume c _
  have hmass : mass (fun q => B' q ∩ Icc (-R) R) = mass C := by
    unfold mass
    congr 1
    apply Finset.sum_congr rfl
    intro q _
    show (volume (B' q ∩ Icc (-R) R)).toReal = (volume (C q)).toReal
    rw [Set.inter_eq_self_of_subset_left (hsub q), hvol q]
  have hint : (∫ x in -R..R, Erdos361.W0MeasuredFibers.density B' x) = mass C := by
    rw [density_window_integral hm' (by linarith : -R ≤ R), hmass]
  have hlarge' : R < ∫ x in -R..R, Erdos361.W0MeasuredFibers.density B' x := by
    rw [hint]; exact hlarge
  have h0 := Erdos361.W0CentralFilling.dense_symmetric_sums hm' hR hlarge' n hn q
  have := sums_translate (B := B') (C := C) (c := c) (fun q x hx => hx) n _ h0
  simpa using this

end Centre

/-! ## Formula (2): the divisor bound for a source with a hole -/

section Divisor
variable {Q : Type*} [Fintype Q] [AddCommGroup Q]

/-- **Formula (2)**, generating case: a relative source `C` missing the point `(T, α)` has a
bounded prefix mass at every positive cutoff `v`.  This is `joint_divisor` with `J = C`. -/
theorem divisor_bound_top {C : Q → Set ℝ} (hC : RelSource C) {α : Q} {v T : ℝ} (hv : 0 < v)
    (hT : 0 ≤ T) (hTC : T ∉ C α) (hgen : Shortcut.W8UP.labels C v = ⊤) :
    ∃ k : ℕ, 1 ≤ k ∧ prefixMass C v ≤ (2 * (k : ℝ) * v - T) / (k * (k + 1)) := by
  rcases le_or_gt (prefixMass C v) 0 with hx0 | hx0
  · -- no mass: a large `k` makes the right-hand side nonnegative
    obtain ⟨k, hk⟩ := exists_nat_ge (T / v)
    rw [div_le_iff₀ hv] at hk
    refine ⟨k + 1, by omega, hx0.trans (div_nonneg ?_ (by positivity))⟩
    have := mul_nonneg (Nat.cast_nonneg (α := ℝ) k) hv.le
    push_cast
    linarith
  -- every point of `C` is safe for a point outside `C`
  obtain ⟨k, hk, h⟩ := joint_divisor (J := C) hC hv hT (fun q => (hC.closed q).measurableSet)
    (fun _ => subset_rfl) hC.additive (η := α) (fun g s hs hc => hTC (by
      have := hC.additive _ _ _ _ hs hc
      rwa [add_sub_cancel, add_sub_cancel] at this)) hx0 hgen
  exact ⟨k, hk, by linarith⟩

/-- The divisor bound when the target is in the subgroup generated by the labels up to `v`. -/
theorem divisor_bound_mem {C : Q → Set ℝ} (hC : RelSource C) {α : Q} {v T : ℝ} (hv : 0 < v)
    (hT : 0 ≤ T) (hTC : T ∉ C α) (hα : α ∈ Shortcut.W8UP.labels C v) :
    ∃ k : ℕ, 1 ≤ k ∧ prefixMass C v ≤ (2 * (k : ℝ) * v - T) / (k * (k + 1)) := by
  classical
  set L := Shortcut.W8UP.labels C v with hL
  let _ : Fintype L := Fintype.ofFinite L
  have eC := Shortcut.W8UP.restrict_mass' L (X := C) (d := v)
    (fun g ⟨t, ht, htd⟩ => Shortcut.W8UP.labels_mem ht htd)
  obtain ⟨k, hk1, hk⟩ := divisor_bound_top (C := fun l : L => C l)
    (Shortcut.W8UP.restrict_rel hC L) (α := (⟨α, hα⟩ : L)) hv hT hTC
    (AddSubgroup.closure_preimage_eq_top _)
  rw [eC] at hk
  refine ⟨k, hk1, le_trans ?_ hk⟩
  have hi := Shortcut.W8UP.one_le_index L
  have h0 : 0 ≤ prefixMass C v := CoreJia.prefixMass_nonneg _ _
  nlinarith

/-- **Formula (2)**: either the labels miss `α` (and the index bound applies, the index of a
proper subgroup being at least five for orders prime to six), or the divisor bound holds. -/
theorem divisor_bound {C : Q → Set ℝ} (hC : RelSource C)
    (hcop : Nat.Coprime (Fintype.card Q) 6) {α : Q} {v T : ℝ} (hv : 0 < v) (hT : 0 ≤ T)
    (hTC : T ∉ C α) :
    prefixMass C v ≤ v / 5 ∨
      ∃ k : ℕ, 1 ≤ k ∧ prefixMass C v ≤ (2 * (k : ℝ) * v - T) / (k * (k + 1)) := by
  classical
  set L := Shortcut.W8UP.labels C v with hL
  by_cases hα : α ∈ L
  · exact Or.inr (divisor_bound_mem hC hv hT hTC hα)
  · left
    have hne : L ≠ ⊤ := fun h => hα (h ▸ AddSubgroup.mem_top α)
    have hcard := CoreJiaR7Counted.five_mul_card_le (H := Q) hcop (K := L) hne
    have hmul := AddSubgroup.card_mul_index L
    have hcardQ : Nat.card Q = Fintype.card Q := Nat.card_eq_fintype_card
    have hLpos : 0 < Nat.card L := Nat.card_pos
    have h5 : 5 ≤ L.index := by
      by_contra hlt
      have hlt' : L.index ≤ 4 := by omega
      have : Nat.card L * L.index ≤ Nat.card L * 4 := Nat.mul_le_mul_left _ hlt'
      rw [hmul, hcardQ] at this
      omega
    have h5' : (5 : ℝ) ≤ (L.index : ℝ) := by exact_mod_cast h5
    have hcap := CoreJiaOrdinaryThird.support_capacity (Ω := C) L hv.le
      (fun g hg => AddSubgroup.subset_closure hg)
    refine hcap.trans ?_
    rw [div_le_div_iff₀ (by linarith) (by norm_num)]
    nlinarith

end Divisor

/-! ## The rows of §8: formula (R) -/

section Rows
variable {G H : Type} [AddCommGroup G] [Fintype G] [AddCommGroup H] [Fintype H]
variable {π : G →+ H} {M : G → Set ℝ} {ν : G} {d : ℝ}

/-- The infimum of the times of a positive-mass family inside `[0,d]`. -/
private theorem exists_inf_time {X : H → Set ℝ} (_hd : 0 ≤ d) (hpos : 0 < prefixMass X d) :
    ∃ a : ℝ, 0 ≤ a ∧ a ≤ d ∧ (∀ (h : H) (t : ℝ), t ∈ X h → t ∈ Icc 0 d → a ≤ t) ∧
      ∀ ε : ℝ, 0 < ε → ∃ (h : H) (t : ℝ), t ∈ X h ∧ t ∈ Icc 0 d ∧ t < a + ε := by
  classical
  obtain ⟨h0, t0, ht0, ht0d⟩ := exists_point_of_pos hpos
  set S : Set ℝ := ⋃ h, X h ∩ Icc 0 d with hS
  have hne : S.Nonempty := ⟨t0, mem_iUnion.mpr ⟨h0, ht0, ht0d⟩⟩
  have hbdd : BddBelow S := ⟨0, fun t ht => by
    obtain ⟨h, hh⟩ := mem_iUnion.mp ht
    exact hh.2.1⟩
  refine ⟨sInf S, le_csInf hne (fun t ht => by
      obtain ⟨h, hh⟩ := mem_iUnion.mp ht
      exact hh.2.1), ?_, ?_, ?_⟩
  · exact le_trans (csInf_le hbdd (mem_iUnion.mpr ⟨h0, ht0, ht0d⟩)) ht0d.2
  · intro h t ht htd
    exact csInf_le hbdd (mem_iUnion.mpr ⟨h, ht, htd⟩)
  · intro ε hε
    obtain ⟨t, hts, htlt⟩ := exists_lt_of_csInf_lt hne (by linarith : sInf S < sInf S + ε)
    obtain ⟨h, hh⟩ := mem_iUnion.mp hts
    exact ⟨h, t, hh.1, hh.2, htlt⟩

/-- `n` copies of a point of `X_i`. -/
private theorem nsmul_layerM (hM : RelSource M) (hp : (Nat.card π.ker).Prime) {i : ℕ} {h : H}
    {s : ℝ} (hs : s ∈ layer π M i h) :
    ∀ n : ℕ, (n : ℝ) * s ∈ layer π M (min (n * i) (Nat.card π.ker - 1)) (n • h) := by
  intro n
  induction n with
  | zero => simpa using C0_origin (π := π) hM
  | succ n ih =>
    have hadd := layer_add π hp (fun g g' a b ha hb => hM.additive g g' a b ha hb) hs ih
    have hsub := layer_anti π M (show min ((n + 1) * i) (Nat.card π.ker - 1) ≤
      min (i + min (n * i) (Nat.card π.ker - 1)) (Nat.card π.ker - 1) by
        have he : (n + 1) * i = n * i + i := by ring
        omega)
      (h + n • h)
    have he : ((n : ℝ) + 1) * s = s + (n : ℝ) * s := by ring
    have hl : (n + 1) • h = h + n • h := by rw [succ_nsmul']
    rw [hl]
    push_cast
    rw [he]
    exact hsub hadd

/-- `n + 1` copies of a point of `Y_j`. -/
private theorem nsmul_layerJ (hM : RelSource M) (hp : (Nat.card π.ker).Prime) {j : ℕ} {h : H}
    {u : ℝ} (hu : u ∈ layer π (safe M ν) j h) :
    ∀ n : ℕ, ((n : ℝ) + 1) * u ∈
      layer π (safe M ν) (min ((n + 1) * j) (Nat.card π.ker - 1)) ((n + 1) • h) := by
  intro n
  induction n with
  | zero =>
    have hsub := layer_anti π (safe M ν) (show min (1 * j) (Nat.card π.ker - 1) ≤ j by omega) h
    simpa using hsub hu
  | succ n ih =>
    have hadd := layer_add π hp
      (fun g g' a b ha hb => CoreJiaR7.safe_add hM ha (CoreJiaR7.safe_subset M ν g' hb)) hu ih
    have hsub := layer_anti π (safe M ν) (show min ((n + 1 + 1) * j) (Nat.card π.ker - 1) ≤
      min (j + min ((n + 1) * j) (Nat.card π.ker - 1)) (Nat.card π.ker - 1) by
        have he : (n + 1 + 1) * j = (n + 1) * j + j := by ring
        omega)
      (h + (n + 1) • h)
    have he : ((n : ℝ) + 1 + 1) * u = u + ((n : ℝ) + 1) * u := by ring
    have hl : (n + 1 + 1) • h = h + (n + 1) • h := by rw [succ_nsmul']
    rw [hl]
    push_cast
    rw [he]
    exact hsub hadd

/-- A word of `n` points of `X_i` lies in the capped layer. -/
private theorem sums_layerM (hM : RelSource M) (hp : (Nat.card π.ker).Prime) {a b : ℝ} (i : ℕ) :
    ∀ (n : ℕ) (p : ℝ × H),
      p ∈ Erdos361.W0CentralFilling.sums (fun h => layer π M i h ∩ Icc a b) n →
        p.1 ∈ layer π M (min (n * i) (Nat.card π.ker - 1)) p.2 := by
  intro n
  induction n with
  | zero =>
    intro p hp0
    have : p = 0 := hp0
    subst this
    simpa using C0_origin (π := π) hM
  | succ n ih =>
    rintro p ⟨u, hu, v, hv, rfl⟩
    have hu' : u.1 ∈ layer π M i u.2 := hu.1
    have hv' := ih v hv
    have hadd := layer_add π hp (fun g g' x y hx hy => hM.additive g g' x y hx hy) hu' hv'
    have hsub := layer_anti π M (show min ((n + 1) * i) (Nat.card π.ker - 1) ≤
      min (i + min (n * i) (Nat.card π.ker - 1)) (Nat.card π.ker - 1) by
        have he : (n + 1) * i = n * i + i := by ring
        omega)
      (u.2 + v.2)
    exact hsub hadd

/-- A word of `n + 1` points of `Y_j` lies in the capped safe layer. -/
private theorem sums_layerJ (hM : RelSource M) (hp : (Nat.card π.ker).Prime) {a b : ℝ} (j : ℕ) :
    ∀ (n : ℕ) (p : ℝ × H),
      p ∈ Erdos361.W0CentralFilling.sums (fun h => layer π (safe M ν) j h ∩ Icc a b) (n + 1) →
        p.1 ∈ layer π (safe M ν) (min ((n + 1) * j) (Nat.card π.ker - 1)) p.2 := by
  intro n
  induction n with
  | zero =>
    rintro p ⟨u, hu, v, hv, rfl⟩
    have hv0 : v = 0 := hv
    subst hv0
    have hsub := layer_anti π (safe M ν) (show min (1 * j) (Nat.card π.ker - 1) ≤ j by omega) u.2
    have : u.1 ∈ layer π (safe M ν) j u.2 := hu.1
    simpa using hsub this
  | succ n ih =>
    rintro p ⟨u, hu, v, hv, rfl⟩
    have hu' : u.1 ∈ layer π (safe M ν) j u.2 := hu.1
    have hv' := ih v hv
    have hadd := layer_add π hp
      (fun g g' x y hx hy => CoreJiaR7.safe_add hM hx (CoreJiaR7.safe_subset M ν g' hy)) hu' hv'
    have hsub := layer_anti π (safe M ν) (show min ((n + 1 + 1) * j) (Nat.card π.ker - 1) ≤
      min (j + min ((n + 1) * j) (Nat.card π.ker - 1)) (Nat.card π.ker - 1) by
        have he : (n + 1 + 1) * j = (n + 1) * j + j := by ring
        omega)
      (u.2 + v.2)
    exact hsub hadd

private theorem nsmul_layerJ1 (hM : RelSource M) (hp : (Nat.card π.ker).Prime) {j : ℕ} {h : H}
    {u : ℝ} (hu : u ∈ layer π (safe M ν) j h) {n : ℕ} (hn : 1 ≤ n) :
    (n : ℝ) * u ∈ layer π (safe M ν) (min (n * j) (Nat.card π.ker - 1)) (n • h) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have := nsmul_layerJ (ν := ν) hM hp hu m
  rw [show ((m : ℝ) + 1) = ((m + 1 : ℕ) : ℝ) from by push_cast; ring] at this
  exact this

private theorem sums_layerJ1 (hM : RelSource M) (hp : (Nat.card π.ker).Prime) {a b : ℝ} (j : ℕ)
    {n : ℕ} (hn : 1 ≤ n) (p : ℝ × H)
    (hmem : p ∈ Erdos361.W0CentralFilling.sums
      (fun h => layer π (safe M ν) j h ∩ Icc a b) n) :
    p.1 ∈ layer π (safe M ν) (min (n * j) (Nat.card π.ker - 1)) p.2 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  exact sums_layerJ (ν := ν) hM hp j m p hmem

omit [AddCommGroup G] [Fintype G] in
private theorem intervalMass_two_windows {A : Set ℝ} {a₁ b₁ a₂ b₂ : ℝ}
    (h : A ∩ Icc 0 d ⊆ Icc a₁ b₁ ∪ Icc a₂ b₂) :
    intervalMass A d ≤ max 0 (b₁ - a₁) + max 0 (b₂ - a₂) := by
  have h1 : volume (Icc a₁ b₁) ≤ ENNReal.ofReal (max 0 (b₁ - a₁)) := by
    rw [Real.volume_Icc]
    exact ENNReal.ofReal_le_ofReal (le_max_right _ _)
  have h2 : volume (Icc a₂ b₂) ≤ ENNReal.ofReal (max 0 (b₂ - a₂)) := by
    rw [Real.volume_Icc]
    exact ENNReal.ofReal_le_ofReal (le_max_right _ _)
  have hle : volume (A ∩ Icc 0 d) ≤
      ENNReal.ofReal (max 0 (b₁ - a₁) + max 0 (b₂ - a₂)) := by
    refine le_trans (measure_mono h) (le_trans (measure_union_le _ _) ?_)
    rw [ENNReal.ofReal_add (le_max_left _ _) (le_max_left _ _)]
    exact add_le_add h1 h2
  exact ENNReal.toReal_le_of_le_ofReal
    (by positivity) hle

omit [AddCommGroup G] [Fintype G] in
private theorem prefixMass_le_of_fibers {X : H → Set ℝ} {B : ℝ} (_hB : 0 ≤ B)
    (hx : ∀ h : H, intervalMass (X h) d ≤ B) : prefixMass X d ≤ B := by
  have hcard : (0 : ℝ) < Fintype.card H := by
    have : Nonempty H := ⟨0⟩
    exact_mod_cast Fintype.card_pos
  unfold prefixMass
  rw [div_le_iff₀ hcard]
  have := Finset.sum_le_sum (s := (Finset.univ : Finset H)) fun h (_ : h ∈ Finset.univ) => hx h
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at this
  linarith [this]

omit [AddCommGroup G] [Fintype G] in
/-- A late point of a family living in a window. -/
private theorem exists_late {X : H → Set ℝ} {a c : ℝ} (_hac : a ≤ c)
    (hX : ∀ (h : H) (y : ℝ), y ∈ X h → y ∈ Icc a c) (hne : ∃ h : H, (X h).Nonempty)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (h : H) (y : ℝ), y ∈ X h ∧ a + mass X - ε ≤ y := by
  obtain ⟨h0, y0, hy0⟩ := hne
  rcases le_or_gt (mass X) ε with hm | hm
  · exact ⟨h0, y0, hy0, by linarith [(hX h0 y0 hy0).1]⟩
  by_contra hcon
  push Not at hcon
  have hset : (fun h => X h ∩ Icc a (a + mass X - ε)) = X := by
    funext h
    ext y
    constructor
    · exact fun hy => hy.1
    · intro hy
      exact ⟨hy, (hX h y hy).1, le_of_lt (hcon h y hy)⟩
  have hw := Shortcut.W8UP.window_le X (a := a) (c := a + mass X - ε) (by linarith)
  rw [hset] at hw
  linarith

omit [AddCommGroup G] [Fintype G] in
/-- Two disjoint families inside one window. -/
private theorem mass_add_le_window {A B : H → Set ℝ} {a c : ℝ} (hac : a ≤ c)
    (hBm : ∀ h, MeasurableSet (B h)) (hA : ∀ h, A h ⊆ Icc a c) (hB : ∀ h, B h ⊆ Icc a c)
    (hdisj : ∀ h, Disjoint (A h) (B h)) : mass A + mass B ≤ c - a := by
  have hcard : (0 : ℝ) < Fintype.card H := by
    have : Nonempty H := ⟨0⟩
    exact_mod_cast Fintype.card_pos
  have hfib : ∀ h : H, (volume (A h)).toReal + (volume (B h)).toReal ≤ c - a := by
    intro h
    have hfin : volume (A h ∪ B h) ≠ ⊤ := by
      refine measure_ne_top_of_subset (s := Icc a c) ?_ (by simp)
      exact union_subset (hA h) (hB h)
    have hun : volume (A h ∪ B h) = volume (A h) + volume (B h) :=
      measure_union (hdisj h) (hBm h)
    have hle : volume (A h ∪ B h) ≤ volume (Icc a c) :=
      measure_mono (union_subset (hA h) (hB h))
    have h2 := ENNReal.toReal_mono (by simp : volume (Icc a c) ≠ ⊤) hle
    rw [hun] at h2 hfin
    rw [ENNReal.toReal_add (by
        refine ne_top_of_le_ne_top hfin ?_
        exact le_self_add) (by
        refine ne_top_of_le_ne_top hfin ?_
        exact le_add_self)] at h2
    rw [Real.volume_Icc, ENNReal.toReal_ofReal (by linarith)] at h2
    exact h2
  unfold mass
  rw [div_add_div _ _ (ne_of_gt hcard) (ne_of_gt hcard)]
  rw [div_le_iff₀ (by positivity)]
  have hsum := Finset.sum_le_sum (s := (Finset.univ : Finset H))
    fun h (_ : h ∈ Finset.univ) => hfib h
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hsum
  nlinarith [hsum, hcard]

private theorem max_div_zero (x : ℝ) (hd : 0 < d) : max 0 x / d = max 0 (x / d) := by
  rw [← max_div_div_right hd.le]
  simp

/-- **Formula (R)** of §8: `n ≥ 2` copies of a positive unsafe layer `X_i` together with one
positive safe layer `Y_j` whose indices reach the top.  This is the field `center` of `Rows`. -/
theorem row_center (hp : (Nat.card π.ker).Prime) (hM : RelSource M) (hd : 0 < d)
    (hdense : 1 / 2 < L π M d 0 / d) :
    ∀ n i j : ℕ, 2 ≤ n → 0 < L π M d i / d → 0 < V π M ν d j / d →
      Nat.card π.ker - 1 ≤ n * i + j →
      V π M ν d j / d ≤ max 0 (2 - 2 * (L π M d 0 / d) - (n : ℝ) * (L π M d i / d)) +
        max 0 ((n : ℝ) + 1 - 1 / d - (n : ℝ) * (L π M d i / d)) := by
  intro n i j hn hli hvj htop
  rw [lt_div_iff₀ hd] at hdense hli hvj
  have hL0 : d / 2 < L π M d 0 := by linarith
  have hLi : 0 < L π M d i := by linarith
  have hVj : 0 < V π M ν d j := by linarith
  have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  set T : ℝ := 2 * (d - L π M d 0) with hT
  have hcond := conductor hM hp hd hL0
  obtain ⟨a, ha0, had, halb, hap⟩ := exists_inf_time (X := layer π M i) hd.le hLi
  obtain ⟨b, hb0, hbd, hblb, hbp⟩ := exists_inf_time (X := layer π (safe M ν) j) hd.le hVj
  -- the word of `n + 1` layers forces the two infima apart
  have key1 : 1 - T ≤ (n : ℝ) * a + b := by
    by_contra hcon
    push Not at hcon
    set ε : ℝ := (1 - T - ((n : ℝ) * a + b)) / ((n : ℝ) + 1) with hε
    have hε0 : 0 < ε := div_pos (by linarith) (by linarith)
    have hεeq : ((n : ℝ) + 1) * ε = 1 - T - ((n : ℝ) * a + b) := by
      rw [hε]; field_simp
    obtain ⟨h1, s, hs, hsd, hslt⟩ := hap ε hε0
    obtain ⟨h2, u, hu, hud, hult⟩ := hbp ε hε0
    have hword := nsmul_layerM hM hp hs n
    have hsum := layer_add π hp (hadd_MJ hM) hword hu
    have hcap : min (min (n * i) (Nat.card π.ker - 1) + j) (Nat.card π.ker - 1)
        = Nat.card π.ker - 1 := by omega
    rw [hcap] at hsum
    have hlt := top_time hcond hsum
    have hnn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    nlinarith [hlt, hslt, hult]
  -- every point of `Y_j` is near one of the two ends
  have hmain : ∀ (h : H) (t : ℝ), t ∈ layer π (safe M ν) j h → t ∈ Icc 0 d →
      t ≤ b + (T - (n : ℝ) * L π M d i) ∨
        1 - (n : ℝ) * d + (n : ℝ) * L π M d i ≤ t := by
    intro h t ht htd
    have hnpos : (0 : ℝ) < (n : ℝ) := by linarith
    set c : ℝ := (1 - t) / (n : ℝ) with hc
    have hnc : (n : ℝ) * c = 1 - t := by rw [hc]; field_simp
    have hLmax : L π M d i ≤ max (c - a) (d - c) := by
      by_contra hcon
      push Not at hcon
      have hset : (fun h' => layer π M i h' ∩ Icc a d)
          = (fun h' => layer π M i h' ∩ Icc 0 d) := by
        funext h'
        ext x
        constructor
        · rintro ⟨hx, hx1, hx2⟩
          exact ⟨hx, by linarith, hx2⟩
        · rintro ⟨hx, hx1, hx2⟩
          exact ⟨hx, halb h' x hx ⟨hx1, hx2⟩, hx2⟩
      have hmass : mass (fun h' => layer π M i h' ∩ Icc a d) = L π M d i := by
        rw [hset]; rfl
      have hcb := center_bound (B := layer π M i)
        (layer_measurable π (fun g => (hM.closed g).measurableSet) i) (a := a) (b := d) had
        (by rw [hmass]; exact hcon) hn (π ν - h)
      have hw := sums_layerM hM hp i n _ hcb
      have hw' : (n : ℝ) * c ∈ layer π M (min (n * i) (Nat.card π.ker - 1)) (π ν - h) := hw
      have hsum := layer_add π hp (hadd_MJ hM) hw' ht
      have hcap : min (min (n * i) (Nat.card π.ker - 1) + j) (Nat.card π.ker - 1)
          = Nat.card π.ker - 1 := by omega
      rw [hcap, show π ν - h + h = π ν by abel, hnc, show 1 - t + t = (1 : ℝ) by ring] at hsum
      have hhole := top_hole hsum
      rw [show π ν - π ν = (0 : H) by abel, show (1 : ℝ) - 1 = (0 : ℝ) by ring] at hhole
      exact hhole (C0_origin (π := π) hM)
    rcases max_cases (c - a) (d - c) with ⟨he, _⟩ | ⟨he, _⟩ <;> rw [he] at hLmax
    · left
      nlinarith [hLmax, key1]
    · right
      nlinarith [hLmax]
  -- the mass of `Y_j` lives in two windows
  have hfib : ∀ h : H, intervalMass (layer π (safe M ν) j h) d ≤
      max 0 (T - (n : ℝ) * L π M d i) +
        max 0 ((n + 1 : ℝ) * d - 1 - (n : ℝ) * L π M d i) := by
    intro h
    have hsub : layer π (safe M ν) j h ∩ Icc 0 d ⊆
        Icc b (b + (T - (n : ℝ) * L π M d i)) ∪
          Icc (1 - (n : ℝ) * d + (n : ℝ) * L π M d i) d := by
      rintro t ⟨ht, htd⟩
      rcases hmain h t ht htd with h1 | h1
      · exact Or.inl ⟨hblb h t ht htd, h1⟩
      · exact Or.inr ⟨h1, htd.2⟩
    have h2 := intervalMass_two_windows (d := d) hsub
    rw [show b + (T - (n : ℝ) * L π M d i) - b = T - (n : ℝ) * L π M d i from by ring,
      show d - (1 - (n : ℝ) * d + (n : ℝ) * L π M d i)
        = (n + 1 : ℝ) * d - 1 - (n : ℝ) * L π M d i from by ring] at h2
    exact h2
  have hV := prefixMass_le_of_fibers (X := layer π (safe M ν) j) (d := d)
    (by positivity) hfib
  have hVd : V π M ν d j ≤ max 0 (T - (n : ℝ) * L π M d i) +
      max 0 ((n + 1 : ℝ) * d - 1 - (n : ℝ) * L π M d i) := hV
  have e1 : (T - (n : ℝ) * L π M d i) / d = 2 - 2 * (L π M d 0 / d) - (n : ℝ) * (L π M d i / d) := by
    rw [hT]; field_simp
  have e2 : ((n + 1 : ℝ) * d - 1 - (n : ℝ) * L π M d i) / d
      = (n : ℝ) + 1 - 1 / d - (n : ℝ) * (L π M d i / d) := by
    field_simp
  calc V π M ν d j / d
      ≤ (max 0 (T - (n : ℝ) * L π M d i) +
          max 0 ((n + 1 : ℝ) * d - 1 - (n : ℝ) * L π M d i)) / d :=
        div_le_div_of_nonneg_right hVd hd.le
    _ = max 0 ((T - (n : ℝ) * L π M d i) / d) +
          max 0 (((n + 1 : ℝ) * d - 1 - (n : ℝ) * L π M d i) / d) := by
        rw [add_div, max_div_zero _ hd, max_div_zero _ hd]
    _ = _ := by rw [e1, e2]

/-- **Formula (R)** with the roles exchanged: `n ≥ 2` copies of a positive safe layer `Y_j`
together with one positive unsafe layer `X_i`.  Field `center'` of `Rows`. -/
theorem row_center' (hp : (Nat.card π.ker).Prime) (hM : RelSource M) (hd : 0 < d)
    (hdense : 1 / 2 < L π M d 0 / d) :
    ∀ n i j : ℕ, 2 ≤ n → 0 < L π M d i / d → 0 < V π M ν d j / d →
      Nat.card π.ker - 1 ≤ n * j + i →
      L π M d i / d ≤ max 0 (2 - 2 * (L π M d 0 / d) - (n : ℝ) * (V π M ν d j / d)) +
        max 0 ((n : ℝ) + 1 - 1 / d - (n : ℝ) * (V π M ν d j / d)) := by
  intro n i j hn hli hvj htop
  rw [lt_div_iff₀ hd] at hdense hli hvj
  have hL0 : d / 2 < L π M d 0 := by linarith
  have hLi : 0 < L π M d i := by linarith
  have hVj : 0 < V π M ν d j := by linarith
  have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn1 : 1 ≤ n := by omega
  set T : ℝ := 2 * (d - L π M d 0) with hT
  have hcond := conductor hM hp hd hL0
  obtain ⟨a, ha0, had, halb, hap⟩ := exists_inf_time (X := layer π (safe M ν) j) hd.le hVj
  obtain ⟨b, hb0, hbd, hblb, hbp⟩ := exists_inf_time (X := layer π M i) hd.le hLi
  have key1 : 1 - T ≤ (n : ℝ) * a + b := by
    by_contra hcon
    push Not at hcon
    set ε : ℝ := (1 - T - ((n : ℝ) * a + b)) / ((n : ℝ) + 1) with hε
    have hε0 : 0 < ε := div_pos (by linarith) (by linarith)
    have hεeq : ((n : ℝ) + 1) * ε = 1 - T - ((n : ℝ) * a + b) := by
      rw [hε]; field_simp
    obtain ⟨h1, u, hu, hud, hult⟩ := hap ε hε0
    obtain ⟨h2, s, hs, hsd, hslt⟩ := hbp ε hε0
    have hword := nsmul_layerJ1 hM hp hu hn1
    have hsum := layer_add π hp
      (fun g g' x y hx hy => CoreJiaR7.safe_add hM hx hy) hword hs
    have hcap : min (min (n * j) (Nat.card π.ker - 1) + i) (Nat.card π.ker - 1)
        = Nat.card π.ker - 1 := by omega
    rw [hcap] at hsum
    have hlt := top_time hcond hsum
    have hnn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    nlinarith [hlt, hslt, hult]
  have hmain : ∀ (h : H) (t : ℝ), t ∈ layer π M i h → t ∈ Icc 0 d →
      t ≤ b + (T - (n : ℝ) * V π M ν d j) ∨
        1 - (n : ℝ) * d + (n : ℝ) * V π M ν d j ≤ t := by
    intro h t ht htd
    have hnpos : (0 : ℝ) < (n : ℝ) := by linarith
    set c : ℝ := (1 - t) / (n : ℝ) with hc
    have hnc : (n : ℝ) * c = 1 - t := by rw [hc]; field_simp
    have hVmax : V π M ν d j ≤ max (c - a) (d - c) := by
      by_contra hcon
      push Not at hcon
      have hset : (fun h' => layer π (safe M ν) j h' ∩ Icc a d)
          = (fun h' => layer π (safe M ν) j h' ∩ Icc 0 d) := by
        funext h'
        ext x
        constructor
        · rintro ⟨hx, hx1, hx2⟩
          exact ⟨hx, by linarith, hx2⟩
        · rintro ⟨hx, hx1, hx2⟩
          exact ⟨hx, halb h' x hx ⟨hx1, hx2⟩, hx2⟩
      have hmass : mass (fun h' => layer π (safe M ν) j h' ∩ Icc a d) = V π M ν d j := by
        rw [hset]; rfl
      have hcb := center_bound (B := layer π (safe M ν) j)
        (layer_measurable π (safe_measurable (η := ν) hM) j) (a := a) (b := d) had
        (by rw [hmass]; exact hcon) hn (π ν - h)
      have hw := sums_layerJ1 hM hp j hn1 _ hcb
      have hw' : (n : ℝ) * c ∈
          layer π (safe M ν) (min (n * j) (Nat.card π.ker - 1)) (π ν - h) := hw
      have hsum := layer_add π hp
        (fun g g' x y hx hy => CoreJiaR7.safe_add hM hx hy) hw' ht
      have hcap : min (min (n * j) (Nat.card π.ker - 1) + i) (Nat.card π.ker - 1)
          = Nat.card π.ker - 1 := by omega
      rw [hcap, show π ν - h + h = π ν by abel, hnc, show 1 - t + t = (1 : ℝ) by ring] at hsum
      have hhole := top_hole hsum
      rw [show π ν - π ν = (0 : H) by abel, show (1 : ℝ) - 1 = (0 : ℝ) by ring] at hhole
      exact hhole (C0_origin (π := π) hM)
    rcases max_cases (c - a) (d - c) with ⟨he, _⟩ | ⟨he, _⟩ <;> rw [he] at hVmax
    · left
      nlinarith [hVmax, key1]
    · right
      nlinarith [hVmax]
  have hfib : ∀ h : H, intervalMass (layer π M i h) d ≤
      max 0 (T - (n : ℝ) * V π M ν d j) +
        max 0 ((n + 1 : ℝ) * d - 1 - (n : ℝ) * V π M ν d j) := by
    intro h
    have hsub : layer π M i h ∩ Icc 0 d ⊆
        Icc b (b + (T - (n : ℝ) * V π M ν d j)) ∪
          Icc (1 - (n : ℝ) * d + (n : ℝ) * V π M ν d j) d := by
      rintro t ⟨ht, htd⟩
      rcases hmain h t ht htd with h1 | h1
      · exact Or.inl ⟨hblb h t ht htd, h1⟩
      · exact Or.inr ⟨h1, htd.2⟩
    have h2 := intervalMass_two_windows (d := d) hsub
    rw [show b + (T - (n : ℝ) * V π M ν d j) - b = T - (n : ℝ) * V π M ν d j from by ring,
      show d - (1 - (n : ℝ) * d + (n : ℝ) * V π M ν d j)
        = (n + 1 : ℝ) * d - 1 - (n : ℝ) * V π M ν d j from by ring] at h2
    exact h2
  have hLd : L π M d i ≤ max 0 (T - (n : ℝ) * V π M ν d j) +
      max 0 ((n + 1 : ℝ) * d - 1 - (n : ℝ) * V π M ν d j) :=
    prefixMass_le_of_fibers (X := layer π M i) (d := d) (by positivity) hfib
  have e1 : (T - (n : ℝ) * V π M ν d j) / d
      = 2 - 2 * (L π M d 0 / d) - (n : ℝ) * (V π M ν d j / d) := by
    rw [hT]; field_simp
  have e2 : ((n + 1 : ℝ) * d - 1 - (n : ℝ) * V π M ν d j) / d
      = (n : ℝ) + 1 - 1 / d - (n : ℝ) * (V π M ν d j / d) := by
    field_simp
  calc L π M d i / d
      ≤ (max 0 (T - (n : ℝ) * V π M ν d j) +
          max 0 ((n + 1 : ℝ) * d - 1 - (n : ℝ) * V π M ν d j)) / d :=
        div_le_div_of_nonneg_right hLd hd.le
    _ = max 0 ((T - (n : ℝ) * V π M ν d j) / d) +
          max 0 (((n + 1 : ℝ) * d - 1 - (n : ℝ) * V π M ν d j) / d) := by
        rw [add_div, max_div_zero _ hd, max_div_zero _ hd]
    _ = _ := by rw [e1, e2]

/-- **Formula (R)** for `n ≥ 2` copies of a single safe layer reaching the top.  Field
`center_self` of `Rows`. -/
theorem row_center_self (hp : (Nat.card π.ker).Prime) (hM : RelSource M) (hd : 0 < d)
    (hdense : 1 / 2 < L π M d 0 / d) :
    ∀ n j : ℕ, 2 ≤ n → 0 < V π M ν d j / d → Nat.card π.ker - 1 ≤ n * j →
      (n : ℝ) * (V π M ν d j / d) ≤ max (2 - 2 * (L π M d 0 / d)) ((n : ℝ) - 1 / d) := by
  intro n j hn hvj htop
  rw [lt_div_iff₀ hd] at hdense hvj
  have hL0 : d / 2 < L π M d 0 := by linarith
  have hVj : 0 < V π M ν d j := by linarith
  have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn1 : 1 ≤ n := by omega
  have hnpos : (0 : ℝ) < (n : ℝ) := by linarith
  set T : ℝ := 2 * (d - L π M d 0) with hT
  have hcond := conductor hM hp hd hL0
  obtain ⟨a, ha0, had, halb, hap⟩ := exists_inf_time (X := layer π (safe M ν) j) hd.le hVj
  have hcap : min (n * j) (Nat.card π.ker - 1) = Nat.card π.ker - 1 := by omega
  have key1 : 1 - T ≤ (n : ℝ) * a := by
    by_contra hcon
    push Not at hcon
    set ε : ℝ := (1 - T - (n : ℝ) * a) / (n : ℝ) with hε
    have hε0 : 0 < ε := div_pos (by linarith) hnpos
    have hεeq : (n : ℝ) * ε = 1 - T - (n : ℝ) * a := by
      rw [hε]; field_simp
    obtain ⟨h1, u, hu, hud, hult⟩ := hap ε hε0
    have hword := nsmul_layerJ1 hM hp hu hn1
    rw [hcap] at hword
    have hlt := top_time hcond hword
    nlinarith [hlt, hult]
  have hVmax : V π M ν d j ≤ max (1 / (n : ℝ) - a) (d - 1 / (n : ℝ)) := by
    by_contra hcon
    push Not at hcon
    have hset : (fun h' => layer π (safe M ν) j h' ∩ Icc a d)
        = (fun h' => layer π (safe M ν) j h' ∩ Icc 0 d) := by
      funext h'
      ext x
      constructor
      · rintro ⟨hx, hx1, hx2⟩
        exact ⟨hx, by linarith, hx2⟩
      · rintro ⟨hx, hx1, hx2⟩
        exact ⟨hx, halb h' x hx ⟨hx1, hx2⟩, hx2⟩
    have hmass : mass (fun h' => layer π (safe M ν) j h' ∩ Icc a d) = V π M ν d j := by
      rw [hset]; rfl
    have hcb := center_bound (B := layer π (safe M ν) j)
      (layer_measurable π (safe_measurable (η := ν) hM) j) (a := a) (b := d) had
      (by rw [hmass]; exact hcon) hn (π ν)
    have hw := sums_layerJ1 hM hp j hn1 _ hcb
    have hw' : (n : ℝ) * (1 / (n : ℝ)) ∈
        layer π (safe M ν) (min (n * j) (Nat.card π.ker - 1)) (π ν) := hw
    rw [hcap, show (n : ℝ) * (1 / (n : ℝ)) = 1 from by field_simp] at hw'
    have hhole := top_hole hw'
    rw [show π ν - π ν = (0 : H) by abel, show (1 : ℝ) - 1 = (0 : ℝ) by ring] at hhole
    exact hhole (C0_origin (π := π) hM)
  have hkey : (n : ℝ) * V π M ν d j ≤ max T ((n : ℝ) * d - 1) := by
    rcases max_cases (1 / (n : ℝ) - a) (d - 1 / (n : ℝ)) with ⟨he, _⟩ | ⟨he, _⟩ <;>
      rw [he] at hVmax
    · refine le_trans ?_ (le_max_left _ _)
      have h1 : (n : ℝ) * (1 / (n : ℝ)) = 1 := by field_simp
      nlinarith [hVmax, key1]
    · refine le_trans ?_ (le_max_right _ _)
      have h1 : (n : ℝ) * (1 / (n : ℝ)) = 1 := by field_simp
      nlinarith [hVmax]
  have e1 : T / d = 2 - 2 * (L π M d 0 / d) := by rw [hT]; field_simp
  have e2 : ((n : ℝ) * d - 1) / d = (n : ℝ) - 1 / d := by field_simp
  calc (n : ℝ) * (V π M ν d j / d) = ((n : ℝ) * V π M ν d j) / d := by ring
    _ ≤ max T ((n : ℝ) * d - 1) / d := div_le_div_of_nonneg_right hkey hd.le
    _ = max (T / d) (((n : ℝ) * d - 1) / d) := by rw [← max_div_div_right hd.le]
    _ = _ := by rw [e1, e2]

/-! ## The reflection gap of §7 -/

omit [AddCommGroup G] [Fintype G] [AddCommGroup H] [Fintype H] in
/-- The numerical content of the pair bound `P` of §7: the `k`-th divisor term never exceeds
`max{0, D - 2u/3, 3(2D-u)/7}`. -/
private theorem pair_numeric {D u κ b : ℝ} (_hD : 0 ≤ D) (hu : 0 ≤ u)
    (hκ : κ = 1 ∨ κ = 2 ∨ 3 ≤ κ)
    (hb : b * (κ ^ 2 + κ + 1) ≤ κ * (κ + 1) * D - (κ ^ 2 - κ + 1) * u) :
    b ≤ max 0 (max (D - 2 * u / 3) (3 * (2 * D - u) / 7)) := by
  have hκ1 : 1 ≤ κ := by rcases hκ with h | h | h <;> linarith
  have hpos : (0 : ℝ) < κ ^ 2 + κ + 1 := by nlinarith
  rcases le_or_gt u (3 * D / 5) with h5 | h5
  · refine le_trans ?_ (le_max_of_le_right (le_max_left _ _))
    have hprod : 0 ≤ (κ - 2) * (κ - 3) := by
      rcases hκ with h | h | h
      · rw [h]; norm_num
      · rw [h]; norm_num
      · nlinarith
    have hkey : κ * (κ + 1) * D - (κ ^ 2 - κ + 1) * u ≤ (D - 2 * u / 3) * (κ ^ 2 + κ + 1) := by
      nlinarith [hprod, hu]
    nlinarith [hb, hkey, hpos]
  · rcases hκ with h | h | h
    · subst h
      rcases le_or_gt 0 (2 * D - u) with hs | hs
      · refine le_trans ?_ (le_max_of_le_right (le_max_right _ _))
        linarith
      · refine le_trans ?_ (le_max_left _ _)
        linarith
    · subst h
      refine le_trans ?_ (le_max_of_le_right (le_max_right _ _))
      linarith
    · refine le_trans ?_ (le_max_of_le_right (le_max_right _ _))
      have hprod : 0 ≤ (κ - 2) * (2 * u * (2 * κ - 1) - D * (κ + 3)) := by
        have h1 : 3 * D ≤ 5 * u := by linarith
        have h2 : D * (κ + 3) ≤ 2 * u * (2 * κ - 1) := by nlinarith
        nlinarith
      nlinarith [hb, hpos, hprod]

/-- **The pair bound `P` of §7** (field `pair` of `UpperRows`): a doubly positive complementary
pair in the upper window. -/
theorem row_pair (hp : (Nat.card π.ker).Prime) (hM : RelSource M)
    (hcop : Nat.Coprime (Fintype.card H) 6) (hd1 : 1 / 3 ≤ d) (hd2 : d ≤ 1 / 2)
    (hdense : 1 / 2 < L π M d 0 / d) :
    ∀ i j : ℕ, 0 < L π M d i / d → 0 < V π M ν d j / d → Nat.card π.ker - 1 ≤ i + j →
      L π M d i / d + V π M ν d j / d ≤
        max 0 (max ((1 - L π M d 0 / d) - 2 * (1 / d - 2) / 3)
          (3 * (2 * (1 - L π M d 0 / d) - (1 / d - 2)) / 7)) := by
  intro i j hli hvj htop
  have hd : 0 < d := by linarith
  rw [lt_div_iff₀ hd] at hdense hli hvj
  have hL0d : L π M d 0 ≤ d := boxL (π := π) (M := M) (d := d) hd.le 0
  set W : ℝ := d - L π M d 0 with hW
  set U : ℝ := 1 - 2 * d with hU
  have hU0 : 0 ≤ U := by rw [hU]; linarith
  have hW0 : 0 ≤ W := by rw [hW]; linarith
  have hWhalf : W < d / 2 := by rw [hW]; linarith
  have hcond := conductor hM hp hd (by linarith : d / 2 < L π M d 0)
  have hC0 : RelSource (layer π M 0) := Shortcut.W8UP.layer_rel hM hp
  -- the total vacancy of `X_0` up to time one
  have hfull := Shortcut.W8UP.prefix_full (X := layer π M 0) (T := 2 * (d - L π M d 0))
    (a := d) (b := 1) hd.le hcond (by linarith) (by linarith)
  have hvac : L π M d 0 + (1 - d) ≤ prefixMass (layer π M 0) 1 := by
    have : prefixMass (layer π M 0) d = L π M d 0 := rfl
    linarith [hfull, this]
  -- the key unnormalised estimate
  have hkey : L π M d i + V π M ν d j ≤ max 0 (max (W - 2 * U / 3) (3 * (2 * W - U) / 7)) := by
    refine le_of_forall_pos_le_add fun ε hε => ?_
    set ε₁ : ℝ := min (ε / 4) (min (L π M d i) (V π M ν d j) / 2) with hε₁
    have hε₁0 : 0 < ε₁ := by
      rw [hε₁]
      refine lt_min (by linarith) (by
        refine div_pos (lt_min ?_ ?_) (by norm_num) <;> linarith)
    have hε₁ε : ε₁ ≤ ε / 4 := min_le_left _ _
    have hε₁L : ε₁ ≤ L π M d i / 2 :=
      le_trans (min_le_right _ _) (by
        refine div_le_div_of_nonneg_right ?_ (by norm_num)
        exact min_le_left _ _)
    have hε₁V : ε₁ ≤ V π M ν d j / 2 :=
      le_trans (min_le_right _ _) (by
        refine div_le_div_of_nonneg_right ?_ (by norm_num)
        exact min_le_right _ _)
    -- compact inner approximations
    obtain ⟨KX, hKXsub, hKXc, hKXm⟩ := inner_compact (G := H) (X := layer π M i)
      (layer_measurable π (fun g => (hM.closed g).measurableSet) i) d hε₁0
    obtain ⟨KY, hKYsub, hKYc, hKYm⟩ := inner_compact (G := H) (X := layer π (safe M ν) j)
      (layer_measurable π (safe_measurable (η := ν) hM) j) d hε₁0
    have hKXd : ∀ h, KX h ⊆ Icc 0 d := fun h => (hKXsub h).trans inter_subset_right
    have hKYd : ∀ h, KY h ⊆ Icc 0 d := fun h => (hKYsub h).trans inter_subset_right
    change L π M d i - ε₁ ≤ mass KX at hKXm
    change V π M ν d j - ε₁ ≤ mass KY at hKYm
    have hKXpos : 0 < mass KX := by linarith
    have hKYpos : 0 < mass KY := by linarith
    have hKXne := exists_nonempty_of_mass_pos hKXpos
    have hKYne := exists_nonempty_of_mass_pos hKYpos
    set S : H → Set ℝ := CoreJia.RealFiniteGrowth.sumset KX KY with hS
    have hSgrow := CoreJia.RealFiniteGrowth.compact_sumset_growth KX KY hKXc hKYc
      hKXd hKYd hKXne hKYne
    have hSsub : ∀ h, S h ⊆ Icc 0 (2 * d) := by
      intro h x hx
      obtain ⟨g, y, hy, z, hz, rfl⟩ := mem_iUnion.mp hx
      exact ⟨add_nonneg (hKXd g hy).1 (hKYd _ hz).1, by
        linarith [(hKXd g hy).2, (hKYd (h - g) hz).2]⟩
    have hSc : ∀ h, IsCompact (S h) :=
      fun h => isCompact_iUnion fun g => (hKXc g).add (hKYc (h - g))
    -- the reflection of `S` in `(1, π ν)`
    set R : H → Set ℝ := fun q => (fun y : ℝ => 1 - y) ⁻¹' S (π ν - q) with hR
    have hRm : ∀ q, MeasurableSet (R q) :=
      fun q => (measurable_const.sub measurable_id) (hSc _).isClosed.measurableSet
    have hRsub : ∀ (q : H) (y : ℝ), y ∈ R q → y ∈ Icc U 1 := by
      intro q y hy
      have h1 := hSsub (π ν - q) hy
      exact ⟨by rw [hU]; linarith [h1.2], by linarith [h1.1]⟩
    have hRne : ∃ q : H, (R q).Nonempty := by
      obtain ⟨g, x, hx⟩ := hKXne
      obtain ⟨h, y, hy⟩ := hKYne
      refine ⟨π ν - (g + h), 1 - (x + y), ?_⟩
      change 1 - (1 - (x + y)) ∈ S (π ν - (π ν - (g + h)))
      rw [sub_sub_cancel, sub_sub_cancel]
      refine mem_iUnion.mpr ⟨g, x, hx, y, ?_, rfl⟩
      rwa [add_sub_cancel_left]
    have hRmass : mass R = mass S := by
      unfold mass
      congr 1
      have hpres : ∀ q : H, volume (R q) = volume (S (π ν - q)) := by
        intro q
        exact (Measure.measurePreserving_sub_left volume (1 : ℝ)).measure_preimage
          (hSc _).isClosed.measurableSet.nullMeasurableSet
      have : ∀ q : H, (volume (R q)).toReal = (volume (S (π ν - q))).toReal := by
        intro q; rw [hpres q]
      rw [Finset.sum_congr rfl fun q _ => this q]
      exact Equiv.sum_comp (Equiv.subLeft (π ν)) (fun g => (volume (S g)).toReal)
    -- `R` avoids the bottom layer
    have hRavoid : ∀ (q : H) (y : ℝ), y ∈ R q → y ∉ layer π M 0 q := by
      intro q y hy
      obtain ⟨g, s, hs, t, ht, hst⟩ := mem_iUnion.mp hy
      have hst' : s + t = 1 - y := hst
      have hsX : s ∈ layer π M i g := (hKXsub g hs).1
      have htY : t ∈ layer π (safe M ν) j (π ν - q - g) := (hKYsub _ ht).1
      have hmiss := Shortcut.W8UP.safe_top hp hM (r := j) (s := i) (by omega) htY hsX
      rw [show π ν - (π ν - q - g + g) = q by abel,
        show (1 : ℝ) - (t + s) = y from by linarith] at hmiss
      exact hmiss
    -- the vacancy in the window `[U, 1]`
    have hwin : mass R + mass (fun q => layer π M 0 q ∩ Icc U 1) ≤ 1 - U := by
      refine mass_add_le_window (by rw [hU]; linarith)
        (fun h => (layer_measurable π (fun g => (hM.closed g).measurableSet) 0 h).inter
          measurableSet_Icc)
        (fun h => fun y hy => hRsub h y hy) (fun h => inter_subset_right) ?_
      intro h
      refine Set.disjoint_left.mpr fun y hy hy' => ?_
      exact hRavoid h y hy hy'.1
    have hsplit := prefixMass_split (layer π M 0) U 1
    set μ : ℝ := prefixMass (layer π M 0) U with hμ
    set b : ℝ := mass R with hb
    have hbS : L π M d i + V π M ν d j - 2 * ε₁ ≤ b := by
      linarith [hRmass]
    have hbμ : b ≤ μ + W - U := by rw [hW, hU]; linarith
    -- the divisor bound at the latest missing point
    have hμbound : μ ≤ max 0 (U / 5) ∨
        ∃ k : ℕ, 1 ≤ k ∧ μ ≤ (2 * (k : ℝ) * U - (U + b - ε₁)) / (k * (k + 1)) := by
      rcases le_or_gt U 0 with hU0' | hUpos
      · left
        refine le_trans ?_ (le_max_left _ _)
        have h1 : prefixMass (layer π M 0) U ≤ prefixMass (layer π M 0) 0 :=
          CoreJia.prefixMass_monotone _ hU0'
        have h2 : prefixMass (layer π M 0) 0 ≤ 0 := by
          simpa using prefixMass_le_self (layer π M 0) (le_refl (0 : ℝ))
        rw [hμ]; linarith
      · obtain ⟨q₀, y₀, hy₀, hy₀late⟩ := exists_late (X := R)
          (a := U) (c := 1) (by rw [hU]; linarith) hRsub hRne hε₁0
        have hy₀0 : 0 ≤ y₀ := le_trans hUpos.le (hRsub q₀ y₀ hy₀).1
        rcases divisor_bound (C := layer π M 0) hC0 hcop (α := q₀) (v := U) (T := y₀)
          hUpos hy₀0 (hRavoid q₀ y₀ hy₀) with hcase | ⟨k, hk1, hk⟩
        · exact Or.inl (le_trans hcase (le_max_right _ _))
        · refine Or.inr ⟨k, hk1, le_trans hk ?_⟩
          have hkpos : (0 : ℝ) < (k : ℝ) * ((k : ℝ) + 1) := by
            have : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
            nlinarith
          refine div_le_div_of_nonneg_right ?_ hkpos.le
          linarith [hy₀late]
    -- conclude
    rcases hμbound with hcase | ⟨k, hk1, hk⟩
    · have hU5 : max 0 (U / 5) = U / 5 := max_eq_right (by linarith)
      rw [hU5] at hcase
      refine le_trans ?_ (add_le_add (le_max_of_le_right (le_max_left _ _)) (le_refl ε))
      linarith
    · have hκ1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
      have hkpos : (0 : ℝ) < (k : ℝ) * ((k : ℝ) + 1) := by nlinarith
      have hk' : μ * ((k : ℝ) * ((k : ℝ) + 1)) ≤ 2 * (k : ℝ) * U - (U + b - ε₁) := by
        rw [le_div_iff₀ hkpos] at hk
        linarith [hk]
      have hnum : (b - ε₁ / 3) * ((k : ℝ) ^ 2 + (k : ℝ) + 1) ≤
          (k : ℝ) * ((k : ℝ) + 1) * W - ((k : ℝ) ^ 2 - (k : ℝ) + 1) * U := by
        have h3 : (3 : ℝ) ≤ (k : ℝ) ^ 2 + (k : ℝ) + 1 := by nlinarith
        nlinarith [hk', hbμ, hε₁0]
      have hcases : (k : ℝ) = 1 ∨ (k : ℝ) = 2 ∨ 3 ≤ (k : ℝ) := by
        rcases (by omega : k = 1 ∨ k = 2 ∨ 3 ≤ k) with h | h | h
        · left; rw [h]; norm_num
        · right; left; rw [h]; norm_num
        · right; right; exact_mod_cast h
      have hpn := pair_numeric (D := W) (u := U) (κ := (k : ℝ)) (b := b - ε₁ / 3)
        hW0 hU0 hcases hnum
      linarith
  -- normalise
  have e1 : (W - 2 * U / 3) / d = (1 - L π M d 0 / d) - 2 * (1 / d - 2) / 3 := by
    rw [hW, hU]; field_simp
  have e2 : (3 * (2 * W - U) / 7) / d = 3 * (2 * (1 - L π M d 0 / d) - (1 / d - 2)) / 7 := by
    rw [hW, hU]; field_simp
  calc L π M d i / d + V π M ν d j / d = (L π M d i + V π M ν d j) / d := by ring
    _ ≤ max 0 (max (W - 2 * U / 3) (3 * (2 * W - U) / 7)) / d :=
      div_le_div_of_nonneg_right hkey hd.le
    _ = max 0 (max ((W - 2 * U / 3) / d) ((3 * (2 * W - U) / 7) / d)) := by
      rw [max_div_zero _ hd, ← max_div_div_right hd.le]
    _ = _ := by rw [e1, e2]

end Rows

end Erdos361.Paper
end
