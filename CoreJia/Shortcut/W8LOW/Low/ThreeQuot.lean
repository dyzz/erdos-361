module
public import Shortcut.W8LOW.Low.RowsH
public import Shortcut.W8LOW.Low.Bridge
public import Shortcut.W8LOW.Low.Union
public import Shortcut.W8LOW.W8.Defs

@[expose] public section


/-!
# `lem:cj-threequot` (8.157), class level: the constraint rows `W8.Hyp` from an admissible family

For a `Clock Ω ν σ a d` on a finite abelian `Q` (zero time only at label `0`), a subgroup `H ∋ σ` and an
isomorphism `e : Q ⧸ H ≃+ ZMod n`, we define on `ZMod n` (paper's proof of lem:cj-threequot):
* `A` = active classes, `Z` = half-full classes;
* `w_i` = (infimum of the positive arrival times of class `i`, capped at `1+a`)/`d`, `w_0 = 0`
  (`birth Ω (1+a) H`);
* `u_i = θ_i/d` on `Z` (`1` elsewhere), `f_i = φ_i/d`;
and prove all rows of `W8.Hyp n (e ν̄) k A Z (1/d) (a/d) B w u f` except the budget rows, which are hypotheses
(`b0`–`b6`, proved at model level). Also: `0 ∈ A`, `Z ⊆ A`, the avoidance `c ∉ 2Z + (k-2)A`, and
`Σ_{A} f = n·F(d)/d`.
-/

set_option autoImplicit false

noncomputable section

open MeasureTheory Set Finset
open scoped Classical

namespace Shortcut.W8LOW.Low
open Erdos361.Final Erdos361.W0Contract Shortcut.W8LOW.W8

variable {Q : Type*} [Fintype Q] [AddCommGroup Q]
variable {Ω : Q → Set ℝ} {ν σ : Q} {a d : ℝ} {H : AddSubgroup Q}

/-! ### arrival times -/

theorem clockT (C : Clock Ω ν σ a d) : Clock Ω ν σ a (1 + a) :=
  { adm := C.adm, ha := C.ha, had := by linarith [C.ha], root := C.root, least := C.least }

/-- the birth with a larger cap is larger -/
theorem birth_mono {d T : ℝ} (hd : 0 ≤ d) (hdT : d ≤ T) (y : Q ⧸ H) : birth Ω d H y ≤ birth Ω T H y := by
  apply le_csInf ⟨T, mem_insert _ _⟩
  intro x hx
  rcases hx with rfl | ⟨h0, hxT, g, hg, hxΩ⟩
  · exact (birth_le hd y).trans hdT
  · by_cases hxd : x ≤ d
    · exact birth_le_of hd hg hxΩ h0 hxd
    · exact (birth_le hd y).trans (le_of_not_ge hxd)

/-- if the larger-cap birth is `≤ d`, both agree -/
theorem birth_eq_of_le {d T : ℝ} (hd : 0 ≤ d) (hdT : d ≤ T) (y : Q ⧸ H) (h : birth Ω T H y ≤ d) :
    birth Ω T H y = birth Ω d H y := by
  refine le_antisymm ?_ (birth_mono hd hdT y)
  apply le_csInf ⟨d, mem_insert _ _⟩
  intro x hx
  rcases hx with rfl | ⟨h0, hxd, g, hg, hxΩ⟩
  · exact h
  · exact birth_le_of (hd.trans hdT) hg hxΩ h0 (hxd.trans hdT)

theorem birth_eq_of_lt (C : Clock Ω ν σ a d) (hdT : d ≤ 1 + a) (y : Q ⧸ H) (h : birth Ω d H y < d) :
    birth Ω (1 + a) H y = birth Ω d H y := by
  have hd : 0 ≤ d := C.ha.le.trans C.had
  apply birth_eq_of_le hd hdT y
  apply le_of_forall_pos_lt_add
  intro ε hε
  set δ := min ε ((d - birth Ω d H y) / 2)
  have hδ : 0 < δ := lt_min hε (by linarith)
  obtain ⟨g, hg, x, hx, h0, hxd, hxl⟩ := birth_approx (Ω := Ω) hd y hδ (by
    have := min_le_right ε ((d - birth Ω d H y) / 2); linarith)
  have := birth_le_of (d := 1 + a) (by linarith) hg hx h0 (hxd.trans hdT)
  have := min_le_left ε ((d - birth Ω d H y) / 2)
  linarith

/-- active nonzero classes (zero time only at label `0`) have a positive point `≤ d` -/
theorem birthT_eq (C : Clock Ω ν σ a d) (hdT : d ≤ 1 + a) (hz : ∀ g, (0 : ℝ) ∈ Ω g → g = 0) {y : Q ⧸ H}
    (hy : Active Ω d H y) (hy0 : y ≠ 0) : birth Ω (1 + a) H y = birth Ω d H y := by
  have hd : 0 ≤ d := C.ha.le.trans C.had
  obtain ⟨g, hg, x, hx, hxd⟩ := hy
  have hx0 : 0 < x := by
    rcases (C.adm.nonnegative _ _ hx).lt_or_eq with h | h
    · exact h
    · rw [← h] at hx
      have := hz g hx
      subst this
      rw [mem_lab] at hg
      exact absurd (by rw [← hg]; rfl) hy0
  apply birth_eq_of_le hd hdT y
  have hb : birth Ω (1 + a) H y ≤ x := birth_le_of (by linarith [C.ha]) hg hx hx0 (hxd.trans hdT)
  exact hb.trans hxd

/-- an inactive class has arrival `≥ d` -/
theorem birthT_ge_of_not_active (C : Clock Ω ν σ a d) (hdT : d ≤ 1 + a) {y : Q ⧸ H} (hy : ¬ Active Ω d H y) :
    d ≤ birth Ω (1 + a) H y := by
  by_contra hlt
  push Not at hlt
  have hT : (0 : ℝ) ≤ 1 + a := by linarith [C.ha]
  obtain ⟨g, hg, x, hx, _, _, hxl⟩ := birth_approx (Ω := Ω) (d := 1 + a) hT y
    (ε := d - birth Ω (1 + a) H y) (by linarith) (by linarith)
  exact hy ⟨g, hg, x, hx, by linarith⟩

theorem half_eq_of_not (C : Clock Ω ν σ a d) {y : Q ⧸ H} (hy : ¬ HalfFull Ω a d H y) :
    half Ω a d H y = d := by
  have hd : 0 ≤ d := C.ha.le.trans C.had
  refine le_antisymm (half_le hd y) ?_
  apply le_csInf ⟨d, mem_insert _ _⟩
  intro x hx
  rcases hx with rfl | ⟨h0, hxd, hs⟩
  · exact le_rfl
  · exact absurd ⟨x, h0, hxd, hs⟩ hy

theorem half_nonneg (C : Clock Ω ν σ a d) (y : Q ⧸ H) : 0 ≤ half Ω a d H y :=
  le_trans (le_trans C.ha.le (le_birth C y)) (birth_le_half C y)

/-- the row `u_z + u_{z'} + w_y ≥ h + x` before division: two half-full classes and an arrival point -/
theorem uz_point (C : Clock Ω ν σ a d) (hσH : σ ∈ H) {z w : Q ⧸ H} (hz : HalfFull Ω a d H z)
    (hw : HalfFull Ω a d H w) {γ : Q} {e : ℝ} (he : e ∈ Ω γ) (hsum : ((ν - γ : Q) : Q ⧸ H) = z + w) :
    1 + a ≤ half Ω a d H z + half Ω a d H w + e := by
  have hd : 0 ≤ d := C.ha.le.trans C.had
  by_contra hlt
  push Not at hlt
  set ε := (1 + a - (half Ω a d H z + half Ω a d H w + e)) / 3
  have hε : 0 < ε := by simp only [ε]; linarith
  obtain ⟨vz, _, _, hsz, hvz⟩ := half_approx hd hz hε
  obtain ⟨vw, _, _, hsw, hvw⟩ := half_approx hd hw hε
  have hst := classstrips_ii C.adm C.ha C.root hσH z w he hsum (t := vz) (u := vw)
    (by simp only [ε] at hvz hvw; linarith)
  have hI := index_pos H
  have : a / H.index = 2 * (a / (2 * H.index)) := by field_simp
  linarith

theorem uz_row (C : Clock Ω ν σ a d) (hσH : σ ∈ H) {z w : Q ⧸ H} (hz : HalfFull Ω a d H z)
    (hw : HalfFull Ω a d H w) {y : Q ⧸ H} (hy : y = (ν : Q ⧸ H) - z - w) :
    1 + a ≤ half Ω a d H z + half Ω a d H w + birth Ω (1 + a) H y := by
  have hT : (0 : ℝ) ≤ 1 + a := by linarith [C.ha]
  have hθ := half_nonneg C z
  have hθ' := half_nonneg C w
  by_cases hcap : birth Ω (1 + a) H y < 1 + a
  · apply le_of_forall_pos_lt_add
    intro ε hε
    set δ := min ε ((1 + a - birth Ω (1 + a) H y) / 2)
    have hδ : 0 < δ := lt_min hε (by linarith)
    obtain ⟨g, hg, x, hx, _, _, hxl⟩ := birth_approx (Ω := Ω) hT y hδ (by
      have := min_le_right ε ((1 + a - birth Ω (1 + a) H y) / 2); linarith)
    rw [mem_lab] at hg
    have hsum : ((ν - g : Q) : Q ⧸ H) = z + w := by
      rw [QuotientAddGroup.mk_sub, hg, hy]; abel
    have := uz_point C hσH hz hw hx hsum
    have := min_le_left ε ((1 + a - birth Ω (1 + a) H y) / 2)
    linarith
  · push Not at hcap
    linarith

/-- `c ∉ 2Z + (k-2)A` (classrows (g) with `k d ≤ 1`) -/
theorem avoid_row (C : Clock Ω ν σ a d) (hσH : σ ∈ H) {k : ℕ} (hk : (k : ℝ) * d ≤ 1) {z w : Q ⧸ H}
    (hz : HalfFull Ω a d H z) (hw : HalfFull Ω a d H w) (l : List (Q ⧸ H)) (hl : ∀ y ∈ l, Active Ω d H y)
    (hlen : l.length + 2 = k) : z + w + l.sum ≠ (ν : Q ⧸ H) := by
  intro hsum
  have hd : 0 ≤ d := C.ha.le.trans C.had
  have hg := rows_g C hσH z w hz hw l hl hsum
  have h1 := (rows_b C z).1
  have h2 := (rows_b C w).1
  have h3 : (l.map (birth Ω d H)).sum ≤ l.length * d := by
    have : ∀ x ∈ l.map (birth Ω d H), x ≤ d := by
      intro x hx
      obtain ⟨y, _, rfl⟩ := List.mem_map.1 hx
      exact birth_le hd y
    simpa using List.sum_le_length_nsmul _ d this
  have hkR : (l.length : ℝ) + 2 = k := by exact_mod_cast hlen
  have : (k : ℝ) * d = l.length * d + 2 * d := by rw [← hkR]; ring
  linarith [C.ha]

/-- the `f3` row: `2φ_i + φ_j ≤ d` when `z + i + j + Σl = ν̄` with `k-3` active shifts -/
theorem f3_row (C : Clock Ω ν σ a d) (hσH : σ ∈ H) {k : ℕ} (hk3 : 3 ≤ k) (hk : (k : ℝ) * d ≤ 1)
    {z i j : Q ⧸ H} (hz : HalfFull Ω a d H z) (hi : Active Ω d H i) (hj : Active Ω d H j)
    (hi' : ¬ HalfFull Ω a d H i) (hj' : ¬ HalfFull Ω a d H j)
    (l : List (Q ⧸ H)) (hl : ∀ y ∈ l, Active Ω d H y) (hlen : l.length + 3 = k)
    (hsum : i + j + z + l.sum = (ν : Q ⧸ H)) :
    2 * phi Ω d H i + phi Ω d H j ≤ d := by
  have hd : 0 ≤ d := C.ha.le.trans C.had
  have hε : 0 < a / (k + 1) := div_pos C.ha (by positivity)
  obtain ⟨γ, e, he, hγ, hel⟩ := list_point C hε l hl
  have hbl : (l.map (birth Ω d H)).sum ≤ l.length * d := by
    have : ∀ x ∈ l.map (birth Ω d H), x ≤ d := by
      intro x hx
      obtain ⟨y, _, rfl⟩ := List.mem_map.1 hx
      exact birth_le hd y
    simpa using List.sum_le_length_nsmul _ d this
  have hkR : (l.length : ℝ) + 3 = k := by exact_mod_cast hlen
  have htime : d + d + d + e < 1 + a := by
    have h1 : (l.length : ℝ) * (a / (k + 1)) < a := by
      rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
      have : (l.length : ℝ) < k + 1 := by linarith
      nlinarith [C.ha]
    have : (k : ℝ) * d = l.length * d + 3 * d := by rw [← hkR]; ring
    linarith
  have hiii := classstrips_iii_gen C.adm C.ha C.root hσH he htime z i j
    (by rw [← hsum, hγ]; abel) (active_point C (hz.active C)) (active_point C hi) (active_point C hj)
    (hz.occ_gt C hσH)
  have di := (rows_d C hσH i hi').2
  have dj := (rows_d C hσH j hj').2
  have h1 := hiii.1
  unfold occ at di dj
  nlinarith

/-- non-active classes have no score -/
theorem phi_zero_of_not_active {y : Q ⧸ H} (hy : ¬ Active Ω d H y) : phi Ω d H y = 0 := by
  unfold phi sc
  have : ∀ g ∈ lab H y, (volume (Ω g ∩ Icc 0 d)).toReal = 0 := by
    intro g hg
    have : Ω g ∩ Icc 0 d = ∅ :=
      Set.eq_empty_of_forall_notMem fun x hx => hy ⟨g, hg, x, hx.1, hx.2.2⟩
    rw [this]; simp
  rw [Finset.sum_congr rfl this]
  simp

/-! ### the rows on `ZMod n` -/

section OnZMod
variable {n : ℕ} [NeZero n] (e : (Q ⧸ H) ≃+ ZMod n)

def actZ (Ω : Q → Set ℝ) (d : ℝ) (H : AddSubgroup Q) (e : (Q ⧸ H) ≃+ ZMod n) : Finset (ZMod n) :=
  Finset.univ.filter fun i => Active Ω d H (e.symm i)

def halfZ (Ω : Q → Set ℝ) (a d : ℝ) (H : AddSubgroup Q) (e : (Q ⧸ H) ≃+ ZMod n) : Finset (ZMod n) :=
  Finset.univ.filter fun i => HalfFull Ω a d H (e.symm i)

def wZ (Ω : Q → Set ℝ) (a d : ℝ) (H : AddSubgroup Q) (e : (Q ⧸ H) ≃+ ZMod n) (i : ZMod n) : ℝ :=
  if i = 0 then 0 else birth Ω (1 + a) H (e.symm i) / d

def uZ (Ω : Q → Set ℝ) (a d : ℝ) (H : AddSubgroup Q) (e : (Q ⧸ H) ≃+ ZMod n) (i : ZMod n) : ℝ :=
  if HalfFull Ω a d H (e.symm i) then half Ω a d H (e.symm i) / d else 1

def fZ (Ω : Q → Set ℝ) (d : ℝ) (H : AddSubgroup Q) (e : (Q ⧸ H) ≃+ ZMod n) (i : ZMod n) : ℝ :=
  phi Ω d H (e.symm i) / d

variable {e}

theorem uZ_eq (C : Clock Ω ν σ a d) (i : ZMod n) : uZ Ω a d H e i = half Ω a d H (e.symm i) / d := by
  have hd : 0 < d := C.ha.trans_le C.had
  unfold uZ
  split_ifs with h
  · rfl
  · rw [half_eq_of_not C h, div_self hd.ne']

/-- `b_i ≤ β_i/d` on active classes, with equality off `0` -/
theorem bv_le (C : Clock Ω ν σ a d) (hdT : d ≤ 1 + a) (hz : ∀ g, (0 : ℝ) ∈ Ω g → g = 0) {i : ZMod n}
    (hi : Active Ω d H (e.symm i)) : bv (a / d) (wZ Ω a d H e) i ≤ birth Ω d H (e.symm i) / d := by
  have hd : 0 < d := C.ha.trans_le C.had
  unfold bv wZ
  split_ifs with h0
  · exact div_le_div_of_nonneg_right (le_birth C _) hd.le
  · rw [birthT_eq C hdT hz hi (by simpa using h0)]

theorem hyp_rows (C : Clock Ω ν σ a d) (hz : ∀ g, (0 : ℝ) ∈ Ω g → g = 0) (hσH : σ ∈ H)
    {k : ℕ} (hk3 : 3 ≤ k) (hkh : (k : ℝ) ≤ 1 / d) (hkh1 : 1 / d ≤ k + 1) {B : ℝ} (hB0 : 0 ≤ B)
    (b2 : 1 ≤ ((k : ℝ) + 3) * B) (b3 : (k : ℝ) + 1 - 1 / d ≤ ((k : ℝ) + 1) * B)
    (b4 : 1 / d ≤ ((k : ℝ) + 1) * ((k : ℝ) + 2) * B) (b5 : 1 ≤ (n : ℝ) * B) (b6 : 12 - 1 / d ≤ 54 * B) :
    Hyp n (e (ν : Q ⧸ H)) k (actZ Ω d H e) (halfZ Ω a d H e) (1 / d) (a / d) B
      (wZ Ω a d H e) (uZ Ω a d H e) (fZ Ω d H e) := by
  have hd : 0 < d := C.ha.trans_le C.had
  have CT := clockT C
  have hkd : (k : ℝ) * d ≤ 1 := by rw [le_div_iff₀ hd] at hkh; linarith
  have hd3 : d ≤ 1 / 3 := by
    have : (3 : ℝ) ≤ k := by exact_mod_cast hk3
    rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 3)]; nlinarith
  have hdT : d ≤ 1 + a := by linarith [C.ha]
  have memA : ∀ i, i ∈ actZ Ω d H e ↔ Active Ω d H (e.symm i) := fun i => by simp [actZ]
  have memZ : ∀ i, i ∈ halfZ Ω a d H e ↔ HalfFull Ω a d H (e.symm i) := fun i => by simp [halfZ]
  have wpos : ∀ i, 0 ≤ wZ Ω a d H e i := fun i => by
    unfold wZ; split_ifs
    · exact le_rfl
    · exact div_nonneg (le_trans C.ha.le (le_birth CT _)) hd.le
  have hsymm0 : ∀ i : ZMod n, e.symm i = 0 ↔ i = 0 := fun i => by
    constructor
    · intro h; simpa using congrArg e h
    · rintro rfl; simp
  refine
    { h_nn := by positivity
      x_nn := div_nonneg C.ha.le hd.le
      B_nn := hB0
      w_nn := wpos
      u_nn := fun i => by rw [uZ_eq C]; exact div_nonneg (half_nonneg C _) hd.le
      f_nn := fun i => div_nonneg (rows_a3 C _).1 hd.le
      w0 := by simp [wZ]
      b0 := hkh
      b1 := hkh1
      b2 := b2
      b3 := b3
      b4 := b4
      b5 := b5
      b6 := b6
      sub := ?_
      ul := ?_
      ub := ?_
      uz := ?_
      ua := ?_
      ba := ?_
      bo := ?_
      f1 := ?_
      f2 := ?_
      f3 := ?_ }
  · -- subadditivity of arrival times
    intro i j
    by_cases hi : i = 0
    · subst hi; simp [wZ]
    by_cases hj : j = 0
    · subst hj; simp [wZ]
    by_cases hij : i + j = 0
    · rw [hij]; simp only [wZ, if_true]; exact add_nonneg (wpos i) (wpos j)
    simp only [wZ, hi, hj, hij, if_false, map_add]
    rw [← add_div]
    exact div_le_div_of_nonneg_right (rows_a2 CT _ _) hd.le
  · intro z hz'
    rw [uZ_eq C, div_le_one hd]
    exact half_le hd.le _
  · intro z hz'
    rw [memZ] at hz'
    rw [uZ_eq C]
    have hb := (rows_b C (e.symm z)).2 hz'
    unfold bv wZ
    split_ifs with h0
    · have := le_birth C (H := H) (e.symm z)
      have h2 := div_le_div_of_nonneg_right (show 2 * a + a ≤ 2 * half Ω a d H (e.symm z) by linarith) hd.le
      simp only [add_div, mul_div_assoc] at h2
      linarith
    · have hlt : birth Ω d H (e.symm z) < d := by linarith [C.ha, (rows_b C (e.symm z)).1]
      rw [birth_eq_of_lt C hdT _ hlt]
      have h2 := div_le_div_of_nonneg_right (show 2 * birth Ω d H (e.symm z) + a ≤
        2 * half Ω a d H (e.symm z) by linarith) hd.le
      simp only [add_div, mul_div_assoc] at h2
      linarith
  · intro z hz' z' hz''
    rw [memZ] at hz' hz''
    rw [uZ_eq C, uZ_eq C]
    by_cases h0 : e (ν : Q ⧸ H) - z - z' = 0
    · exfalso
      apply threeword C hσH hd3 (e.symm z) (e.symm z') 0 hz' hz''
        ⟨0, by simp [mem_lab], 0, C.adm.origin, hd.le⟩
      have h1 : e (ν : Q ⧸ H) = z + z' := by rw [sub_sub, sub_eq_zero] at h0; exact h0
      rw [add_zero, ← map_add, ← h1, AddEquiv.symm_apply_apply]
    · simp only [wZ, h0, if_false]
      have := uz_row C hσH hz' hz'' (y := e.symm (e (ν : Q ⧸ H) - z - z')) (by simp)
      have h2 := div_le_div_of_nonneg_right this hd.le
      simp only [add_div] at h2
      linarith
  · intro z hz' j hj hzj
    rw [memZ] at hz'
    rw [memA] at hj
    rw [uZ_eq C]
    unfold bv
    split_ifs with h0
    · subst h0; exact absurd (by simpa using (memZ z).2 hz') hzj
    · simp only [wZ, h0, if_false]
      have hf := rows_f C (e.symm z) (e.symm j) hz' (by rw [← map_add, ← memZ]; exact hzj)
      have hm := birth_mono (Ω := Ω) (H := H) hd.le hdT (e.symm j)
      have h2 := div_le_div_of_nonneg_right (show d ≤ half Ω a d H (e.symm z) +
        birth Ω (1 + a) H (e.symm j) by linarith) hd.le
      simp only [add_div, div_self hd.ne'] at h2
      linarith
  · intro i _ h0
    simp only [wZ, h0, if_false]
    exact div_le_div_of_nonneg_right (le_birth CT _) hd.le
  · intro i hi h0
    rw [memA] at hi
    simp only [wZ, h0, if_false]
    rw [le_div_iff₀ hd, one_mul]
    exact birthT_ge_of_not_active C hdT hi
  · intro i hi
    rw [memA] at hi
    have hb := bv_le C hdT hz hi
    have h3 := (rows_a3 C (e.symm i)).2
    unfold fZ
    have : phi Ω d H (e.symm i) / d + birth Ω d H (e.symm i) / d ≤ 1 := by
      rw [← add_div, div_le_one hd]; linarith
    linarith
  · intro i hi
    rw [memA] at hi
    have hb := bv_le C hdT hz hi
    have hc := rows_c C (e.symm i)
    have hu : (if i ∈ halfZ Ω a d H e then uZ Ω a d H e i else 1) = half Ω a d H (e.symm i) / d := by
      split_ifs with h
      · exact uZ_eq C i
      · rw [memZ] at h; rw [half_eq_of_not C h, div_self hd.ne']
    rw [hu]
    unfold fZ
    have : 4 * (phi Ω d H (e.symm i) / d) + 2 * (birth Ω d H (e.symm i) / d) +
        2 * (half Ω a d H (e.symm i) / d) ≤ 4 + a / d := by
      have e1 : 4 * (phi Ω d H (e.symm i) / d) + 2 * (birth Ω d H (e.symm i) / d) +
          2 * (half Ω a d H (e.symm i) / d) =
          (2 * (2 * phi Ω d H (e.symm i) + birth Ω d H (e.symm i) + half Ω a d H (e.symm i))) / d := by
        ring
      have e2 : 4 + a / d = (2 * (2 * d + a / 2)) / d := by field_simp; ring
      rw [e1, e2]
      exact div_le_div_of_nonneg_right (by linarith) hd.le
    linarith
  · intro i hi j hj z hz' l hlen hl hsum
    rw [memA] at hi hj
    rw [memZ] at hz'
    have hlA : ∀ y ∈ l.map e.symm, Active Ω d H y := by
      intro y hy
      obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hy
      exact (memA b).1 (hl b hb)
    have hsum' : e.symm i + e.symm j + e.symm z + (l.map e.symm).sum = (ν : Q ⧸ H) := by
      have := congrArg e.symm hsum
      simp only [map_add, AddEquiv.symm_apply_apply] at this
      rw [← this, map_list_sum]
    have hkd' : (k : ℝ) * d ≤ 1 := hkd
    -- `i`, `j` are not half-full, by the avoidance row
    have hi' : ¬ HalfFull Ω a d H (e.symm i) := fun h =>
      avoid_row C hσH hkd' hz' h (e.symm j :: l.map e.symm)
        (by
          intro y hy
          rcases List.mem_cons.1 hy with rfl | hy
          · exact hj
          · exact hlA y hy)
        (by simp; omega) (by rw [← hsum']; simp; abel)
    have hj' : ¬ HalfFull Ω a d H (e.symm j) := fun h =>
      avoid_row C hσH hkd' hz' h (e.symm i :: l.map e.symm)
        (by
          intro y hy
          rcases List.mem_cons.1 hy with rfl | hy
          · exact hi
          · exact hlA y hy)
        (by simp; omega) (by rw [← hsum']; simp; abel)
    have := f3_row C hσH hk3 hkd' hz' hi hj hi' hj' (l.map e.symm) hlA (by simp; omega) hsum'
    unfold fZ
    have h2 := div_le_div_of_nonneg_right this hd.le
    simp only [add_div, mul_div_assoc, div_self hd.ne'] at h2
    linarith

theorem zero_mem_actZ (C : Clock Ω ν σ a d) : (0 : ZMod n) ∈ actZ Ω d H e := by
  have hd : 0 ≤ d := C.ha.le.trans C.had
  simp only [actZ, Finset.mem_filter, Finset.mem_univ, true_and, map_zero]
  exact ⟨0, by simp [mem_lab], 0, C.adm.origin, hd⟩

theorem halfZ_sub (C : Clock Ω ν σ a d) : halfZ Ω a d H e ⊆ actZ Ω d H e := by
  intro i hi
  simp only [halfZ, actZ, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
  exact hi.active C

theorem avoidZ (C : Clock Ω ν σ a d) (hσH : σ ∈ H) {k : ℕ} (hk : (k : ℝ) * d ≤ 1) :
    ∀ z ∈ halfZ Ω a d H e, ∀ z' ∈ halfZ Ω a d H e, ∀ l : List (ZMod n), l.length + 2 = k →
      (∀ b ∈ l, b ∈ actZ Ω d H e) → z + z' + l.sum ≠ e (ν : Q ⧸ H) := by
  intro z hz' z' hz'' l hlen hl hsum
  simp only [halfZ, Finset.mem_filter, Finset.mem_univ, true_and] at hz' hz''
  apply avoid_row C hσH hk hz' hz'' (l.map e.symm)
    (by
      intro y hy
      obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hy
      simpa [actZ] using hl b hb)
    (by simp; omega)
  have := congrArg e.symm hsum
  simp only [map_add, AddEquiv.symm_apply_apply] at this
  rw [← this, map_list_sum]

/-- `Σ_{i∈A} f_i = I·F(d)/d` -/
theorem sum_fZ (C : Clock Ω ν σ a d) :
    ∑ i ∈ actZ Ω d H e, fZ Ω d H e i = H.index * prefixMass Ω d / d := by
  have hsplit : ∑ i ∈ actZ Ω d H e, fZ Ω d H e i = ∑ i, fZ Ω d H e i := by
    apply Finset.sum_subset (Finset.subset_univ _)
    intro i _ hi
    simp only [actZ, Finset.mem_filter, Finset.mem_univ, true_and] at hi
    simp [fZ, phi_zero_of_not_active hi]
  rw [hsplit]
  unfold fZ phi
  rw [← Finset.sum_div, ← Finset.mul_sum, ← sum_sc_eq H d]
  congr 2
  exact Fintype.sum_equiv e.symm.toEquiv _ _ (fun _ => rfl)

end OnZMod

end Shortcut.W8LOW.Low

#print axioms Shortcut.W8LOW.Low.hyp_rows
#print axioms Shortcut.W8LOW.Low.sum_fZ
