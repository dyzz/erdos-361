module
public import Shortcut.W8LOW.Low.UnirecModel
public import Shortcut.W8LOW.Low.IdxModel
public import Shortcut.W8LOW.Low.FamWord

@[expose] public section


/-!
# `prop:cj-unirec` at model level with the three inputs discharged

`unirec_full`: a model `X` with first clock `(a, ρ)`, `top(X) > 0`, zero time only at the origin, whose primes
`p ∣ q` divide `η`, in the range of a row of `rowsR` (11 rows of `prop:cj-unirec`), is paid, provided the
two hypotheses of the proposition on half-full subgroups hold:
* `hQ0`: every half-full subgroup containing `σ = (ρ,0)` and avoiding `ν = (η,-1)` has index `≥ Q_0`;
* `hE`: at the exceptional indices `24, 25, 27` (rows with `Q_0 = 24`) at most two classes are half-full.
The inputs `IdxHyp` (`Low.idxHyp_of`), `hfam` (`Low.hfam_of_unpaid`) and the normalisation
(`Low.unirec_paid`) are all proved.
-/

set_option autoImplicit false

noncomputable section

namespace Shortcut.W8LOW.Low
open CoreJia Erdos361.Final Erdos361.W0Contract Shortcut.W8LOW.P8

variable {q ℓ : ℕ} [NeZero q] [NeZero ℓ]

theorem floorN_eq {x : ℚ} {n : ℕ} (h1 : (n : ℚ) ≤ x) (h2 : x < n + 1) : floorN x = n := by
  unfold floorN
  exact (Nat.floor_eq_iff (le_trans (Nat.cast_nonneg _) h1)).mpr ⟨h1, h2⟩

/-- the `⌊H⌋` facts of each row -/
theorem row_floorN (X : Model q ℓ) {x : (ℕ × ℚ × ℚ × ℕ) × (ℚ × ℚ) × (ℕ × ℕ)} (hx : x ∈ rowsR)
    (hd2 : X.d ≤ (x.2.1.2 : ℝ)) : 3 ≤ floorN x.1.2.1 ∧ (floorN x.1.2.1 : ℝ) * X.d ≤ 1 := by
  simp only [rowsR, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp only at hd2 ⊢ <;> push_cast at hd2
  · rw [floorN_eq (n := 3) (by norm_num) (by norm_num)]; exact ⟨le_rfl, by push_cast; linarith⟩
  · rw [floorN_eq (n := 3) (by norm_num) (by norm_num)]; exact ⟨le_rfl, by push_cast; linarith⟩
  · rw [floorN_eq (n := 3) (by norm_num) (by norm_num)]; exact ⟨le_rfl, by push_cast; linarith⟩
  · rw [floorN_eq (n := 4) (by norm_num) (by norm_num)]; exact ⟨by norm_num, by push_cast; linarith⟩
  · rw [floorN_eq (n := 4) (by norm_num) (by norm_num)]; exact ⟨by norm_num, by push_cast; linarith⟩
  · rw [floorN_eq (n := 4) (by norm_num) (by norm_num)]; exact ⟨by norm_num, by push_cast; linarith⟩
  · rw [floorN_eq (n := 4) (by norm_num) (by norm_num)]; exact ⟨by norm_num, by push_cast; linarith⟩
  · rw [floorN_eq (n := 4) (by norm_num) (by norm_num)]; exact ⟨by norm_num, by push_cast; linarith⟩
  · rw [floorN_eq (n := 5) (by norm_num) (by norm_num)]; exact ⟨by norm_num, by push_cast; linarith⟩
  · rw [floorN_eq (n := 6) (by norm_num) (by norm_num)]; exact ⟨by norm_num, by push_cast; linarith⟩
  · rw [floorN_eq (n := 7) (by norm_num) (by norm_num)]; exact ⟨by norm_num, by push_cast; linarith⟩

/-- the `L` column of each row is `≥ 7` and `≤ ℓ` -/
theorem row_L (X : Model q ℓ) {x : (ℕ × ℚ × ℚ × ℕ) × (ℚ × ℚ) × (ℕ × ℕ)} (hx : x ∈ rowsR)
    (hl1 : x.2.2.1 ≤ ℓ) : 7 ≤ x.1.2.2.2 ∧ x.1.2.2.2 ≤ ℓ := by
  have hp := X.prime
  have h8 : 8 ≤ ℓ → 11 ≤ ℓ := fun h => by
    by_contra hc
    interval_cases ℓ <;> norm_num at hp
  simp only [rowsR, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp only at hl1 ⊢ <;> omega

theorem row_d3 {x : (ℕ × ℚ × ℚ × ℕ) × (ℚ × ℚ) × (ℕ × ℕ)} (hx : x ∈ rowsR) : (x.2.1.2 : ℝ) ≤ 1 / 3 := by
  simp only [rowsR, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num

open scoped Classical in
/-- **prop:cj-unirec (model level, unconditional except for the proposition's own hypotheses `hQ0`, `hE`)** -/
theorem unirec_full (X : Model q ℓ) (hdiv : ∀ p, p.Prime → p ∣ q → p ∣ X.eta.val)
    (hz0 : ∀ i g, (0 : ℝ) ∈ X.layers i g → i = 0 ∧ g = 0)
    {a : ℝ} {ρ : ZMod q} (ha : 0 < a) (had : a ≤ X.d) (hρ : a ∈ X.layers 0 ρ)
    (hleast : ∀ g t, t ∈ X.layers 0 g → 0 < t → a ≤ t) (htop : 0 < X.topMass)
    {x : (ℕ × ℚ × ℚ × ℕ) × (ℚ × ℚ) × (ℕ × ℕ)} (hx : x ∈ rowsR)
    (hd1 : (x.2.1.1 : ℝ) ≤ X.d) (hd2 : X.d ≤ (x.2.1.2 : ℝ)) (hl1 : x.2.2.1 ≤ ℓ)
    (hl2 : x.2.2.2 = 0 ∨ ℓ ≤ x.2.2.2)
    (hQ0 : ∀ H : AddSubgroup (ZMod q × ZMod ℓ), ((ρ, 0) : ZMod q × ZMod ℓ) ∈ H →
      ((X.eta, -1) : ZMod q × ZMod ℓ) ∉ H → ∀ y, HalfFull (lift X) a X.d H y → x.1.1 ≤ H.index)
    (hE : ∀ H : AddSubgroup (ZMod q × ZMod ℓ), ((ρ, 0) : ZMod q × ZMod ℓ) ∈ H →
      ((X.eta, -1) : ZMod q × ZMod ℓ) ∉ H → exception x.1.1 H.index = true →
      (Finset.univ.filter (HalfFull (lift X) a X.d H)).card ≤ 2) :
    X.Paid := by
  by_contra hu
  obtain ⟨hL7, hL⟩ := row_L X hx hl1
  obtain ⟨hh1, hhd⟩ := row_floorN X hx hd2
  have hX := idxHyp_of X hu hdiv ha had hρ htop (hd2.trans (row_d3 hx)) hL hL7 hh1 hhd hQ0 hE
  exact hu (unirec_paid X ha had hρ hleast hdiv hx hd1 hd2 hl1 hl2 hX
    (hfam_of_unpaid X hu hz0 ha had hρ hleast))

end Shortcut.W8LOW.Low

#print axioms Shortcut.W8LOW.Low.unirec_full
