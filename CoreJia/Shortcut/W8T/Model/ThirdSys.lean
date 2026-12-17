module
public import Shortcut.W8T.R8All.Main
public import Shortcut.W8T.R8All.Tail
public import Shortcut.W8T.R8All.Pure

@[expose] public section


/-!
# The strip system of Proposition `prop:cj-third-large` (8.188), `ℓ > 7`

`TS n δ w`: the facts about the windows `w_j` (`j < n`, `U = n + δ`) used by the finite part and the tail of the
proof, with legality stated at the true `U`. `QD` is the quotient obtained from a legal word of window sum `> 1`.
-/

set_option autoImplicit false

noncomputable section
open Finset

namespace Shortcut.W8T.Model
open Shortcut.W8T.R8All

/-- `h_* = 220/67` -/
def hst : ℝ := 220 / 67

/-- the quotient of a legal word `W` with window sum `> 1`: index `m`, supports `r j` (number of classes) -/
structure QD (n : ℕ) (δ : ℝ) (w : ℕ → ℝ) (W : List ℕ) (m : ℕ) (r : ℕ → ℕ) : Prop where
  m24 : 24 ≤ m
  np : ¬ m.Prime
  n420 : ¬ m ∣ 420
  sum : (W.map r).sum + 2 + (if evenWord W then Nat.gcd m 2 else 0) ≤ m + W.length
  pos : ∀ j, j < n → 1 ≤ r j
  wr : ∀ j, j < n → w j ≤ (r j : ℝ) / m
  rk : ∀ j, j < n → ∀ V : ℝ, 2 ≤ V → n + δ - j ≤ V →
    2 / V * ∑ i ∈ Ico j n, w i - (1 - 2 / V) / 24 ≤ (r j : ℝ) / m
  last : ∀ j, j + 1 = n → w j ≤ (r j : ℝ) / m * δ
  r0 : ∀ V : ℝ, n + δ ≤ V → 24 / 67 - (1 - 2 / V) / 24 < (r 0 : ℝ) / m

/-- the strip system (`p = 12/67`, `U = n + δ`) -/
structure TS (n : ℕ) (δ : ℝ) (w : ℕ → ℝ) : Prop where
  n2 : 2 ≤ n
  d0 : 0 ≤ δ
  d1 : δ < 1
  w0 : ∀ j, 0 ≤ w j
  w1 : ∀ j, w j ≤ 1
  mono : ∀ j, 0 < j → j < n → w j ≤ w (j - 1)
  capP : ∀ j k PD, j < n → pureT k = some PD → (k = 3 ∨ (k - hst) * (n + δ) - 1 ≤ k * j) → w j ≤ (PD.1 : ℝ)
  capD : ∀ j k PD, j + 1 = n → pureT k = some PD → (k = 3 ∨ (k - hst) * (n + δ) - 1 ≤ k * j) →
    w j ≤ (PD.2 : ℝ) * δ
  trunc : ∀ j k l PD PD', j < n → pureT k = some PD → pureT l = some PD' → k < l →
    (k = 3 ∨ (k - hst) * (n + δ) - 1 ≤ k * j) →
    w j ≤ (PD'.1 : ℝ) + (PD.2 : ℝ) * max 0 ((1 - hst / l) * (n + δ) - j - 1 / l)
  word : ∀ W : List ℕ, (∀ j ∈ W, j < n) → 4 ≤ W.length → W.length ≤ 9 →
    ((W.length : ℝ) - hst) * (n + δ) - 1 ≤ ((W.sum : ℕ) : ℝ) →
    (W.map w).sum ≤ 1 ∨ ∃ m r, QD n δ w W m r
  big : 12 / 67 * (n + δ) < ∑ j ∈ range n, w j

/-- an even word is a doubled word up to order -/
theorem evenWord_half {W : List ℕ} (h : evenWord W = true) : ∃ L : List ℕ, W.Perm (L ++ L) := by
  unfold evenWord at h
  rw [List.all_eq_true] at h
  obtain ⟨u, hu⟩ := Multiset.exists_smul_of_dvd_count (W : Multiset ℕ) (k := 2) (fun i hi => by
    have := h i (by simpa using hi)
    rw [Multiset.coe_count]
    exact Nat.dvd_of_mod_eq_zero (by simpa using this))
  refine ⟨u.toList, ?_⟩
  rw [← Multiset.coe_eq_coe, hu, ← Multiset.coe_add, Multiset.coe_toList, two_nsmul]

theorem evenWord_double (L : List ℕ) : evenWord (L ++ L) = true := by
  unfold evenWord
  rw [List.all_eq_true]
  intro i _
  simp only [List.count_append, beq_iff_eq]; omega

end Shortcut.W8T.Model
