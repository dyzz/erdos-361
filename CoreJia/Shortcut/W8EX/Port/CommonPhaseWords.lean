module
-- W8EX port: verbatim copy of `CoreJia.CommonPhaseWords` (port436), module/namespace renamed (tools/port.py).
public import Shortcut.W8EX.Port.PositiveCompactCompletion
public import Mathlib.Algebra.Order.Floor.Ring

@[expose] public section

namespace CoreJia
end CoreJia

@[expose] public section


/-! One common time phase gives actual safe words.

The inputs are the original capped layer law and an actual bottom ideal.
Every selected point carries an actual layer witness. The target exclusion is
proved for arbitrary mixed and repeated words, before compact completion.
There is no measure, rank-average or ordinary-payment assumption here.
-/
noncomputable section
open Set
open scoped Pointwise
namespace Shortcut.W8EX.CoreJia.CommonPhaseWords
open _root_.CoreJia
open PositiveCompactCompletion

variable {Q : Type*} [AddCommGroup Q]

def graph (A : Q → Set ℝ) : Set (ℝ × Q) := {p | p.1 ∈ A p.2}

/-- The same frequency is used at every time, label and selected grade. -/
def selected (D : ℕ → Q → Set ℝ) (R : ℕ) (α : ℝ) (N : ℤ) : Set (ℝ × Q) :=
  {p | ∃ i : ℕ, i ≤ R ∧ p.1 ∈ D i p.2 ∧
    0 < Int.fract (((N : ℝ) + α) * p.1) ∧
    Int.fract (((N : ℝ) + α) * p.1) < α * (i : ℝ) / R}

/-- A nonempty selected word has an actual capped grade and a positive
unwrapped phase strictly below its total grade budget. -/
def State (D : ℕ → Q → Set ℝ) (R : ℕ) (α : ℝ) (N : ℤ) (p : ℝ × Q) : Prop :=
  ∃ i : ℕ, p.1 ∈ D (min i (R+1)) p.2 ∧
    ∃ (s : ℝ) (k : ℤ), 0 < s ∧ s < α * (i : ℝ) / R ∧
      ((N : ℝ) + α) * p.1 = (k : ℝ) + s

omit [AddCommGroup Q] in
theorem selected_state {D : ℕ → Q → Set ℝ} {R : ℕ} {α : ℝ} {N : ℤ}
    {p : ℝ × Q} (hp : p ∈ selected D R α N) : State D R α N p := by
  obtain ⟨i, hi, hp, hs0, hs⟩ := hp
  refine ⟨i, ?_, Int.fract (((N : ℝ) + α) * p.1),
    Int.floor (((N : ℝ) + α) * p.1), hs0, hs, ?_⟩
  · simpa only [min_eq_left (show i ≤ R+1 by omega)] using hp
  · exact (Int.floor_add_fract _).symm

theorem state_add {D : ℕ → Q → Set ℝ} {R : ℕ} {α : ℝ} {N : ℤ}
    (hadd : ∀ i j, i ≤ R+1 → j ≤ R+1 → ∀ g h s t,
      s ∈ D i g → t ∈ D j h → s+t ∈ D (min (i+j) (R+1)) (g+h))
    {p r : ℝ × Q} (hp : State D R α N p) (hr : State D R α N r) :
    State D R α N (p+r) := by
  obtain ⟨i, hi, s, k, hs0, hs, hsp⟩ := hp
  obtain ⟨j, hj, t, l, ht0, ht, htr⟩ := hr
  have hcap : min (min i (R+1) + min j (R+1)) (R+1) = min (i+j) (R+1) := by
    omega
  refine ⟨i+j, ?_, s+t, k+l, add_pos hs0 ht0, ?_, ?_⟩
  · simpa only [Prod.fst_add, Prod.snd_add, hcap] using
      hadd (min i (R+1)) (min j (R+1)) (Nat.min_le_right _ _) (Nat.min_le_right _ _)
        p.2 r.2 p.1 r.1 hi hj
  · simpa only [Nat.cast_add, mul_add, add_div] using add_lt_add hs ht
  · simp only [Prod.fst_add, Int.cast_add]
    linarith [hsp, htr]

omit [AddCommGroup Q] in
theorem state_not_target {D : ℕ → Q → Set ℝ} {R : ℕ} {α : ℝ} {N : ℤ}
    (hR : 0 < R) (hα : 0 < α) (hα1 : α < 1) (η : Q)
    (hmiss : (1 : ℝ) ∉ D (R+1) η) :
    ¬ State D R α N ((1 : ℝ), η) := by
  rintro ⟨i, hi, s, k, hs0, hs, he⟩
  have hiR : i ≤ R := by
    by_contra hn
    have hm : R+1 ≤ i := by omega
    exact hmiss (by simpa only [min_eq_right hm] using hi)
  have hRr : (0 : ℝ) < R := by exact_mod_cast hR
  have hbudget : α * (i : ℝ) / R ≤ α := by
    apply (div_le_iff₀ hRr).mpr
    have hi' : (i : ℝ) ≤ R := by exact_mod_cast hiR
    nlinarith
  have hsα : s < α := hs.trans_le hbudget
  have hs1 : s < 1 := hsα.trans hα1
  have he' : (N : ℝ) + α = (k : ℝ) + s := by simpa using he
  have hf := congrArg Int.fract he'
  rw [Int.fract_intCast_add, Int.fract_intCast_add,
    Int.fract_eq_self.mpr ⟨hα.le, hα1⟩,
    Int.fract_eq_self.mpr ⟨hs0.le, hs1⟩] at hf
  exact (ne_of_lt hsα) hf.symm

theorem words_bottom {D : ℕ → Q → Set ℝ} {R : ℕ}
    (hzero : (0 : ℝ) ∈ D 0 0)
    (hadd : ∀ i j, i ≤ R + 1 → j ≤ R + 1 → ∀ g h s t,
      s ∈ D i g → t ∈ D j h → s + t ∈ D (min (i + j) (R + 1)) (g + h))
    {K : Set (ℝ × Q)} (hK : K ⊆ graph (D 0)) {n : ℕ} {p : ℝ × Q}
    (hp : p ∈ words K n) : p ∈ graph (D 0) := by
  induction n generalizing p with
  | zero => simpa [graph, show p = 0 from hp] using hzero
  | succ n ih =>
    obtain ⟨u, hu, v, hv, rfl⟩ := hp
    have h := hadd 0 0 (Nat.zero_le _) (Nat.zero_le _)
      u.2 v.2 u.1 v.1 (hK hu) (ih hv)
    simpa [graph] using h

/-- Every actual word belongs to the original bottom and is either zero,
absorbed by the same ideal J, or retains its strict phase budget. -/
theorem words_alternative {D : ℕ → Q → Set ℝ} {R : ℕ} {α : ℝ} {N : ℤ}
    (hzero : (0 : ℝ) ∈ D 0 0)
    (hnest : ∀ i, i ≤ R+1 → ∀ g, D i g ⊆ D 0 g)
    (hadd : ∀ i j, i ≤ R+1 → j ≤ R+1 → ∀ g h s t,
      s ∈ D i g → t ∈ D j h → s+t ∈ D (min (i+j) (R+1)) (g+h))
    {J : Set (ℝ × Q)} (hJ : J ⊆ graph (D 0))
    (hideal : ∀ p ∈ J, ∀ r ∈ graph (D 0), p+r ∈ J)
    {n : ℕ} {p : ℝ × Q} (hp : p ∈ words (J ∪ selected D R α N) n) :
    p = 0 ∨ p ∈ J ∨ State D R α N p := by
  have hsource : J ∪ selected D R α N ⊆ graph (D 0) := by
    intro r hr
    rcases hr with hr | ⟨i, hi, hr, _, _⟩
    · exact hJ hr
    · exact hnest i (by omega) r.2 hr
  induction n generalizing p with
  | zero => exact Or.inl hp
  | succ n ih =>
    obtain ⟨u, hu, v, hv, rfl⟩ := hp
    have hvM := words_bottom hzero hadd hsource hv
    rcases hu with hu | hu
    · exact Or.inr (Or.inl (hideal u hu v hvM))
    · rcases ih hv with hv0 | hvJ | hvS
      · exact Or.inr (Or.inr (by simpa [hv0] using selected_state hu))
      · right; left
        simpa only [add_comm] using hideal v hvJ u (hsource (Or.inr hu))
      · exact Or.inr (Or.inr (state_add hadd (selected_state hu) hvS))

/-- One common phase excludes the original target for every word length;
the source may be Borel and may retain arbitrary real times and labels. -/
theorem all_words_avoid {D : ℕ → Q → Set ℝ} {R : ℕ} {α : ℝ} {N : ℤ}
    (hR : 0 < R) (hα : 0 < α) (hα1 : α < 1)
    (hzero : (0 : ℝ) ∈ D 0 0)
    (hnest : ∀ i, i ≤ R+1 → ∀ g, D i g ⊆ D 0 g)
    (hadd : ∀ i j, i ≤ R+1 → j ≤ R+1 → ∀ g h s t,
      s ∈ D i g → t ∈ D j h → s+t ∈ D (min (i+j) (R+1)) (g+h))
    {J : Set (ℝ × Q)} (hJ : J ⊆ graph (D 0))
    (hideal : ∀ p ∈ J, ∀ r ∈ graph (D 0), p+r ∈ J)
    (η : Q) (hmiss : (1 : ℝ) ∉ D (R+1) η) (hJmiss : ((1 : ℝ),η) ∉ J)
    (n : ℕ) : ((1 : ℝ),η) ∉ words (J ∪ selected D R α N) n := by
  intro hp
  rcases words_alternative hzero hnest hadd hJ hideal hp with hz | hsafe | hphase
  · have := congrArg Prod.fst hz
    norm_num at this
  · exact hJmiss hsafe
  · exact state_not_target hR hα hα1 η hmiss hphase

end Shortcut.W8EX.CoreJia.CommonPhaseWords

