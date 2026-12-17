module
public import Erdos361.Paper.Window.Rows

@[expose] public section


/-!
# §5: the averaged window inequality (Z2)

The paper arranges `p` groups of `N - 1` items and one marker at random.  Here the groups are added
one at a time: `average_add` says that `f i + g k ≤ h (i + k)` implies the same inequality between
the means over `0..m`, `0..M`, `0..m+M`; it is proved by removing the last item.
-/

set_option autoImplicit false
noncomputable section
open Finset
namespace Erdos361.Paper.Window

/-- Means over initial segments are superadditive. -/
private theorem average_add : ∀ (s m M : ℕ), m + M = s → ∀ f g h : ℕ → ℝ,
    (∀ i k, i ≤ m → k ≤ M → f i + g k ≤ h (i + k)) →
    ((m : ℝ) + M + 1) * ((∑ i ∈ range (m + 1), f i) / (m + 1) +
      (∑ k ∈ range (M + 1), g k) / (M + 1)) ≤ ∑ j ∈ range (m + M + 1), h j := by
  intro s
  induction s with
  | zero =>
    intro m M hs f g h H
    obtain ⟨rfl, rfl⟩ : m = 0 ∧ M = 0 := by omega
    simpa using H 0 0 le_rfl le_rfl
  | succ s ih =>
    intro m M hs f g h H
    rcases m with _ | m
    · have : ∑ k ∈ range (M + 1), (f 0 + g k) ≤ ∑ k ∈ range (M + 1), h k :=
        sum_le_sum fun k hk => by
          simpa using H 0 k le_rfl (by have := mem_range.mp hk; omega)
      rw [sum_add_distrib, sum_const, card_range, nsmul_eq_mul] at this
      have hM : (M : ℝ) + 1 ≠ 0 := by positivity
      rw [show 0 + M + 1 = M + 1 by omega]
      refine le_trans (le_of_eq ?_) this
      simp only [Nat.cast_zero, zero_add, sum_range_one, div_one]
      push_cast
      field_simp
    rcases M with _ | M
    · have : ∑ i ∈ range (m + 1 + 1), (f i + g 0) ≤ ∑ i ∈ range (m + 1 + 1), h i :=
        sum_le_sum fun i hi => by
          simpa using H i 0 (by have := mem_range.mp hi; omega) le_rfl
      rw [sum_add_distrib, sum_const, card_range, nsmul_eq_mul] at this
      have hm : (m : ℝ) + 1 + 1 ≠ 0 := by positivity
      rw [Nat.add_zero]
      refine le_trans (le_of_eq ?_) this
      simp only [Nat.cast_zero, zero_add, sum_range_one, div_one, add_zero]
      push_cast
      field_simp
    have i1 := ih m (M + 1) (by omega) f g h fun i k hi hk => H i k (by omega) hk
    have i2 := ih (m + 1) M (by omega) f g h fun i k hi hk => H i k hi (by omega)
    have i3 := H (m + 1) (M + 1) le_rfl le_rfl
    rw [show m + 1 + M + 1 = m + (M + 1) + 1 by ring] at i2
    rw [show m + 1 + (M + 1) + 1 = m + (M + 1) + 1 + 1 by ring, sum_range_succ h,
      show m + (M + 1) + 1 = m + 1 + (M + 1) by ring]
    rw [show m + (M + 1) + 1 = m + 1 + (M + 1) by ring] at i1 i2
    have hm : (0 : ℝ) < (m : ℝ) + 1 := by positivity
    have hM : (0 : ℝ) < (M : ℝ) + 1 := by positivity
    have hm' : (0 : ℝ) < (m : ℝ) + 1 + 1 := by positivity
    have hM' : (0 : ℝ) < (M : ℝ) + 1 + 1 := by positivity
    have ef := sum_range_succ f (m + 1)
    have eg := sum_range_succ g (M + 1)
    push_cast at i1 i2 ⊢
    generalize ∑ j ∈ range (m + 1 + (M + 1)), h j = S at *
    generalize ∑ i ∈ range (m + 1), f i = F at *
    generalize ∑ i ∈ range (M + 1), g i = K at *
    generalize ∑ i ∈ range (m + 1 + 1), f i = F' at *
    generalize ∑ i ∈ range (M + 1 + 1), g i = K' at *
    obtain ⟨α, hα⟩ : ∃ α, α = F / ((m : ℝ) + 1) := ⟨_, rfl⟩
    obtain ⟨β, hβ⟩ : ∃ β, β = K / ((M : ℝ) + 1) := ⟨_, rfl⟩
    obtain ⟨α', hα'⟩ : ∃ α, α = F' / ((m : ℝ) + 1 + 1) := ⟨_, rfl⟩
    obtain ⟨β', hβ'⟩ : ∃ β, β = K' / ((M : ℝ) + 1 + 1) := ⟨_, rfl⟩
    rw [← hα, ← hβ'] at i1
    rw [← hα', ← hβ] at i2
    rw [← hα', ← hβ']
    rw [eq_div_iff (by positivity)] at hα hβ hα' hβ'
    have hn : (0 : ℝ) < (m : ℝ) + 1 + (M + 1) := by positivity
    have j1 := mul_le_mul_of_nonneg_left i1 hm.le
    have j2 := mul_le_mul_of_nonneg_left i2 hM.le
    have j3 : ((m : ℝ) + 1 + (M + 1)) * ((m + 1) * (α + β') + (M + 1) * (α' + β)) ≤
        ((m : ℝ) + 1 + (M + 1)) * S := by linarith
    have j4 := le_of_mul_le_mul_left j3 hn
    linarith

variable {L a : ℝ} {G : ℝ → ℝ} {T : Set ℝ}

private theorem average_mul (h : Win L a G T) {y : ℝ} (hy : 0 ≤ y) :
    ∀ p : ℕ, p * y ≤ L → p * (G y - G (y - a)) ≤ G (p * y) - G (p * y - a) := by
  intro p
  induction p with
  | zero =>
    intro _
    simpa using h.mono (by linarith [h.a_pos] : (0 : ℝ) - a ≤ 0)
  | succ p ih =>
    intro hp
    push_cast at hp ⊢
    have i1 := ih (by linarith)
    have i2 := h.win_a (x := p * y) (y := y) (by positivity) hy (by linarith [h.a_pos])
    rw [show ((p : ℝ) + 1) * y = p * y + y by ring]
    linarith

/-- The windows of `p` groups, with the last one replaced by its lower bound. -/
private def averageH (a : ℝ) (G : ℝ → ℝ) (x : ℝ) (M p j : ℕ) : ℝ :=
  if j < p * M then G (p * x - j * a) - G (p * x - j * a - a)
  else p * (G (x - M * a) - G (x - M * a - a))

private theorem average_groups (h : Win L a G T) {x : ℝ} {M : ℕ} (hx : M * a ≤ x) :
    ∀ p : ℕ, p * x ≤ L →
      ((p : ℝ) * M + 1) * (p * ((∑ k ∈ range (M + 1), (G (x - k * a) - G (x - k * a - a))) /
        (M + 1))) ≤ ∑ j ∈ range (p * M + 1), averageH a G x M p j := by
  have ha := h.a_pos
  have hx0 : 0 ≤ x := le_trans (by positivity) hx
  intro p
  induction p with
  | zero => intro _; simp [averageH]
  | succ p ih =>
    intro hp
    push_cast at hp
    have hp' : (p : ℝ) * x ≤ L := by linarith
    have key := average_add _ (p * M) M rfl (averageH a G x M p)
      (fun k => G (x - k * a) - G (x - k * a - a)) (averageH a G x M (p + 1)) (by
        intro i k hi hk
        have hk' : (k : ℝ) * a ≤ M * a := by gcongr
        have hk0 : 0 ≤ (k : ℝ) * a := by positivity
        have e : (p + 1) * M = p * M + M := by ring
        unfold averageH
        by_cases hi' : i < p * M
        · rw [ite_eq_left hi', ite_eq_left (by omega)]
          have q1 : (i : ℝ) * a ≤ p * M * a := by
            have : (i : ℝ) ≤ p * M := by exact_mod_cast hi
            gcongr
          have q2 : (p : ℝ) * (M * a) ≤ p * x := by gcongr
          have q3 : 0 ≤ (i : ℝ) * a := by positivity
          have := h.win_a (x := p * x - i * a) (y := x - k * a) (by linarith) (by linarith)
            (by linarith)
          push_cast
          rw [show ((p : ℝ) + 1) * x - (i + k) * a = p * x - i * a + (x - k * a) by ring]
          exact this
        obtain rfl : i = p * M := by omega
        rw [ite_eq_right hi']
        by_cases hk1 : k < M
        · rw [ite_eq_left (by omega)]
          have q2 : (p : ℝ) * (M * a) ≤ p * x := by gcongr
          have q3 : 0 ≤ (p : ℝ) * (M * a) := by positivity
          have i1 := average_mul h (y := x - M * a) (by linarith) p (by linarith)
          have i2 := h.win_a (x := p * (x - M * a)) (y := x - k * a) (by linarith) (by linarith)
            (by linarith)
          push_cast
          rw [show ((p : ℝ) + 1) * x - (p * M + k) * a = p * (x - M * a) + (x - k * a) by ring]
          linarith
        · obtain rfl : k = M := by omega
          rw [ite_eq_right (by omega)]
          push_cast
          linarith)
    rw [show (p + 1) * M + 1 = p * M + M + 1 by ring]
    refine le_trans ?_ key
    have i1 := ih hp'
    have hq : (0 : ℝ) < (p : ℝ) * M + 1 := by positivity
    rw [← le_div_iff₀' hq] at i1
    push_cast
    generalize (∑ k ∈ range (M + 1), (G (x - k * a) - G (x - k * a - a))) / ((M : ℝ) + 1) = β at *
    rw [show ((p : ℝ) + 1) * M + 1 = p * M + M + 1 by ring,
      show ((p : ℝ) + 1) * β = p * β + β by ring]
    gcongr

private theorem average_tele (G : ℝ → ℝ) (a y : ℝ) (n : ℕ) :
    ∑ j ∈ range n, (G (y - j * a) - G (y - j * a - a)) = G y - G (y - n * a) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, ih, show y - ((n + 1 : ℕ) : ℝ) * a = y - n * a - a by push_cast; ring]
    ring

/-- **(Z2)** -/
theorem Win.z2 (h : Win L a G T) : Z2 L a G := by
  intro N p x u hN hp h1 h2 hL hu hu2
  obtain ⟨M, rfl⟩ : ∃ M, N = M + 1 := ⟨N - 1, by omega⟩
  have ha := h.a_pos
  push_cast at h1 h2 hu2 ⊢
  have key := average_groups h (x := x) (M := M) (by linarith) p hL
  rw [average_tele, sum_range_succ, sum_congr rfl (fun j hj => by
    rw [averageH, ite_eq_left (mem_range.mp hj)]), average_tele, averageH, ite_eq_right (lt_irrefl _)] at key
  push_cast at key
  rw [h.low (by linarith : x - (M + 1) * a ≤ a), h.low (by linarith : x - M * a - a ≤ a),
    show (p : ℝ) * x - p * M * a = p * (x - M * a) by ring] at key
  have d := h.dilate (x := u) (y := x - M * a) (by linarith) p 0
  simp only [Nat.cast_zero, zero_mul, add_zero] at d
  have hM : (M : ℝ) + 1 ≠ 0 := by positivity
  have e : (p : ℝ) * (p - (p - 1) / (M + 1)) * G x =
      (p * M + 1) * (p * ((G x - 0) / (M + 1))) := by
    field_simp
    ring
  rw [e]
  linarith

end Erdos361.Paper.Window
end
