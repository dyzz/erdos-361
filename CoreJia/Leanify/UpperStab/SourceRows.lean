module
public import CoreJiaR7Sparse

@[expose] public section


/-!
# New source rows for the upper window outside `W*` (2026-11-14)

* `whole` — WHOLE: one actual safe point at time `t ≤ d - V₀ + ε` makes the original source `M`
  an ordinary source on `G` avoiding the moving target `(1 - t, η - g)`. B5 on `G` (cyclic, order
  prime to 6), scaling and reflection give the three-way bound
  `e ≤ max(d/3, 3d/4 - 3/20 - 3V₀/20, 11d/10 - 3/10 - 3V₀/10)`.
  This sharpens `Leanify.R7Large.ehole` (the case `V₀ = 0`, `W*` only).
* `cut_strong` — CUT with the `V_r` term on the whole window, under the explicit time guard
  `(k - 1/2) d ≥ 1` (the `W*` version is `CoreJiaR7Counted.cut_row`).
-/

set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section
open Set MeasureTheory
open Erdos361.W0Contract

namespace Leanify.UpperStab
open CoreJiaR7Counted

variable {G H : Type*} [AddCommGroup G] [Fintype G] [AddCommGroup H] [Fintype H]
variable {π : G →+ H} {M : G → Set ℝ} {η : G} {d : ℝ}

/-- The three branches of WHOLE as a function of `(d, v)`. -/
def wholeBound (d v : ℝ) : ℝ :=
  max (d / 3) (max (3 * d / 4 - 3 / 20 - 3 * v / 20) (11 * d / 10 - 3 / 10 - 3 * v / 10))

/-- **WHOLE** (source form). -/
theorem whole (hM : CoreJiaR7.RelSource M) (B5G : B5Cap G) (hd0 : 0 < d) (hd2 : d < 1 / 2)
    (hV : 0 < V π M η d 0) : prefixMass M d ≤ wholeBound d (V π M η d 0) := by
  apply le_of_forall_pos_le_add
  intro ε hε
  obtain ⟨h0, t, ht, ht0, htd, htV⟩ :=
    near_bottom (X := layer π (CoreJiaR7.safe M η) 0) hV hd0.le hε
  have htV' : t ≤ d - V π M η d 0 + ε := htV
  obtain ⟨g0, _, htg⟩ := (mem_layer_zero_iff π (CoreJiaR7.safe M η) h0 t).mp ht
  set τ := 1 - t with hτdef
  have hτ : 0 < τ := by linarith
  have hN : Moving M τ (η - g0) :=
    ⟨hM.nonneg, hM.closed, hM.origin, hM.additive, htg.2⟩
  unfold wholeBound
  rcases le_total d (τ / 2) with hcase | hcase
  · have hb := hN.bound_low B5G hτ hd0 hcase
    have hmax : max (d / 5) (max ((2 * d - τ / 4) / 5) (d - τ / 3)) ≤ d / 3 :=
      max_le (by linarith) (max_le (by linarith) (by linarith))
    exact (hb.trans hmax).trans ((le_max_left _ _).trans (by linarith))
  · have hb := hN.bound_high B5G hτ hcase (by linarith)
    rcases max_cases ((τ - d) / 5) (max ((2 * (τ - d) - τ / 4) / 5) ((τ - d) - τ / 3)) with
      ⟨h1, _⟩ | ⟨h1, _⟩
    · rw [h1] at hb
      have : prefixMass M d ≤ 11 * d / 10 - 3 / 10 - 3 * V π M η d 0 / 10 + ε := by linarith
      exact this.trans (by
        have := le_max_right (d / 3) (max (3 * d / 4 - 3 / 20 - 3 * V π M η d 0 / 20)
          (11 * d / 10 - 3 / 10 - 3 * V π M η d 0 / 10))
        have h2 := le_max_right (3 * d / 4 - 3 / 20 - 3 * V π M η d 0 / 20)
          (11 * d / 10 - 3 / 10 - 3 * V π M η d 0 / 10)
        linarith)
    · rw [h1] at hb
      rcases max_cases ((2 * (τ - d) - τ / 4) / 5) ((τ - d) - τ / 3) with ⟨h2, _⟩ | ⟨h2, _⟩
      · rw [h2] at hb
        have : prefixMass M d ≤ 3 * d / 4 - 3 / 20 - 3 * V π M η d 0 / 20 + ε := by linarith
        exact this.trans (by
          have := le_max_right (d / 3) (max (3 * d / 4 - 3 / 20 - 3 * V π M η d 0 / 20)
            (11 * d / 10 - 3 / 10 - 3 * V π M η d 0 / 10))
          have h3 := le_max_left (3 * d / 4 - 3 / 20 - 3 * V π M η d 0 / 20)
            (11 * d / 10 - 3 / 10 - 3 * V π M η d 0 / 10)
          linarith)
      · rw [h2] at hb
        have : prefixMass M d ≤ d / 3 := by linarith
        exact this.trans ((le_max_left _ _).trans (by linarith))

/-- **WHOLE** (counted form): `Σ_{i<p} L_i ≤ p · wholeBound d V₀`. -/
theorem whole_counted (hπ : Function.Surjective π) (hM : CoreJiaR7.RelSource M) (B5G : B5Cap G)
    (hd0 : 0 < d) (hd2 : d < 1 / 2) (hV : 0 < V π M η d 0) :
    ∑ i ∈ Finset.range (Nat.card π.ker), L π M d i ≤
      (Nat.card π.ker : ℝ) * wholeBound d (V π M η d 0) := by
  have hex := exact π hπ (S := M) (fun g => (hM.closed g).measurableSet) d
  have hE := whole (π := π) (η := η) hM B5G hd0 hd2 hV
  have hK : (0 : ℝ) ≤ Nat.card π.ker := Nat.cast_nonneg _
  unfold L
  rw [hex]
  exact mul_le_mul_of_nonneg_left hE hK

/-- **Strong CUT on the whole window**, time guard `(k - 1/2) d ≥ 1`:
`k L_s + V_r ≤ (k+1) d - 1`. -/
theorem cut_strong (hM : CoreJiaR7.RelSource M) (hp : (Nat.card π.ker).Prime) (B5c : B5Cap H)
    (hd0 : 0 < d) (hd2 : d ≤ 1 / 2) {R : ℕ}
    (V_zero : ∀ r, R < r → V π M η d r = 0) (hRm : R < Nat.card π.ker - 1)
    {r k s : ℕ} (hrR : r ≤ R) (h2r : 2 * r > R) (hk3 : 3 ≤ k) (hk5 : k ≤ 5)
    (hguard : 1 ≤ ((k : ℝ) - 1 / 2) * d)
    (htop : Nat.card π.ker - 1 ≤ r + k * s) (hV : 0 < V π M η d r) :
    (k : ℝ) * L π M d s + V π M η d r ≤ ((k : ℝ) + 1) * d - 1 := by
  have hd0' : 0 ≤ d := hd0.le
  have hk3' : (3 : ℝ) ≤ k := by exact_mod_cast hk3
  have hsb := safeBM (η := η) hM hp hd0' r r
  have hz : V π M η d (min (r + r) (Nat.card π.ker - 1)) = 0 := V_zero _ (by omega)
  have hc := contain (π := π) (M := M) (η := η) (d := d) r
  have hVhalf : 2 * V π M η d r ≤ d := by linarith
  apply le_of_forall_pos_le_add
  intro ε hε
  obtain ⟨h0, t, ht, ht0, htd, htV⟩ := near_bottom hV hd0' hε
  have htV' : t ≤ d - V π M η d r + ε := htV
  set τ := 1 - t with hτdef
  set κ : ℝ := (k : ℝ) - 1 with hκdef
  have hκ : 0 < κ := by linarith
  have hτ : 0 < τ := by linarith
  set c := min d (τ / κ)
  have hc0 : 0 < c := lt_min hd0 (by positivity)
  have hall : ∀ u, 0 < u → u < c → (k : ℝ) * L π M d s ≤ k * d - κ * u := by
    intro u hu0 huc
    have hud : u ≤ d := (huc.trans_le (min_le_left _ _)).le
    have hku : κ * u < τ := by
      have := huc.trans_le (min_le_right _ _)
      rw [lt_div_iff₀ hκ] at this
      linarith
    exact cut_source_bound hM hp B5c hk3 hk5 htop ht hu0 hud hku
  have hlim := limit_le hκ hc0 hall
  rcases min_cases d (τ / κ) with ⟨hcd, _⟩ | ⟨hcd, hlt⟩
  · have : c = d := hcd
    rw [this] at hlim
    nlinarith
  · have : c = τ / κ := hcd
    rw [this] at hlim
    have e : κ * (τ / κ) = τ := by field_simp
    rw [e] at hlim
    linarith

end Leanify.UpperStab
