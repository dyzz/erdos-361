module
-- W8EX port: verbatim copy of `CoreJia.DenseInitialPayment` (port436), module/namespace renamed (tools/port.py).
public import Shortcut.W8EX.Port.DenseInitialNumerics
public import Shortcut.W8EX.Port.DenseInitialBands
public import Shortcut.W8EX.Port.DenseFixedLow

@[expose] public section

namespace CoreJia
end CoreJia

@[expose] public section


/-! Payment for the entire initial dense window, on the original model,
at every original prime layer count and with the original ordinary supremum. -/
noncomputable section
open Set
namespace Shortcut.W8EX.CoreJia.DenseInitialPayment
open _root_.CoreJia
open Model Erdos361.Final Erdos361.W0Contract Erdos361.W0Foundations
open DenseFixedLow DenseInitialNumerics DenseInitialBands

variable {q ℓ : ℕ} [NeZero q]

theorem paid_initial (X : Model q ℓ) (hwindow : X.d ≤ 1/5)
    (hdense : X.d/2 ≤ X.bottomMass)
    (hconductor : ∀ g, Ici (2*(X.d-X.bottomMass)) ⊆ X.layers 0 g) : X.Paid := by
  have hm : 0 < ℓ-1 := by have := X.large; omega
  have hℓ : (0 : ℝ) < ℓ := by exact_mod_cast (show 0 < ℓ by have := X.large; omega)
  have hcast : ((ℓ-1 : ℕ) : ℝ)+1=(ℓ : ℝ) := by
    exact_mod_cast (show ℓ-1+1=ℓ by omega)
  have hend := half_endpoint_envelope hm X.positive.le (show X.d<1 by linarith)
  change halfEndpoint (ℓ-1) X.d ≤
    max (frameTriangle (ℓ-1) X.d)
      ((((ℓ-1 : ℕ) : ℝ)+1)*X.d^2/(2*(1-X.d))) at hend
  have hpaid : max (frameTriangle (ℓ-1) X.d) (halfEndpoint (ℓ-1) X.d) ≤
      (ℓ : ℝ)*X.bound := by
    have hp : frameTriangle (ℓ-1) X.d ≤ (ℓ : ℝ)*X.bound := by
      rw [← stair_numerator (show 2≤ℓ by have := X.large; omega) X.positive.le]
      exact mul_le_mul_of_nonneg_left (le_max_left _ _) hℓ.le
    apply max_le hp
    apply hend.trans
    apply max_le hp
    rw [hcast]
    have hu := ordinary_lower_initial X.eta X.positive hwindow
    have hb : X.d^2/(2*(1-X.d)) ≤ X.bound :=
      hu.trans (le_max_right _ _)
    simpa only [mul_div_assoc] using mul_le_mul_of_nonneg_left hb hℓ.le
  have hh := (score_birth_endpoints X hdense hconductor).trans hpaid
  change X.score X.d ≤ X.bound
  nlinarith only [hh,hℓ]

end Shortcut.W8EX.CoreJia.DenseInitialPayment

