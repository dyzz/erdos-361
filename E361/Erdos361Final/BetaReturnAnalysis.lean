module
public import W0Lean.QuadraticGrowth

@[expose] public section


/-! Analytic consequences of a common parity return profile. These theorems
prove the analytic part of the 2026-10-05 packet. Realization by the original
closed additive model is proved in BetaReturnRealization. -/
noncomputable section
open MeasureTheory Set
namespace Erdos361.Final.ReturnWindow

def window (f : ℝ → ℝ) (a t : ℝ) : ℝ := f t-f (t-a)





/-- All fields belong to the same two cumulative functions and same root.
In particular EE and the odd-square relation are not independent optimal models. -/
structure Profile (a : ℝ) where
  E : ℝ → ℝ
  O : ℝ → ℝ
  continuousE : Continuous E
  continuousO : Continuous O
  monotoneE : Monotone E
  monotoneO : Monotone O
  lipschitzE : ∀ x y, x≤y → E y-E x≤(y-x)/2
  lipschitzO : ∀ x y, x≤y → O y-O x≤(y-x)/2
  negativeE : ∀ t, t≤0 → E t=0
  negativeO : ∀ t, t≤0 → O t=0
  capacityE : ∀ t, 0≤t → t≤1 → window E a t≤a/2
  evenAdd : ∀ x y, 0≤x → 0≤y → x+y≤1 →
    window E a x+window E a y≤window E a (x+y)
  oddSquare : ∀ t, 0≤t → t≤1/2 → 2*window O a t≤window E a (2*t)
  reflectionE : ∀ t, 0≤t → t≤1 → E (1-t)-E t=1/4-t/2
  earlyE : ∀ t, 0≤t → t≤a → E t≤t/8








end Erdos361.Final.ReturnWindow
