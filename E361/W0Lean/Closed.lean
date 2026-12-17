module
public import W0Lean.SmallRange
public import W0Lean.CertifiedCorners.C00
public import W0Lean.CertifiedCorners.C01
public import W0Lean.CertifiedCorners.C02
public import W0Lean.CertifiedCorners.C03
public import W0Lean.CertifiedCorners.C04
public import W0Lean.CertifiedCorners.C05
public import W0Lean.CertifiedCorners.C06
public import W0Lean.CertifiedCorners.C07
public import W0Lean.CertifiedCorners.C08
public import W0Lean.CertifiedCorners.C09
public import W0Lean.CertifiedCorners.C10
public import W0Lean.CertifiedCorners.C11
public import W0Lean.CertifiedCorners.C12
public import W0Lean.CertifiedCorners.C13
public import W0Lean.CertifiedCorners.C14
public import W0Lean.CertifiedCorners.C15
public import W0Lean.CertifiedCorners.C16
public import W0Lean.CertifiedCorners.C17
public import W0Lean.CertifiedCorners.C18
public import W0Lean.CertifiedCorners.C19
public import W0Lean.CertifiedCorners.C20
public import W0Lean.CertifiedCorners.C21

@[expose] public section


noncomputable section
open Set
namespace Erdos361.W0Closed
open Erdos361.W0Contract Erdos361.W0SmallRange Erdos361.W0CertifiedCorners
theorem w0 {Q : Type*} [Fintype Q] [AddCommGroup Q] : W0 Q := by
  apply w0_iff_corners.mpr
  intro Ω hΩ
  exact ⟨corner_11_210 hΩ,
    corner_21_380 hΩ,
    corner_10_171 hΩ,
    corner_19_306 hΩ,
    corner_9_136 hΩ,
    corner_17_240 hΩ,
    corner_8_105 hΩ,
    corner_15_182 hΩ,
    corner_7_78 hΩ,
    corner_13_132 hΩ,
    corner_6_55 hΩ,
    corner_11_90 hΩ,
    corner_5_36 hΩ,
    corner_9_56 hΩ,
    corner_4_21 hΩ,
    corner_7_30 hΩ,
    corner_79_280 hΩ,
    corner_921_3080 hΩ,
    corner_67_220 hΩ,
    corner_23_60 hΩ,
    corner_59_140 hΩ,
    corner_37_84 hΩ⟩
#print axioms w0
end Erdos361.W0Closed
