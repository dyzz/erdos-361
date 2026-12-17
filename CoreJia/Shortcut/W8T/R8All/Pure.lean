module
public import Shortcut.W8T.R8All.Defs

@[expose] public section


/-! The table `pureTab` equals `pure k` for `3 ≤ k ≤ 30` (so `pureT k = some (pure k)` there). -/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace Shortcut.W8T.R8All

theorem pureTab_ok : (pureTab.all fun e => pure e.1 == e.2) = true ∧ pureTab.map Prod.fst = List.range' 3 28 := by
  constructor <;> decide +kernel

theorem pureT_eq {k : ℕ} {PD : ℚ × ℚ} (h : pureT k = some PD) : PD = pure k ∧ 3 ≤ k ∧ k ≤ 30 := by
  unfold pureT at h
  obtain ⟨e, he, rfl⟩ := Option.map_eq_some_iff.1 h
  have hmem := List.mem_of_find?_eq_some he
  have hk := List.find?_some he
  simp only [beq_iff_eq] at hk
  have h1 := pureTab_ok.1
  rw [List.all_eq_true] at h1
  have := h1 e hmem
  simp only [beq_iff_eq] at this
  have hr : e.1 ∈ List.range' 3 28 := by rw [← pureTab_ok.2]; exact List.mem_map_of_mem hmem
  rw [List.mem_range'_1] at hr
  exact ⟨this.symm.trans (by rw [hk]), by omega, by omega⟩

end Shortcut.W8T.R8All
