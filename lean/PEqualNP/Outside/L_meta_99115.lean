import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_99115_aux

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def circ : Circuit :=
  Circuit.mk [Gate.mk .and [0, 5], Gate.mk .and [2, 4], Gate.mk .and [1, 4], Gate.mk .or [6, 8], Gate.mk .or [7, 9], Gate.mk .and [3, 5], Gate.mk .and [0, 1], Gate.mk .or [10, 12], Gate.mk .or [11, 13], Gate.mk .and [4, 5], Gate.mk .or [14, 15], Gate.mk .not [16]] 17

end PEqualNP.Outside.L_meta_99115_aux

theorem PEqualNP.Outside.L_meta_99115 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 14 ∧ (∀ (k : ℕ) (g : PEqualNP.CircuitLowerBounds.Gate), C.gates[k]? = some g → ∀ a ∈ g.inputs, a < 6 + k) ∧ ∃ i j : ℕ, i < 6 + C.size ∧ j < 6 + C.size ∧ (∀ x : Fin 6 → Bool, (C.wires (List.ofFn x)).getD i false = (365122778999 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) ∧ (∀ x : Fin 6 → Bool, (C.wires (List.ofFn x)).getD j false = (18446462233610061960 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x))) := by
  refine ⟨PEqualNP.Outside.L_meta_99115_aux.circ, ?_, by decide, ?_, 17, 14, by decide, by decide, ?_, ?_⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_99115_aux.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · intro k g hk a ha
    have hk' : k < 12 := by
      by_contra h
      rw [List.getElem?_eq_none (by simp [PEqualNP.Outside.L_meta_99115_aux.circ]; omega)] at hk
      cases hk
    interval_cases k <;> simp [PEqualNP.Outside.L_meta_99115_aux.circ] at hk <;> subst hk <;> simp at ha <;> omega
  · decide +kernel
  · decide +kernel
