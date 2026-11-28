import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_58367.Helpers

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [1, 3]⟩, ⟨GateOp.or, [0, 6]⟩, ⟨GateOp.and, [1, 3]⟩, ⟨GateOp.and, [2, 6]⟩, ⟨GateOp.or, [2, 7]⟩, ⟨GateOp.and, [4, 10]⟩, ⟨GateOp.or, [4, 10]⟩, ⟨GateOp.or, [8, 9]⟩, ⟨GateOp.or, [11, 13]⟩, ⟨GateOp.not, [14]⟩, ⟨GateOp.and, [12, 15]⟩], 16⟩

end PEqualNP.Outside.L_meta_58367.Helpers

theorem PEqualNP.Outside.L_meta_58367 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 13 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (815941807 : ℕ).testBit (6 * min i.val j.val + max i.val j.val)) := by
  refine ⟨PEqualNP.Outside.L_meta_58367.Helpers.witness, ?_, by decide, by decide +kernel⟩
  simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_58367.Helpers.witness]
