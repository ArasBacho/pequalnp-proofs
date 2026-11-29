import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_76328

open PEqualNP.CircuitLowerBounds

def circ : Circuit :=
  ⟨[⟨GateOp.or, [0, 3]⟩,
    ⟨GateOp.or, [12, 5]⟩,
    ⟨GateOp.or, [6, 9]⟩,
    ⟨GateOp.and, [13, 14]⟩,
    ⟨GateOp.or, [1, 4]⟩,
    ⟨GateOp.or, [16, 5]⟩,
    ⟨GateOp.and, [17, 7]⟩,
    ⟨GateOp.or, [0, 1]⟩,
    ⟨GateOp.or, [10, 11]⟩,
    ⟨GateOp.and, [19, 20]⟩,
    ⟨GateOp.or, [0, 2]⟩,
    ⟨GateOp.or, [9, 11]⟩,
    ⟨GateOp.and, [22, 23]⟩,
    ⟨GateOp.and, [3, 8]⟩,
    ⟨GateOp.or, [15, 18]⟩,
    ⟨GateOp.or, [21, 24]⟩,
    ⟨GateOp.or, [26, 27]⟩,
    ⟨GateOp.or, [28, 25]⟩], 29⟩

end PEqualNP.Outside.L_meta_76328

open PEqualNP.Outside.L_meta_76328 in
theorem PEqualNP.Outside.L_meta_76328 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 19 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 11848289465 (6 * i.val + j.val)) C) := by
  refine ⟨circ, ?_, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.Monotone2, circ]
  · decide
  · decide
