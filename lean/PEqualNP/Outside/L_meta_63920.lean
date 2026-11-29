import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_63920

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [6, 7]⟩, ⟨GateOp.or, [0, 1]⟩, ⟨GateOp.and, [10, 11]⟩, ⟨GateOp.or, [2, 3]⟩, ⟨GateOp.or, [1, 13]⟩, ⟨GateOp.and, [5, 14]⟩, ⟨GateOp.and, [8, 13]⟩, ⟨GateOp.and, [4, 9]⟩, ⟨GateOp.or, [12, 15]⟩, ⟨GateOp.or, [16, 17]⟩, ⟨GateOp.or, [18, 19]⟩], 20⟩

theorem witness_gates : PEqualNP.MetaComplexity.Monotone2 witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

theorem witness_represents : PEqualNP.Represents.Represents
    (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 17081574 (5 * i.val + j.val)) witness := by
  decide

end PEqualNP.Outside.L_meta_63920

theorem PEqualNP.Outside.L_meta_63920 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 11 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 17081574 (5 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_63920.witness, PEqualNP.Outside.L_meta_63920.witness_gates, by decide, by decide, PEqualNP.Outside.L_meta_63920.witness_represents⟩
