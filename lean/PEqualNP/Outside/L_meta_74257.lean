import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_74257

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [2, 3]⟩, ⟨GateOp.or, [10, 4]⟩, ⟨GateOp.or, [11, 1]⟩, ⟨GateOp.or, [11, 0]⟩, ⟨GateOp.or, [10, 0]⟩, ⟨GateOp.or, [14, 1]⟩, ⟨GateOp.or, [2, 4]⟩, ⟨GateOp.or, [16, 1]⟩, ⟨GateOp.or, [3, 4]⟩, ⟨GateOp.and, [12, 5]⟩, ⟨GateOp.and, [13, 6]⟩, ⟨GateOp.and, [15, 7]⟩, ⟨GateOp.and, [17, 8]⟩, ⟨GateOp.and, [18, 9]⟩, ⟨GateOp.or, [19, 20]⟩, ⟨GateOp.or, [21, 22]⟩, ⟨GateOp.or, [24, 25]⟩, ⟨GateOp.or, [26, 23]⟩], 27⟩

theorem witness_gates : PEqualNP.MetaComplexity.Monotone2 witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

theorem witness_represents : PEqualNP.Represents.Represents
    (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 29080998 (5 * i.val + j.val)) witness := by
  decide

end PEqualNP.Outside.L_meta_74257

theorem PEqualNP.Outside.L_meta_74257 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 20 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 29080998 (5 * i.val + j.val)) C) :=
  ⟨PEqualNP.Outside.L_meta_74257.witness, PEqualNP.Outside.L_meta_74257.witness_gates, by decide, by decide, PEqualNP.Outside.L_meta_74257.witness_represents⟩
