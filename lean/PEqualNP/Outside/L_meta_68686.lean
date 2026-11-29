import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_68686
open PEqualNP.CircuitLowerBounds

def C0 : Circuit := ⟨[⟨GateOp.or, [8, 10]⟩, ⟨GateOp.or, [3, 4]⟩, ⟨GateOp.or, [13, 2]⟩,
  ⟨GateOp.or, [13, 5]⟩, ⟨GateOp.and, [14, 12]⟩, ⟨GateOp.and, [15, 6]⟩, ⟨GateOp.or, [0, 1]⟩,
  ⟨GateOp.or, [7, 9]⟩, ⟨GateOp.and, [18, 19]⟩, ⟨GateOp.or, [2, 4]⟩, ⟨GateOp.and, [21, 9]⟩,
  ⟨GateOp.or, [1, 2]⟩, ⟨GateOp.or, [23, 3]⟩, ⟨GateOp.and, [24, 11]⟩, ⟨GateOp.or, [16, 17]⟩,
  ⟨GateOp.or, [26, 20]⟩, ⟨GateOp.or, [27, 22]⟩, ⟨GateOp.or, [28, 25]⟩], 29⟩

lemma mono : PEqualNP.MetaComplexity.Monotone2 C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;>
    subst h <;> simp

lemma reads : PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C0 := by
  unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
  decide +kernel

end PEqualNP.Outside.L_meta_68686

theorem PEqualNP.Outside.L_meta_68686 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 19 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 1574423178 (6 * i.val + j.val)) C) := by
  exact ⟨PEqualNP.Outside.L_meta_68686.C0, PEqualNP.Outside.L_meta_68686.mono,
    PEqualNP.Outside.L_meta_68686.reads, by decide +kernel, by decide +kernel⟩
