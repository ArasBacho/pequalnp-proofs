import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

namespace PEqualNP.Outside.L_meta_120146

def witness : Circuit :=
  ⟨[⟨.or, [1, 2]⟩, ⟨.or, [6, 9]⟩, ⟨.not, [11]⟩, ⟨.and, [10, 12]⟩, ⟨.and, [4, 11]⟩, ⟨.or, [6, 7]⟩, ⟨.and, [0, 15]⟩, ⟨.or, [5, 9]⟩, ⟨.and, [3, 17]⟩, ⟨.or, [13, 14]⟩, ⟨.or, [16, 19]⟩, ⟨.or, [18, 20]⟩], 21⟩

def acceptedOp (g : Gate) : Bool :=
  match g.op with
  | .and | .or | .not => true
  | _ => false

theorem acceptedOpSound (g : Gate) (ok : acceptedOp g = true) :
    g.op = .and ∨ g.op = .or ∨ g.op = .not := by
  cases h : g.op <;> simp [acceptedOp, h] at ok ⊢

theorem witnessFit : FanInTwo witness := by
  have legal : witness.gates.all (fun g => acceptedOp g && decide (g.inputs.length ≤ 2)) = true := by
    decide +kernel
  intro g hg
  have passed := List.all_eq_true.mp legal g hg
  simp only [Bool.and_eq_true, decide_eq_true_eq] at passed
  exact ⟨by simpa only [Set.mem_insert_iff, Set.mem_singleton_iff] using acceptedOpSound g passed.1,
    passed.2⟩

theorem witnessBack : NestedCover.ReadsBack 10 witness := by
  unfold NestedCover.ReadsBack NestedCover.gateAt
  decide +kernel

end PEqualNP.Outside.L_meta_120146

open PEqualNP.Outside.L_meta_120146 in
theorem PEqualNP.Outside.L_meta_120146 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 12 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 19445158 (5 * i.val + j.val)) C) := by
  exact ⟨witness, witnessFit, witnessBack, by decide, by decide +kernel⟩
