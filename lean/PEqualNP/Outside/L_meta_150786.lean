import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_150786 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (11565243845243305984 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  exact ⟨⟨[⟨.or, [3, 1]⟩, ⟨.and, [6, 4]⟩, ⟨.or, [5, 1]⟩, ⟨.and, [8, 0]⟩, ⟨.and, [7, 2]⟩, ⟨.and, [10, 9]⟩], 11⟩, by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
