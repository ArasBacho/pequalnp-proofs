import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_155208 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17714299824260896213 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  exact ⟨⟨[⟨.and, [2, 1]⟩, ⟨.and, [4, 3]⟩, ⟨.and, [7, 2]⟩, ⟨.or, [6, 8]⟩, ⟨.or, [0, 8]⟩, ⟨.not, [10]⟩, ⟨.or, [9, 11]⟩], 12⟩, by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
