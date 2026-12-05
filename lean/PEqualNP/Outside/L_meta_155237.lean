import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_155237 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (2324335242 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5) := by
  exact ⟨⟨[⟨.not, [5]⟩, ⟨.and, [6, 0]⟩, ⟨.not, [2]⟩, ⟨.or, [8, 1]⟩, ⟨.and, [7, 9]⟩], 10⟩, by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
