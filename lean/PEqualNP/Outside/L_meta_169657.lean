import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_169657 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (868082073989545984 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  exact ⟨⟨[⟨.or, [4, 5]⟩, ⟨.and, [6, 1]⟩, ⟨.not, [2]⟩, ⟨.or, [5, 0]⟩, ⟨.and, [8, 9]⟩, ⟨.and, [7, 10]⟩], 11⟩, by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
