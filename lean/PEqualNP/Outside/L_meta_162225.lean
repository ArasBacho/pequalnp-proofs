import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_162225 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18443929289582051319 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  exact ⟨⟨[⟨.or, [2, 3]⟩, ⟨.not, [4]⟩, ⟨.not, [0]⟩, ⟨.not, [1]⟩, ⟨.and, [7, 9]⟩, ⟨.or, [6, 8]⟩, ⟨.or, [11, 10]⟩], 12⟩, by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
