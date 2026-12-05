import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_151303 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446744072277895871 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  exact ⟨⟨[⟨.and, [2, 1]⟩, ⟨.or, [6, 4]⟩, ⟨.or, [3, 7]⟩, ⟨.not, [8]⟩, ⟨.or, [5, 0]⟩, ⟨.or, [9, 10]⟩], 11⟩, by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
