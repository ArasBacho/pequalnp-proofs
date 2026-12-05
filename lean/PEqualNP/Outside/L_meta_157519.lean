import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_157519 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (71795905992327167 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5) := by
  exact ⟨⟨[⟨.or, [1, 0]⟩, ⟨.and, [6, 5]⟩, ⟨.or, [4, 7]⟩, ⟨.and, [8, 3]⟩, ⟨.not, [9]⟩], 10⟩, by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
