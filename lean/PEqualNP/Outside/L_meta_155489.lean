import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_155489 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (8646761748569813232 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5) := by
  exact ⟨⟨[⟨.and, [1, 3]⟩, ⟨.and, [6, 0]⟩, ⟨.or, [2, 5]⟩, ⟨.not, [7]⟩, ⟨.and, [8, 9]⟩], 10⟩, by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
