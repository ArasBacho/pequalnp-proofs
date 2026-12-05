import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_151119 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446744073675866111 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8) := by
  exact ⟨⟨[⟨.not, [1]⟩, ⟨.and, [0, 6]⟩, ⟨.and, [4, 7]⟩, ⟨.not, [8]⟩, ⟨.not, [9]⟩, ⟨.not, [10]⟩, ⟨.or, [5, 2]⟩, ⟨.or, [12, 11]⟩], 13⟩, by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
