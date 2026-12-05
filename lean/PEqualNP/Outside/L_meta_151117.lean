import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_151117 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446744072282369774 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  exact ⟨⟨[⟨.not, [1]⟩, ⟨.and, [4, 3]⟩, ⟨.or, [7, 6]⟩, ⟨.not, [8]⟩, ⟨.or, [5, 0]⟩, ⟨.or, [9, 10]⟩], 11⟩, by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
