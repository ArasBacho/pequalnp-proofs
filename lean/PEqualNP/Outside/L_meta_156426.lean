import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_156426 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (4593460235581996991 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5) := by
  exact ⟨⟨[⟨.not, [0]⟩, ⟨.or, [6, 3]⟩, ⟨.and, [2, 7]⟩, ⟨.and, [8, 1]⟩, ⟨.not, [9]⟩], 10⟩, by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
