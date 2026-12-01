import PEqualNP.Defs

set_option maxRecDepth 100000 in
theorem PEqualNP.Outside.L_lib_4624 :
¬ (let bit : (k : Nat) → Bool → ZMod k := fun k v => if v then 1 else 0
let InHull : (k : Nat) → Finset (Fin 5 → Bool) → (Fin 5 → Bool) → Prop := fun k R x =>
  ∃ c : (Fin 5 → Bool) → ZMod k,
    (∑ p ∈ R, c p) = 1 ∧ ∀ i, (∑ p ∈ R, c p * bit k (p i)) = bit k (x i)
let hull : (k : Nat) → Finset (Fin 5 → Bool) → Finset (Fin 5 → Bool) := fun k R =>
  @Finset.filter (Fin 5 → Bool) (fun x => InHull k R x) (fun x => Classical.propDecidable (InHull k R x))
    Finset.univ
let rel : Finset (Fin 5 → Bool) :=
  Finset.univ.filter (fun p => ((∑ i : Fin 5, if p i = true then 2 ^ (i : Nat) else 0 : Nat) ∈ ({0, 1, 2, 3, 12, 13, 18, 19, 28, 29, 30, 31} : Finset Nat) ↔ (0 : Nat) = 1))
rel = hull 4 rel) := by
  intro h
  simp only at h
  have hmem : (![false, false, false, false, false] : Fin 5 → Bool) ∈
      (Finset.univ.filter (fun p : Fin 5 → Bool => ((∑ i : Fin 5, if p i = true then 2 ^ (i : Nat) else 0 : Nat) ∈ ({0, 1, 2, 3, 12, 13, 18, 19, 28, 29, 30, 31} : Finset Nat) ↔ (0 : Nat) = 1))) := by
    rw [h]
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    refine ⟨fun p => if p = ![false, false, true, false, false] then 1 else
      if p = ![false, true, false, true, false] then 1 else
      if p = ![false, true, true, true, false] then 3 else 0, ?_, ?_⟩
    · decide
    · decide
  revert hmem
  decide
