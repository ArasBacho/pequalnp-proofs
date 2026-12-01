import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_3616 :
¬ (let rel : Finset (Fin 4 → Bool) :=
  Finset.univ.filter (fun p => ((∑ i : Fin 4, if p i = true then 2 ^ (i : Nat) else 0 : Nat) ∈ ({0, 1, 6, 9, 14, 15} : Finset Nat) ↔ (0 : Nat) = 1))
let bit : (k : Nat) → Bool → ZMod k := fun k v => if v then 1 else 0
let InHull : (k : Nat) → Finset (Fin 4 → Bool) → (Fin 4 → Bool) → Prop := fun k R x =>
  ∃ c : (Fin 4 → Bool) → ZMod k,
    (∑ p ∈ R, c p) = 1 ∧ ∀ i, (∑ p ∈ R, c p * bit k (p i)) = bit k (x i)
let hull : (k : Nat) → Finset (Fin 4 → Bool) → Finset (Fin 4 → Bool) := fun k R =>
  @Finset.filter (Fin 4 → Bool) (fun x => InHull k R x) (fun x => Classical.propDecidable (InHull k R x))
    Finset.univ
hull 3 rel = rel) := by
  intro h
  simp only at h
  have hmem : (![false, false, false, false] : Fin 4 → Bool) ∈
      (Finset.univ.filter (fun p : Fin 4 → Bool => ((∑ i : Fin 4, if p i = true then 2 ^ (i : Nat) else 0 : Nat) ∈ ({0, 1, 6, 9, 14, 15} : Finset Nat) ↔ (0 : Nat) = 1))) := by
    rw [← h]
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    refine ⟨fun p => if p = ![false, true, false, false] then 1 else
      if p = ![true, false, true, false] then 1 else
      if p = ![true, true, true, false] then 2 else 0, ?_, ?_⟩
    · decide
    · decide
  revert hmem
  decide
