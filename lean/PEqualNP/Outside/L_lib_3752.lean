import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_3752 :
(¬ (let rel : Finset (Fin 5 → Bool) :=
  Finset.univ.filter (fun p => ((∑ i : Fin 5, if p i = true then 2 ^ (i : Nat) else 0 : Nat) ∈ ({6, 9, 22, 25} : Finset Nat) ↔ (0 : Nat) = 1))
let bit : (k : Nat) → Bool → ZMod k := fun k v => if v then 1 else 0
let InHull : (k : Nat) → Finset (Fin 5 → Bool) → (Fin 5 → Bool) → Prop := fun k R x =>
  ∃ c : (Fin 5 → Bool) → ZMod k,
    (∑ p ∈ R, c p) = 1 ∧ ∀ i, (∑ p ∈ R, c p * bit k (p i)) = bit k (x i)
let hull : (k : Nat) → Finset (Fin 5 → Bool) → Finset (Fin 5 → Bool) := fun k R =>
  @Finset.filter (Fin 5 → Bool) (fun x => InHull k R x) (fun x => Classical.propDecidable (InHull k R x))
    Finset.univ
hull 2 rel = rel)) := by
  intro h
  simp only at h
  have hx : ![false, true, true, false, false] ∈ Finset.univ.filter (fun p : Fin 5 → Bool =>
      ((∑ i : Fin 5, if p i = true then 2 ^ (i : Nat) else 0 : Nat) ∈ ({6, 9, 22, 25} : Finset Nat) ↔ (0 : Nat) = 1)) := by
    rw [← h, Finset.mem_filter]
    refine ⟨Finset.mem_univ _, fun p => if p = ![false, false, false, false, false] then 1
      else if p = ![false, true, false, false, false] then 1
      else if p = ![false, false, true, false, false] then 1 else 0, ?_, ?_⟩
    · decide
    · decide
  revert hx
  decide
