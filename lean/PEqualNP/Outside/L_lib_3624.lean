import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_3624 :
(¬ (let rel : Finset (Fin 4 → Bool) :=
  Finset.univ.filter (fun p => ((∑ i : Fin 4, if p i = true then 2 ^ (i : Nat) else 0 : Nat) ∈ ({0, 1, 2, 13, 14, 15} : Finset Nat) ↔ (0 : Nat) = 1))
let bit : (k : Nat) → Bool → ZMod k := fun k v => if v then 1 else 0
let InHull : (k : Nat) → Finset (Fin 4 → Bool) → (Fin 4 → Bool) → Prop := fun k R x =>
  ∃ c : (Fin 4 → Bool) → ZMod k,
    (∑ p ∈ R, c p) = 1 ∧ ∀ i, (∑ p ∈ R, c p * bit k (p i)) = bit k (x i)
let hull : (k : Nat) → Finset (Fin 4 → Bool) → Finset (Fin 4 → Bool) := fun k R =>
  @Finset.filter (Fin 4 → Bool) (fun x => InHull k R x) (fun x => Classical.propDecidable (InHull k R x))
    Finset.univ
hull 4 rel = rel)) := by
  intro h
  simp only at h
  have hx : (fun _ => false : Fin 4 → Bool) ∈ Finset.univ.filter (fun p : Fin 4 → Bool =>
      ((∑ i : Fin 4, if p i = true then 2 ^ (i : Nat) else 0 : Nat) ∈ ({0, 1, 2, 13, 14, 15} : Finset Nat) ↔ (0 : Nat) = 1)) := by
    rw [← h, Finset.mem_filter]
    refine ⟨Finset.mem_univ _, fun p => if p = ![true, true, false, false] then 1
      else if p = ![false, false, true, false] then 1
      else if p = ![true, true, true, false] then 3 else 0, ?_, ?_⟩
    · decide
    · decide
  revert hx
  decide
