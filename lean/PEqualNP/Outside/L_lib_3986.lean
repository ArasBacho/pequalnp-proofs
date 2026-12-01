import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_3986 :
¬ (let rel : Finset (Fin 7 → Bool) :=
  Finset.univ.filter (fun p => ((∑ i : Fin 7, if p i = true then 2 ^ (i : Nat) else 0 : Nat) ∈ ({0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 12, 14, 24, 28, 40, 44, 56, 60, 67, 71, 83, 87, 99, 103, 113, 115, 117, 119, 120, 121, 122, 123, 124, 125, 126, 127} : Finset Nat) ↔ (1 : Nat) = 1))
let bit : (k : Nat) → Bool → ZMod k := fun k v => if v then 1 else 0
let InHull : (k : Nat) → Finset (Fin 7 → Bool) → (Fin 7 → Bool) → Prop := fun k R x =>
  ∃ c : (Fin 7 → Bool) → ZMod k,
    (∑ p ∈ R, c p) = 1 ∧ ∀ i, (∑ p ∈ R, c p * bit k (p i)) = bit k (x i)
let hull : (k : Nat) → Finset (Fin 7 → Bool) → Finset (Fin 7 → Bool) := fun k R =>
  @Finset.filter (Fin 7 → Bool) (fun x => InHull k R x) (fun x => Classical.propDecidable (InHull k R x))
    Finset.univ
hull 2 rel = rel) := by
  intro h
  dsimp only at h
  have key := congrArg (fun s => (fun i : Fin 7 => decide (i = 0 ∨ i = 3)) ∈ s) h
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, eq_iff_iff] at key
  have hin := key.mp ⟨fun p => if (∑ i : Fin 7, if p i = true then 2 ^ (i : Nat) else 0 : Nat) ∈ ({0, 1, 8} : Finset Nat) then 1 else 0,
    by decide +kernel, by decide +kernel⟩
  revert hin
  decide +kernel
