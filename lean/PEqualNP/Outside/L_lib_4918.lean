import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_4918 :
¬ (let bit : (k : Nat) → Bool → ZMod k := fun k v => if v then 1 else 0
let InHull : (k : Nat) → Finset (Fin 7 → Bool) → (Fin 7 → Bool) → Prop := fun k R x =>
  ∃ c : (Fin 7 → Bool) → ZMod k,
    (∑ p ∈ R, c p) = 1 ∧ ∀ i, (∑ p ∈ R, c p * bit k (p i)) = bit k (x i)
let hull : (k : Nat) → Finset (Fin 7 → Bool) → Finset (Fin 7 → Bool) := fun k R =>
  @Finset.filter (Fin 7 → Bool) (fun x => InHull k R x) (fun x => Classical.propDecidable (InHull k R x))
    Finset.univ
let rel : Finset (Fin 7 → Bool) :=
  Finset.univ.filter (fun p => ((∑ i : Fin 7, if p i = true then 2 ^ (i : Nat) else 0 : Nat) ∈ ({0, 1, 2, 3, 4, 7, 8, 10, 12, 16, 17, 20, 24, 28, 37, 39, 40, 43, 44, 45, 47, 80, 82, 83, 84, 87, 88, 90, 99, 103, 107, 110, 111, 115, 117, 119, 120, 123, 124, 125, 126, 127} : Finset Nat) ↔ (1 : Nat) = 1))
rel = hull 4 rel) := by
  intro h
  dsimp only at h
  have key := congrArg (fun s => (fun i : Fin 7 => decide (i = 0) || decide (i = 2)) ∈ s) h
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, eq_iff_iff] at key
  have hin := key.mpr ⟨fun p => if (∑ i : Fin 7, if p i = true then 2 ^ (i : Nat) else 0 : Nat) = 0 then 3 else if (∑ i : Fin 7, if p i = true then 2 ^ (i : Nat) else 0 : Nat) ∈ ({1, 4} : Finset Nat) then 1 else 0,
    by decide +kernel, by decide +kernel⟩
  revert hin
  decide +kernel
