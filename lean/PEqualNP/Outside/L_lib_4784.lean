import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_4784 : (¬ (let bit : (k : Nat) → Bool → ZMod k := fun k v => if v then 1 else 0
let InHull : (k : Nat) → Finset (Fin 6 → Bool) → (Fin 6 → Bool) → Prop := fun k R x =>
  ∃ c : (Fin 6 → Bool) → ZMod k,
    (∑ p ∈ R, c p) = 1 ∧ ∀ i, (∑ p ∈ R, c p * bit k (p i)) = bit k (x i)
let hull : (k : Nat) → Finset (Fin 6 → Bool) → Finset (Fin 6 → Bool) := fun k R =>
  @Finset.filter (Fin 6 → Bool) (fun x => InHull k R x) (fun x => Classical.propDecidable (InHull k R x))
    Finset.univ
let rel : Finset (Fin 6 → Bool) :=
  Finset.univ.filter (fun p => ((∑ i : Fin 6, if p i = true then 2 ^ (i : Nat) else 0 : Nat) ∈ ({1, 2, 6, 10, 14, 17, 21, 25, 29, 30, 33, 34, 38, 42, 46, 49, 53, 57, 61, 62} : Finset Nat) ↔ (0 : Nat) = 1))
rel = hull 3 rel)) := by
  intro h
  dsimp only at h
  have key := congrArg (fun s => (fun i : Fin 6 => decide (i = 0)) ∈ s) h
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, eq_iff_iff] at key
  have hin := key.mpr ⟨fun p => if (∑ i : Fin 6, if p i = true then 2 ^ (i : Nat) else 0 : Nat) = 4 then 2 else if (∑ i : Fin 6, if p i = true then 2 ^ (i : Nat) else 0 : Nat) ∈ ({0, 5} : Finset Nat) then 1 else 0,
    by decide +kernel, by decide +kernel⟩
  revert hin
  decide +kernel
