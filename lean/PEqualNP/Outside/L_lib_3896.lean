import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_3896 :
(¬ (let rel : Finset (Fin 6 → Bool) :=
  Finset.univ.filter (fun p => ((∑ i : Fin 6, if p i = true then 2 ^ (i : Nat) else 0 : Nat) ∈ ({1, 3, 12, 13, 14, 15, 17, 19, 28, 30, 33, 35, 44, 46, 48, 49, 50, 51, 60, 62} : Finset Nat) ↔ (0 : Nat) = 1))
let bit : (k : Nat) → Bool → ZMod k := fun k v => if v then 1 else 0
let InHull : (k : Nat) → Finset (Fin 6 → Bool) → (Fin 6 → Bool) → Prop := fun k R x =>
  ∃ c : (Fin 6 → Bool) → ZMod k,
    (∑ p ∈ R, c p) = 1 ∧ ∀ i, (∑ p ∈ R, c p * bit k (p i)) = bit k (x i)
let hull : (k : Nat) → Finset (Fin 6 → Bool) → Finset (Fin 6 → Bool) := fun k R =>
  @Finset.filter (Fin 6 → Bool) (fun x => InHull k R x) (fun x => Classical.propDecidable (InHull k R x))
    Finset.univ
hull 2 rel = rel)) := by
  intro h
  simp only at h
  have hw := Finset.ext_iff.mp h (fun i : Fin 6 => decide ((i : Nat) = 0))
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw
  have hx := hw.mp ⟨fun p => if p = (fun _ => false) ∨ p = (fun i : Fin 6 => decide ((i : Nat) = 2)) ∨ p = (fun i : Fin 6 => decide ((i : Nat) = 0 ∨ (i : Nat) = 2)) then 1 else 0, by decide⟩
  revert hx
  decide
