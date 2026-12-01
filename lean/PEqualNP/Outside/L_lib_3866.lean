import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_3866 :
(¬ (let rel : Finset (Fin 6 → Bool) :=
  Finset.univ.filter (fun p => ((∑ i : Fin 6, if p i = true then 2 ^ (i : Nat) else 0 : Nat) ∈ ({0, 1, 2, 4, 6, 8, 9, 12, 16, 17, 18, 20, 22, 24, 25, 38, 39, 41, 43, 45, 46, 47, 51, 54, 55, 57, 59, 61, 62, 63} : Finset Nat) ↔ (1 : Nat) = 1))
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
  have hw := Finset.ext_iff.mp h (fun i => decide ((i : Nat) < 2))
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw
  have hx := hw.mp ⟨fun p => if p = (fun _ => false) ∨ p = (fun i : Fin 6 => decide ((i : Nat) = 0)) ∨ p = (fun i : Fin 6 => decide ((i : Nat) = 1)) then 1 else 0, by decide⟩
  revert hx
  decide
