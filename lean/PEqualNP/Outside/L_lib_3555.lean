import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_3555 :
(let rel : Finset (Fin 4 → Bool) :=
  Finset.univ.filter (fun p => ((∑ i : Fin 4, if p i = true then 2 ^ (i : Nat) else 0 : Nat) ∈ ({1, 2, 4, 11, 13, 14} : Finset Nat) ↔ (1 : Nat) = 1))
let bit : (k : Nat) → Bool → ZMod k := fun k v => if v then 1 else 0
let InHull : (k : Nat) → Finset (Fin 4 → Bool) → (Fin 4 → Bool) → Prop := fun k R x =>
  ∃ c : (Fin 4 → Bool) → ZMod k,
    (∑ p ∈ R, c p) = 1 ∧ ∀ i, (∑ p ∈ R, c p * bit k (p i)) = bit k (x i)
let hull : (k : Nat) → Finset (Fin 4 → Bool) → Finset (Fin 4 → Bool) := fun k R =>
  @Finset.filter (Fin 4 → Bool) (fun x => InHull k R x) (fun x => Classical.propDecidable (InHull k R x))
    Finset.univ
hull 3 rel = rel) := by
  intro rel bit InHull hull
  have key : ∀ p ∈ rel, (1 + 2 * bit 3 (p 0) + 2 * bit 3 (p 1) + 2 * bit 3 (p 2) + bit 3 (p 3) : ZMod 3) = 0 := by
    decide
  have back : ∀ x : Fin 4 → Bool,
      (1 + 2 * bit 3 (x 0) + 2 * bit 3 (x 1) + 2 * bit 3 (x 2) + bit 3 (x 3) : ZMod 3) = 0 → x ∈ rel := by
    decide
  ext x
  simp only [hull, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨c, h1, h2⟩
    apply back
    have hs : (∑ p ∈ rel, c p * (1 + 2 * bit 3 (p 0) + 2 * bit 3 (p 1) + 2 * bit 3 (p 2) + bit 3 (p 3))) = 0 :=
      Finset.sum_eq_zero (fun p hp => by rw [key p hp, mul_zero])
    have e : ∀ p : Fin 4 → Bool, c p * (1 + 2 * bit 3 (p 0) + 2 * bit 3 (p 1) + 2 * bit 3 (p 2) + bit 3 (p 3))
        = c p + 2 * (c p * bit 3 (p 0)) + 2 * (c p * bit 3 (p 1)) + 2 * (c p * bit 3 (p 2))
          + c p * bit 3 (p 3) := fun p => by ring
    simp only [e, Finset.sum_add_distrib, ← Finset.mul_sum] at hs
    rw [h1, h2 0, h2 1, h2 2, h2 3] at hs
    exact hs
  · intro hx
    refine ⟨fun p => if p = x then 1 else 0, ?_, ?_⟩
    · simp [Finset.sum_ite_eq', hx]
    · intro i
      simp [Finset.sum_ite_eq', hx]
