import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_4430

def bit (k : Nat) (v : Bool) : ZMod k := if v then 1 else 0

def InHull (k : Nat) (R : Finset (Fin 4 → Bool)) (x : Fin 4 → Bool) : Prop :=
  ∃ c : (Fin 4 → Bool) → ZMod k,
    (∑ p ∈ R, c p) = 1 ∧ ∀ i, (∑ p ∈ R, c p * bit k (p i)) = bit k (x i)

def rel : Finset (Fin 4 → Bool) :=
  Finset.univ.filter (fun p => ((∑ i : Fin 4, if p i = true then 2 ^ (i : Nat) else 0 : Nat) ∈ ({0, 3, 5, 10, 12, 15} : Finset Nat) ↔ (1 : Nat) = 1))

def w : Fin 4 → ZMod 4 := ![1, 3, 3, 1]

theorem sep {k : Nat} (R : Finset (Fin 4 → Bool)) (v : Fin 4 → ZMod k) (x : Fin 4 → Bool)
    (hR : ∀ p ∈ R, (∑ i, v i * bit k (p i)) = 0) (hx : InHull k R x) :
    (∑ i, v i * bit k (x i)) = 0 := by
  obtain ⟨c, _, h2⟩ := hx
  calc (∑ i, v i * bit k (x i)) = ∑ i, v i * ∑ p ∈ R, c p * bit k (p i) := by
        simp only [h2]
    _ = ∑ p ∈ R, c p * ∑ i, v i * bit k (p i) := by
        simp only [Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl (fun p _ => Finset.sum_congr rfl (fun i _ => ?_))
        ring
    _ = 0 := Finset.sum_eq_zero (fun p hp => by rw [hR p hp, mul_zero])

theorem self_in {k : Nat} (R : Finset (Fin 4 → Bool)) (x : Fin 4 → Bool) (hx : x ∈ R) :
    InHull k R x := by
  refine ⟨fun p => if p = x then 1 else 0, ?_, fun i => ?_⟩
  · rw [Finset.sum_ite_eq' R x]; simp [hx]
  · simp only [ite_mul, one_mul, zero_mul]
    rw [Finset.sum_ite_eq' R x]; simp [hx]

theorem memb : ∀ p ∈ rel, (∑ i, w i * bit 4 (p i)) = 0 := by decide +kernel

theorem outs : ∀ x : Fin 4 → Bool, (∑ i, w i * bit 4 (x i)) = 0 → x ∈ rel := by decide +kernel

theorem main : rel = @Finset.filter (Fin 4 → Bool) (fun x => InHull 4 rel x)
    (fun x => Classical.propDecidable (InHull 4 rel x)) Finset.univ := by
  ext x
  rw [@Finset.mem_filter _ _ (fun x => Classical.propDecidable (InHull 4 rel x))]
  simp only [Finset.mem_univ, true_and]
  exact ⟨self_in rel x, fun h => outs x (sep rel w x memb h)⟩

end PEqualNP.Outside.L_lib_4430

theorem PEqualNP.Outside.L_lib_4430 : (let bit : (k : Nat) → Bool → ZMod k := fun k v => if v then 1 else 0
let InHull : (k : Nat) → Finset (Fin 4 → Bool) → (Fin 4 → Bool) → Prop := fun k R x =>
  ∃ c : (Fin 4 → Bool) → ZMod k,
    (∑ p ∈ R, c p) = 1 ∧ ∀ i, (∑ p ∈ R, c p * bit k (p i)) = bit k (x i)
let hull : (k : Nat) → Finset (Fin 4 → Bool) → Finset (Fin 4 → Bool) := fun k R =>
  @Finset.filter (Fin 4 → Bool) (fun x => InHull k R x) (fun x => Classical.propDecidable (InHull k R x))
    Finset.univ
let rel : Finset (Fin 4 → Bool) :=
  Finset.univ.filter (fun p => ((∑ i : Fin 4, if p i = true then 2 ^ (i : Nat) else 0 : Nat) ∈ ({0, 3, 5, 10, 12, 15} : Finset Nat) ↔ (1 : Nat) = 1))
rel = hull 4 rel) :=
  PEqualNP.Outside.L_lib_4430.main
