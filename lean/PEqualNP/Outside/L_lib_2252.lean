import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_2252

theorem count_range (N : ℕ) (hN : 0 < N) (d : ℕ) :
    ((Finset.range d).filter (fun t => t % N = 0)).card = (d + N - 1) / N := by
  induction d with
  | zero => simp; exact (Nat.div_eq_of_lt (by omega)).symm
  | succ d ih =>
    rw [Finset.range_add_one, Finset.filter_insert]
    have h1 : d + 1 + N - 1 = (d + N - 1) + 1 := by omega
    rw [h1, Nat.succ_div]
    have h2 : (N ∣ d + N - 1 + 1) ↔ d % N = 0 := by
      rw [show d + N - 1 + 1 = d + N by omega, Nat.dvd_add_self_right, Nat.dvd_iff_mod_eq_zero]
    by_cases hd : d % N = 0
    · rw [if_pos hd, Finset.card_insert_of_notMem (by simp), ih, if_pos (h2.2 hd)]
    · rw [if_neg hd, ih, if_neg (fun h => hd (h2.1 h))]; rfl

theorem count_fin (N : ℕ) (hN : 0 < N) (d : ℕ) (p : Fin d → Prop) [DecidablePred p]
    (hp : ∀ t, p t ↔ t.val % N = 0) :
    (Finset.univ.filter p).card = (d + N - 1) / N := by
  rw [← count_range N hN d, ← Finset.card_map Fin.valEmbedding]
  congr 1
  ext x
  simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and, Fin.valEmbedding_apply,
    Finset.mem_range, hp]
  constructor
  · rintro ⟨t, ht, rfl⟩; exact ⟨t.isLt, ht⟩
  · rintro ⟨h1, h2⟩; exact ⟨⟨x, h1⟩, h2, rfl⟩

theorem stage_card (d : ℕ) (P Q : Finset (Fin d)) (g : Fin d → Fin 3) (s0 s1 s2 : Equiv.Perm (Fin d))
    (ha : ∀ t, g t = 0 → s0 t ∈ P) (hb : ∀ t, g t = 1 → s1 t ∈ P)
    (hc : ∀ t, s2 t ∈ Q → g t ≠ 2) : Q.card ≤ 2 * P.card := by
  classical
  have e1 : Q.card ≤ (Finset.univ.filter (fun t => g t ≠ 2)).card := by
    apply Finset.card_le_card_of_injOn (fun q => s2.symm q)
    · intro q hq
      simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq]
      apply hc; simpa using hq
    · intro a _ b _ hab; simpa using hab
  have e2 : (Finset.univ.filter (fun t => g t ≠ 2)) ⊆
      (Finset.univ.filter (fun t => g t = 0)) ∪ (Finset.univ.filter (fun t => g t = 1)) := by
    intro t; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
    intro h; revert h; generalize g t = c; revert c; decide
  have e3 : (Finset.univ.filter (fun t => g t = 0)).card ≤ P.card := by
    apply Finset.card_le_card_of_injOn (fun q => s0 q)
    · intro q hq; simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq] at hq
      exact ha q hq
    · intro a _ b _ hab; simpa using hab
  have e4 : (Finset.univ.filter (fun t => g t = 1)).card ≤ P.card := by
    apply Finset.card_le_card_of_injOn (fun q => s1 q)
    · intro q hq; simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq] at hq
      exact hb q hq
    · intro a _ b _ hab; simpa using hab
  have := Finset.card_le_card e2
  have := Finset.card_union_le (Finset.univ.filter (fun t => g t = 0)) (Finset.univ.filter (fun t => g t = 1))
  omega

theorem chain0 (a0 a1 a2 a3 a4 : Fin 3) (h1 : a1.val = 0 ∨ a1.val = 1) (h2 : a2.val = 1 ∨ a2.val = 2)
    (h3 : a3.val = 2 ∨ a3.val = 0) (h4 : a4 ≠ 2) (e0 : a0 ≠ a1) (e1 : a1 ≠ a2) (e2 : a2 ≠ a3)
    (e3 : a3 ≠ a4) : a0 = 0 → a4 = 1 := by
  simp only [ne_eq, Fin.ext_iff] at *
  have := a4.isLt
  omega

theorem chain1 (a0 a1 a2 a3 a4 a5 a6 : Fin 3) (h1 : a1.val = 1 ∨ a1.val = 2) (h2 : a2.val = 2 ∨ a2.val = 0)
    (h3 : a3.val = 0 ∨ a3.val = 1) (h4 : a4.val = 1 ∨ a4.val = 2) (h5 : a5.val = 2 ∨ a5.val = 0)
    (h6 : a6 ≠ 2) (e0 : a0 ≠ a1) (e1 : a1 ≠ a2) (e2 : a2 ≠ a3)
    (e3 : a3 ≠ a4) (e4 : a4 ≠ a5) (e5 : a5 ≠ a6) : a0 = 1 → a6 = 1 := by
  simp only [ne_eq, Fin.ext_iff] at *
  have := a6.isLt
  omega

theorem chain2 (a0 a1 a2 a3 a4 a5 a6 : Fin 3) (h1 : a1.val = 2 ∨ a1.val = 0) (h2 : a2.val = 0 ∨ a2.val = 1)
    (h3 : a3.val = 1 ∨ a3.val = 2) (h4 : a4.val = 2 ∨ a4.val = 0) (h5 : a5.val = 0 ∨ a5.val = 1)
    (h6 : a6 ≠ 2) (e0 : a0 ≠ a1) (e1 : a1 ≠ a2) (e2 : a2 ≠ a3)
    (e3 : a3 ≠ a4) (e4 : a4 ≠ a5) (e5 : a5 ≠ a6) : a6 = 1 → a0 ≠ 2 := by
  simp only [ne_eq, Fin.ext_iff] at *
  have := a6.isLt
  omega

def pt (n i t : ℕ) : Fin 3 := if t % 2 ^ n < 2 ^ i then 1 else 0

def ctr (n i t : ℕ) : Fin 3 :=
  if t % 2 ^ n < 2 ^ i then 0 else if t % 2 ^ n < 2 ^ (i + 1) then 1 else 2

def pc (j h : ℕ) (u : Bool) : Fin 3 := if u then Fin.ofNat 3 (j + h) else Fin.ofNat 3 (j + h + 2)

def Fv (n i r t : ℕ) : Fin 3 :=
  if r = 0 then pt n i t else if r = 1 then ctr n i t
  else if r < 5 then pc 0 (r - 1) (decide (ctr n i t = 0))
  else if r < 10 then pc 1 (r - 4) (decide (ctr n i t = 1))
  else pc 2 (r - 9) (decide (ctr n i t = 2))

def Fx (n x t : ℕ) : Fin 3 := Fv n (x / 15) (x % 15) t

theorem Fx_eq (n i r t : ℕ) (hr : r < 15) : Fx n (15 * i + r) t = Fv n i r t := by
  unfold Fx; congr 1 <;> omega

theorem Fx_eq0 (n i t : ℕ) : Fx n (15 * i) t = pt n i t := by
  have := Fx_eq n i 0 t (by norm_num); simpa [Fv] using this

theorem pt_cases (n i t : ℕ) : pt n i t = 0 ∨ pt n i t = 1 := by
  unfold pt; split_ifs <;> simp

theorem ctr_cases (n i t : ℕ) :
    (ctr n i t = 0 ∧ pt n i t = 1 ∧ pt n (i + 1) t = 1) ∨
    (ctr n i t = 1 ∧ 2 ^ i ≤ t ∧ pt n i (t - 2 ^ i) = 1 ∧ pt n (i + 1) t = 1) ∨
    (ctr n i t = 2 ∧ pt n (i + 1) t = 0) := by
  have hN : 0 < 2 ^ n := by positivity
  have hm := Nat.mod_lt t hN
  have hdm := Nat.div_add_mod t (2 ^ n)
  have hp : 2 ^ (i + 1) = 2 * 2 ^ i := by rw [pow_succ]; ring
  unfold ctr pt
  by_cases h1 : t % 2 ^ n < 2 ^ i
  · left; simp [h1]; rw [hp]; omega
  · by_cases h2 : t % 2 ^ n < 2 ^ (i + 1)
    · right; left
      refine ⟨by simp [h1, h2], by omega, ?_, by simp [h2]⟩
      have : t - 2 ^ i = (t % 2 ^ n - 2 ^ i) + 2 ^ n * (t / 2 ^ n) := by omega
      rw [this, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
      rw [if_pos (by omega)]
    · right; right; simp [h1, h2]

theorem shift_eq (t d k : ℕ) (ht : t < d) (hk : k ≤ t) : (t + d - k % d) % d = t - k := by
  rw [Nat.mod_eq_of_lt (by omega : k < d), show t + d - k = (t - k) + d by omega, Nat.add_mod_right,
    Nat.mod_eq_of_lt (by omega)]

end PEqualNP.Outside.L_lib_2252

open PEqualNP.Outside.L_lib_2252

theorem PEqualNP.Outside.L_lib_2252 :
letI : ∀ P : Prop, Decidable P := Classical.propDecidable
∀ n : Nat, 0 < n →
  let len := fun (j : Fin 3) => if j = 0 then 4 else 6
  let site := fun (i : Fin n) (j : Fin 3) (h : Nat) =>
    if h = 0 then 15*i.val+1 else if h = len j then 15*(i.val+(if j = 2 then 1 else 0))
    else 15*i.val+(if j = 0 then 2 else if j = 1 then 5 else 10)+(h-1)
  let allowed := fun (x : Nat) (c : Fin 3) =>
    (x % 15 = 0 → c ≠ 2) ∧
    ∀ (i : Fin n) (j : Fin 3) (h : Nat), 0 < h → h < len j → x = site i j h →
      (c.val = (j.val+h-1) % 3 ∨ c.val = (j.val+h) % 3)
  ∀ D : Nat,
  let d := D+1
  let S := Fin d
  let C := Nat → S → Fin 3
  let perm := Fin n → Fin 3 → Nat → Equiv.Perm S
  let good := fun (move : Fin n → Fin 3 → Nat → S → S) (f : C) =>
    (∀ x ≤ 15*n, ∀ t, allowed x (f x t)) ∧
    ∀ i j h, h < len j → ∀ t, f (site i j h) t ≠ f (site i j (h+1)) (move i j h t)
  let cost := fun (f : C) => (Finset.univ.filter (fun t => f 0 t = 1)).card
  let finalOn := fun (f : C) => ∀ t, f (15*n) t = 1
  let cyclic := fun (i : Fin n) (j : Fin 3) (h : Nat) (t : S) =>
    if j = 1 ∧ h+1 = len j then Fin.ofNat d (t.val+d-(2^i.val) % d) else t
  (∀ (π : perm) (f : C), good (fun i j h t => π i j h t) f → finalOn f →
     d ≤ 2^n * cost f) ∧
  ∃ f : C, good cyclic f ∧ finalOn f ∧ cost f = (d+2^n-1) / 2^n := by
  intro n hn len site allowed D d S C perm good cost finalOn cyclic
  have s00 : ∀ (i : Fin n) (j : Fin 3), site i j 0 = 15 * i.val + 1 := by intros; simp [site]
  have sp0 : ∀ (i : Fin n), site i 0 4 = 15 * i.val := by intros; simp [site, len]
  have sp1 : ∀ (i : Fin n), site i 1 6 = 15 * i.val := by intros; simp [site, len]
  have sp2 : ∀ (i : Fin n), site i 2 6 = 15 * (i.val + 1) := by intros; simp [site, len]
  have sle : ∀ (i : Fin n) (j : Fin 3) (h : ℕ), h ≤ len j → site i j h ≤ 15 * n := by
    intro i j h hh
    have := i.isLt
    simp only [site, len] at hh ⊢
    split_ifs at hh ⊢ <;> omega
  refine ⟨?_, ?_⟩
  · intro π f hg hf
    have E := hg.2
    have A : ∀ (i : Fin n) (j : Fin 3) (h : ℕ), 0 < h → h < len j → ∀ t,
        (f (site i j h) t).val = (j.val + h - 1) % 3 ∨ (f (site i j h) t).val = (j.val + h) % 3 :=
      fun i j h h0 h1 t => (hg.1 (site i j h) (sle i j h h1.le) t).2 i j h h0 h1 rfl
    have Pt : ∀ k ≤ n, ∀ t, f (15 * k) t ≠ 2 := fun k hk t => (hg.1 _ (by omega) t).1 (by simp)
    have l0 : 4 = len 0 := by simp [len]
    have l1 : 6 = len 1 := by simp [len]
    have l2 : 6 = len 2 := by simp [len]
    have stage : ∀ i : Fin n,
        (Finset.univ.filter (fun t : Fin d => f (15 * (i.val + 1)) t = 1)).card ≤
          2 * (Finset.univ.filter (fun t : Fin d => f (15 * i.val) t = 1)).card := by
      intro i
      apply stage_card d _ _ (f (15 * i.val + 1))
        ((π i 0 0).trans ((π i 0 1).trans ((π i 0 2).trans (π i 0 3))))
        ((π i 1 0).trans ((π i 1 1).trans ((π i 1 2).trans ((π i 1 3).trans ((π i 1 4).trans (π i 1 5))))))
        ((π i 2 0).trans ((π i 2 1).trans ((π i 2 2).trans ((π i 2 3).trans ((π i 2 4).trans (π i 2 5))))))
      · intro t ht
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Equiv.trans_apply]
        have h := chain0 (f (site i 0 0) t) (f (site i 0 1) (π i 0 0 t))
          (f (site i 0 2) (π i 0 1 (π i 0 0 t))) (f (site i 0 3) (π i 0 2 (π i 0 1 (π i 0 0 t))))
          (f (site i 0 4) (π i 0 3 (π i 0 2 (π i 0 1 (π i 0 0 t)))))
          (A i 0 1 (by norm_num) (by omega) _) (A i 0 2 (by norm_num) (by omega) _)
          (A i 0 3 (by norm_num) (by omega) _) (by rw [sp0]; exact Pt _ i.isLt.le _)
          (E i 0 0 (by omega) _) (E i 0 1 (by omega) _) (E i 0 2 (by omega) _) (E i 0 3 (by omega) _)
        rw [s00, sp0] at h
        exact h ht
      · intro t ht
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Equiv.trans_apply]
        have h := chain1 (f (site i 1 0) t) (f (site i 1 1) (π i 1 0 t))
          (f (site i 1 2) (π i 1 1 (π i 1 0 t))) (f (site i 1 3) (π i 1 2 (π i 1 1 (π i 1 0 t))))
          (f (site i 1 4) (π i 1 3 (π i 1 2 (π i 1 1 (π i 1 0 t)))))
          (f (site i 1 5) (π i 1 4 (π i 1 3 (π i 1 2 (π i 1 1 (π i 1 0 t))))))
          (f (site i 1 6) (π i 1 5 (π i 1 4 (π i 1 3 (π i 1 2 (π i 1 1 (π i 1 0 t)))))))
          (A i 1 1 (by norm_num) (by omega) _) (A i 1 2 (by norm_num) (by omega) _)
          (A i 1 3 (by norm_num) (by omega) _) (A i 1 4 (by norm_num) (by omega) _)
          (A i 1 5 (by norm_num) (by omega) _) (by rw [sp1]; exact Pt _ i.isLt.le _)
          (E i 1 0 (by omega) _) (E i 1 1 (by omega) _) (E i 1 2 (by omega) _) (E i 1 3 (by omega) _)
          (E i 1 4 (by omega) _) (E i 1 5 (by omega) _)
        rw [s00, sp1] at h
        exact h ht
      · intro t ht
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Equiv.trans_apply] at ht
        have h := chain2 (f (site i 2 0) t) (f (site i 2 1) (π i 2 0 t))
          (f (site i 2 2) (π i 2 1 (π i 2 0 t))) (f (site i 2 3) (π i 2 2 (π i 2 1 (π i 2 0 t))))
          (f (site i 2 4) (π i 2 3 (π i 2 2 (π i 2 1 (π i 2 0 t)))))
          (f (site i 2 5) (π i 2 4 (π i 2 3 (π i 2 2 (π i 2 1 (π i 2 0 t))))))
          (f (site i 2 6) (π i 2 5 (π i 2 4 (π i 2 3 (π i 2 2 (π i 2 1 (π i 2 0 t)))))))
          (A i 2 1 (by norm_num) (by omega) _) (A i 2 2 (by norm_num) (by omega) _)
          (A i 2 3 (by norm_num) (by omega) _) (A i 2 4 (by norm_num) (by omega) _)
          (A i 2 5 (by norm_num) (by omega) _) (by rw [sp2]; exact Pt _ i.isLt _)
          (E i 2 0 (by omega) _) (E i 2 1 (by omega) _) (E i 2 2 (by omega) _) (E i 2 3 (by omega) _)
          (E i 2 4 (by omega) _) (E i 2 5 (by omega) _)
        rw [s00, sp2] at h
        exact h ht
    have ind : ∀ k, k ≤ n → (Finset.univ.filter (fun t : Fin d => f (15 * k) t = 1)).card ≤
        2 ^ k * (Finset.univ.filter (fun t : Fin d => f 0 t = 1)).card := by
      intro k
      induction k with
      | zero => intro _; simp
      | succ k ih =>
        intro hk
        have := stage ⟨k, by omega⟩
        have := ih (by omega)
        rw [pow_succ]
        simp only at *
        nlinarith
    have hall : (Finset.univ.filter (fun t : Fin d => f (15 * n) t = 1)) = Finset.univ := by
      ext t; simp [hf t]
    have hcost : cost f = (Finset.univ.filter (fun t : Fin d => f 0 t = 1)).card := by
      simp only [cost]; congr 1; ext t; simp only [Finset.mem_filter]
    have := ind n le_rfl
    rw [hall, Finset.card_univ, Fintype.card_fin] at this
    rw [hcost]; exact this
  · refine ⟨fun x t => Fx n x t.val, ⟨?_, ?_⟩, ?_, ?_⟩
    · intro x hx t
      refine ⟨?_, ?_⟩
      · intro h0
        have hx' : x = 15 * (x / 15) := by omega
        show Fx n x t.val ≠ 2
        rw [hx', Fx_eq0]
        rcases pt_cases n (x / 15) t.val with h | h <;> rw [h] <;> decide
      · intro i j h h0 h1 hx'
        subst hx'
        show (Fx n (site i j h) t.val).val = _ ∨ (Fx n (site i j h) t.val).val = _
        have hc := ctr_cases n i.val t.val
        fin_cases j <;> simp [len] at h1 <;> interval_cases h <;>
          simp [site, len, Fx_eq, Fv, pc, Nat.add_assoc] <;>
          rcases hc with ⟨c1, c2, c3⟩ | ⟨c1, c2, c3, c4⟩ | ⟨c1, c2⟩ <;> simp [c1]
    · intro i j h h1 t
      show Fx n (site i j h) t.val ≠ Fx n (site i j (h + 1)) (cyclic i j h t).val
      have hs : 2 ^ i.val ≤ t.val → (t.val + d - 2 ^ i.val % d) % d = t.val - 2 ^ i.val :=
        fun h => shift_eq _ _ _ t.isLt h
      have hc := ctr_cases n i.val t.val
      have hp := pt_cases n i.val t.val
      fin_cases j <;> simp [len] at h1 <;> interval_cases h <;>
        simp [site, len, cyclic, Fx_eq, Fx_eq0, Fv, pc, Nat.add_assoc] <;>
        rcases hc with ⟨c1, c2, c3⟩ | ⟨c1, c2, c3, c4⟩ | ⟨c1, c2⟩ <;> rcases hp with p | p <;> simp [*] <;>
        first
        | decide
        | (rcases pt_cases n i.val ((t.val + d - 2 ^ i.val % d) % d) with q | q <;> rw [q] <;> decide)
    · intro t
      show Fx n (15 * n) t.val = 1
      rw [Fx_eq0]; simp [pt, Nat.mod_lt]
    · simp only [cost]
      apply count_fin _ (by positivity)
      intro t
      rw [show (0 : ℕ) = 15 * 0 by rfl, Fx_eq0]
      simp [pt]
