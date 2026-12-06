import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_2838

def hgt (j s : Nat) : Int := if s = 0 then 0 else if s ≤ 2+3*j then (s:Int) else 4+6*(j:Int)-(s:Int)
def outH (j s : Nat) : Int := if s = 0 then 1 else hgt j s - 1
def col (z : Int) : Fin 3 := ⟨(z % 3).toNat, by omega⟩

def blockC (jl jr : Nat) (s x : Nat) : Fin 3 :=
  if x = 2 then (if s = 0 then 2 else 0)
  else if x = 0 then col (outH jl s)
  else if x = 1 then col (hgt jl s)
  else if x = 3 then col (hgt jr s)
  else col (outH jr s)

def cellC (n m : Nat) (jL jR : Nat → Nat) (x y : Nat) : Fin 3 :=
  if y = 0 then (if x = 1 ∨ x = 3 then 1 else 0)
  else if y = 1 + m*(3*n+1) then (if x = 0 ∨ x = 4 then 1 else if x = 2 then 2 else 0)
  else blockC (jL ((y-1)/(3*n+1))) (jR ((y-1)/(3*n+1))) ((y-1)%(3*n+1)) x

theorem col_ne (a b : Int) (h : (a - b) % 3 ≠ 0) : col a ≠ col b := by
  intro e
  have := congrArg Fin.val e
  simp only [col] at this
  omega

theorem col_val (a : Int) (k : Nat) (h : a % 3 = k) (hk : k < 3) : col a = ⟨k, hk⟩ := by
  apply Fin.ext; simp only [col]; omega

theorem hgt_step (j s : Nat) : hgt j (s+1) - hgt j s = 1 ∨ hgt j (s+1) - hgt j s = -1 := by
  unfold hgt
  rcases Nat.eq_zero_or_pos s with h0 | h0
  · subst h0; simp
  · have h1 : s + 1 ≠ 0 := by omega
    have h2 : s ≠ 0 := by omega
    rw [if_neg h1, if_neg h2]
    by_cases a : s + 1 ≤ 2 + 3*j <;> by_cases b : s ≤ 2 + 3*j <;> simp only [a, b, if_true, if_false] <;> push_cast <;> omega
theorem outH_step (j s : Nat) : outH j (s+1) - outH j s = 1 ∨ outH j (s+1) - outH j s = -1 := by
  have := hgt_step j s
  unfold outH
  rcases Nat.eq_zero_or_pos s with h0 | h0
  · subst h0; simp [hgt, show (1:Nat) ≤ 2 + 3*j by omega]
  · have h1 : s + 1 ≠ 0 := by omega
    have h2 : s ≠ 0 := by omega
    rw [if_neg h1, if_neg h2]; omega
theorem outH_hgt (j s : Nat) : outH j s - hgt j s = 1 ∨ outH j s - hgt j s = -1 := by
  unfold outH
  by_cases h : s = 0
  · subst h; simp [hgt]
  · rw [if_neg h]; omega

theorem hgt_top (n j : Nat) (hj : j + 1 ≤ n) : hgt j (3*n) = 4 + 6*(j:Int) - 3*(n:Int) := by
  unfold hgt
  rw [if_neg (by omega), if_neg (by omega)]
  push_cast; ring

theorem block_bot (jl jr x : Nat) (hx : x ≤ 4) :
    blockC jl jr 0 x = (if x = 0 ∨ x = 4 then 1 else if x = 2 then 2 else 0) := by
  interval_cases x <;> simp [blockC, outH, hgt] <;> apply Fin.ext <;> simp [col]

theorem block_top (n jl jr x : Nat) (hl : jl + 1 ≤ n) (hr : jr + 1 ≤ n) (hx : x ≤ 4) :
    blockC jl jr (3*n) x = (if x = 1 ∨ x = 3 then 1 else 0) := by
  have tl := hgt_top n jl hl
  have tr := hgt_top n jr hr
  have hn : 3*n ≠ 0 := by omega
  unfold blockC outH
  interval_cases x <;> simp [hn, tl, tr] <;> apply Fin.ext <;> simp [col] <;> omega

theorem block_vert (jl jr s x : Nat) (hx : x ≠ 2) (hx4 : x ≤ 4) :
    blockC jl jr s x ≠ blockC jl jr (s+1) x := by
  have a := hgt_step jl s
  have b := hgt_step jr s
  have c := outH_step jl s
  have d := outH_step jr s
  interval_cases x
  · simp only [blockC]; simp; exact col_ne _ _ (by omega)
  · simp only [blockC]; simp; exact col_ne _ _ (by omega)
  · exact absurd rfl hx
  · simp only [blockC]; simp; exact col_ne _ _ (by omega)
  · simp only [blockC]; simp; exact col_ne _ _ (by omega)

theorem block_horiz (jl jr s : Nat) :
    blockC jl jr s 0 ≠ blockC jl jr s 1 ∧ blockC jl jr s 3 ≠ blockC jl jr s 4 := by
  have a := outH_hgt jl s
  have b := outH_hgt jr s
  simp [blockC]
  constructor <;> apply col_ne <;> omega

theorem sepLemma (a b h : Nat) (hab : a < b) : 1 + a*(h+1) + h + 1 ≤ 1 + b*(h+1) := by
  have := Nat.mul_le_mul_right (h+1) (show a+1 ≤ b by omega)
  have e : (a+1)*(h+1) = a*(h+1) + h + 1 := by ring
  omega

theorem cell_block (n m : Nat) (jL jR : Nat → Nat) (i s x : Nat) (hi : i < m) (hs : s ≤ 3*n) :
    cellC n m jL jR x (1 + i*(3*n+1) + s) = blockC (jL i) (jR i) s x := by
  have hsep := sepLemma i m (3*n) hi
  unfold cellC
  rw [if_neg (by omega), if_neg (by omega)]
  have e1 : 1 + i*(3*n+1) + s - 1 = s + (3*n+1)*i := by rw [Nat.mul_comm]; omega
  have hd : (s + (3*n+1)*i) / (3*n+1) = i := by
    rw [Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt (by omega), zero_add]
  have hmod : (s + (3*n+1)*i) % (3*n+1) = s := by
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
  rw [e1, hd, hmod]

theorem decomp (n m y : Nat) (hy : y ≤ 1 + m*(3*n+1)) :
    y = 0 ∨ y = 1 + m*(3*n+1) ∨ ∃ i < m, ∃ s ≤ 3*n, y = 1 + i*(3*n+1) + s := by
  by_cases h0 : y = 0
  · exact Or.inl h0
  by_cases hY : y = 1 + m*(3*n+1)
  · exact Or.inr (Or.inl hY)
  right; right
  refine ⟨(y-1)/(3*n+1), ?_, (y-1)%(3*n+1), ?_, ?_⟩
  · rw [Nat.div_lt_iff_lt_mul (by omega)]; omega
  · have := Nat.mod_lt (y-1) (show 3*n+1 > 0 by omega); omega
  · have := Nat.div_add_mod (y-1) (3*n+1)
    rw [Nat.mul_comm] at this; omega

theorem liveBlock (n m i s x : Nat) (hi : i < m) (hs : s ≤ 3*n) :
    (∀ i' < m, ¬ (x=2 ∧ 1+i'*(3*n+1) < 1 + i*(3*n+1) + s ∧ 1 + i*(3*n+1) + s < 1+i'*(3*n+1)+3*n))
      ↔ ¬ (x = 2 ∧ 0 < s ∧ s < 3*n) := by
  constructor
  · intro h hc
    exact h i hi ⟨hc.1, by omega, by omega⟩
  · intro h i' _ hc
    rcases lt_trichotomy i' i with hlt | heq | hgt
    · have := sepLemma i' i (3*n) hlt; omega
    · subst heq; exact h ⟨hc.1, by omega, by omega⟩
    · have := sepLemma i i' (3*n) hgt; omega

theorem liveZero (n m x : Nat) :
    ∀ i' < m, ¬ (x=2 ∧ 1+i'*(3*n+1) < 0 ∧ 0 < 1+i'*(3*n+1)+3*n) := by
  intro i' _ hc; omega

theorem liveTop (n m x : Nat) :
    ∀ i' < m, ¬ (x=2 ∧ 1+i'*(3*n+1) < 1 + m*(3*n+1) ∧ 1 + m*(3*n+1) < 1+i'*(3*n+1)+3*n) := by
  intro i' hi' hc
  have := sepLemma i' m (3*n) hi'; omega

theorem okPart1 (n m : Nat) (hn : 1 ≤ n) (hm : 1 ≤ m) (jL jR : Nat → Nat)
    (hjl : ∀ i, jL i + 1 ≤ n) (hjr : ∀ i, jR i + 1 ≤ n) (c : Nat → Nat → Fin 3)
    (hc : ∀ x ≤ 4, ∀ y ≤ 1 + m*(3*n+1), c x y = cellC n m jL jR x y) :
    ∀ x ≤ 4, ∀ y ≤ 1 + m*(3*n+1),
      (¬ (∀ i < m, ¬ (x=2 ∧ 1+i*(3*n+1) < y ∧ y < 1+i*(3*n+1)+3*n)) → c x y = 0) ∧
      ((∀ i < m, ¬ (x=2 ∧ 1+i*(3*n+1) < y ∧ y < 1+i*(3*n+1)+3*n)) →
        (x < 4 → (∀ i < m, ¬ (x+1=2 ∧ 1+i*(3*n+1) < y ∧ y < 1+i*(3*n+1)+3*n)) → c x y ≠ c (x+1) y) ∧
        (y < 1 + m*(3*n+1) → (∀ i < m, ¬ (x=2 ∧ 1+i*(3*n+1) < y+1 ∧ y+1 < 1+i*(3*n+1)+3*n)) →
          c x y ≠ c x (y+1))) := by
  intro x hx y hy
  rcases decomp n m y hy with rfl | rfl | ⟨i, hi, s, hs, rfl⟩
  · refine ⟨fun hl => absurd (liveZero n m x) hl, fun _ => ⟨?_, ?_⟩⟩
    · intro hx4 _
      rw [hc x hx 0 (by omega), hc (x+1) (by omega) 0 (by omega)]
      simp only [cellC, if_true]
      interval_cases x <;> decide
    · intro _ _
      rw [hc x hx 0 (by omega), hc x hx (0+1) (by omega)]
      have e : (0:Nat) + 1 = 1 + 0*(3*n+1) + 0 := by simp
      rw [e, cell_block n m jL jR 0 0 x hm (by omega), block_bot _ _ _ hx]
      simp only [cellC, if_true]
      interval_cases x <;> decide
  · refine ⟨fun hl => absurd (liveTop n m x) hl, fun _ => ⟨?_, ?_⟩⟩
    · intro hx4 _
      rw [hc x hx _ le_rfl, hc (x+1) (by omega) _ le_rfl]
      simp only [cellC, if_true, show 1 + m*(3*n+1) ≠ 0 by omega, if_false]
      interval_cases x <;> decide
    · intro h; omega
  · have hsep := sepLemma i m (3*n) hi
    have lv := fun x => liveBlock n m i s x hi hs
    have hcy : ∀ x ≤ 4, c x (1 + i*(3*n+1) + s) = blockC (jL i) (jR i) s x := fun x hx => by
      rw [hc x hx _ (by omega), cell_block n m jL jR i s x hi hs]
    refine ⟨?_, ?_⟩
    · intro hl
      rw [lv x] at hl
      push Not at hl
      obtain ⟨h2, h3, h4⟩ := hl
      subst h2
      rw [hcy 2 hx]
      simp [blockC]; omega
    · intro hl
      rw [lv x] at hl
      refine ⟨?_, ?_⟩
      · intro hx4 hl2
        rw [lv (x+1)] at hl2
        rw [hcy x hx, hcy (x+1) (by omega)]
        have tb : s = 0 ∨ s = 3*n → blockC (jL i) (jR i) s 1 ≠ blockC (jL i) (jR i) s 2 ∧
            blockC (jL i) (jR i) s 2 ≠ blockC (jL i) (jR i) s 3 := by
          rintro (h | h) <;> subst h
          · rw [block_bot _ _ 1 (by omega), block_bot _ _ 2 (by omega), block_bot _ _ 3 (by omega)]
            decide
          · rw [block_top n _ _ 1 (hjl i) (hjr i) (by omega), block_top n _ _ 2 (hjl i) (hjr i) (by omega),
              block_top n _ _ 3 (hjl i) (hjr i) (by omega)]
            decide
        interval_cases x
        · exact (block_horiz _ _ s).1
        · exact (tb (by omega)).1
        · exact (tb (by omega)).2
        · exact (block_horiz _ _ s).2
      · intro hyY hl2
        rcases Nat.lt_or_ge s (3*n) with hs3 | hs3
        · have e : 1 + i*(3*n+1) + s + 1 = 1 + i*(3*n+1) + (s+1) := by omega
          rw [e] at hl2 ⊢
          rw [liveBlock n m i (s+1) x hi (by omega)] at hl2
          rw [hcy x hx, hc x hx _ (by omega), cell_block n m jL jR i (s+1) x hi (by omega)]
          by_cases hx2 : x = 2
          · exfalso; subst hx2; omega
          · exact block_vert _ _ s x hx2 hx
        · have hs' : s = 3*n := by omega
          subst hs'
          rw [hcy x hx, block_top n _ _ x (hjl i) (hjr i) hx]
          have e : 1 + i*(3*n+1) + 3*n + 1 = 1 + (i+1)*(3*n+1) + 0 := by ring
          rw [hc x hx _ (by omega), e]
          rcases Nat.lt_or_ge (i+1) m with him | him
          · rw [cell_block n m jL jR (i+1) 0 x him (by omega), block_bot _ _ _ hx]
            interval_cases x <;> decide
          · have him' : i + 1 = m := by omega
            subst him'
            rw [add_zero]
            have h1 : 1 + (i+1)*(3*n+1) ≠ 0 := by omega
            simp only [cellC, h1, ↓reduceIte]
            interval_cases x <;> decide

def stepF (a b : Fin 3) : Int := if (a.val+1) % 3 = b.val then 1 else -1

theorem ite_step (a b : Fin 3) {d : Decidable ((a.val+1) % 3 = b.val)} :
    @ite Int ((a.val+1) % 3 = b.val) d 1 (-1) = stepF a b := by
  unfold stepF; split_ifs <;> rfl

theorem stepF_col (a b : Int) (h : b - a = 1 ∨ b - a = -1) : stepF (col a) (col b) = b - a := by
  unfold stepF col
  simp only
  split_ifs with hc <;> omega

theorem colTel (g : Nat → Int) (L : Nat) (hst : ∀ j < L, g (j+1) - g j = 1 ∨ g (j+1) - g j = -1) :
    ∑ j ∈ Finset.range L, stepF (col (g j)) (col (g (j+1))) = g L - g 0 := by
  induction L with
  | zero => simp
  | succ L ih =>
    rw [Finset.sum_range_succ, ih (fun j hj => hst j (by omega)), stepF_col _ _ (hst L (by omega))]
    ring

def gOf (n t nm : Nat) : Nat := if nm < t then t - 1 - nm else t + 2*n - 1 - nm
def jRof (n t nm : Nat) : Nat := min (gOf n t nm) (n-1)
def jLof (n t nm : Nat) : Nat := jRof n t nm + (n-1) - gOf n t nm

theorem jRof_le (n t nm : Nat) (hn : 1 ≤ n) : jRof n t nm + 1 ≤ n := by
  unfold jRof; omega
theorem jLof_le (n t nm : Nat) (hn : 1 ≤ n) : jLof n t nm + 1 ≤ n := by
  unfold jLof jRof; omega

theorem riseEq (n m : Nat) (hn : 1 ≤ n) (t : Nat) (names : Nat → Nat) (c : Nat → Nat → Fin 3)
    (hc : ∀ x ≤ 4, ∀ y ≤ 1 + m*(3*n+1),
      c x y = cellC n m (fun i => jLof n t (names i)) (fun i => jRof n t (names i)) x y)
    (i : Nat) (hi : i < m) (ht : t < 2*n) (hnm : names i < 2*n) (hne : names i ≠ t) :
    ((∑ x ∈ Finset.range 2, (stepF (c (1+x) (1+i*(3*n+1))) (c (2+x) (1+i*(3*n+1))) -
            stepF (c (1+x) (1+i*(3*n+1)+3*n)) (c (2+x) (1+i*(3*n+1)+3*n)))) +
          (∑ j ∈ Finset.range (3*n), (stepF (c 3 (1+i*(3*n+1)+j)) (c 3 (1+i*(3*n+1)+j+1)) -
            stepF (c 1 (1+i*(3*n+1)+j)) (c 1 (1+i*(3*n+1)+j+1))))) % (6*((2*n : Nat) : Int)) =
          (6*((n : Int) - (names i : Int) + (t : Int))) % (6*((2*n : Nat) : Int)) := by
  have hsep := sepLemma i m (3*n) hi
  set jl := jLof n t (names i)
  set jr := jRof n t (names i)
  have hjl : jl + 1 ≤ n := jLof_le n t _ hn
  have hjr : jr + 1 ≤ n := jRof_le n t _ hn
  have hcy : ∀ x ≤ 4, ∀ s ≤ 3*n, c x (1 + i*(3*n+1) + s) = blockC jl jr s x := by
    intro x hx s hs
    rw [hc x hx _ (by omega), cell_block n m _ _ i s x hi hs]
  have e0 : ∀ x ≤ 4, c x (1 + i*(3*n+1)) = blockC jl jr 0 x := fun x hx => hcy x hx 0 (by omega)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Finset.sum_sub_distrib,
    Nat.add_zero, Nat.reduceAdd]
  have v1 : c 1 (1 + i*(3*n+1)) = 0 := by rw [e0 1 (by omega), block_bot _ _ 1 (by omega)]; decide
  have v2 : c 2 (1 + i*(3*n+1)) = 2 := by rw [e0 2 (by omega), block_bot _ _ 2 (by omega)]; decide
  have v3 : c 3 (1 + i*(3*n+1)) = 0 := by rw [e0 3 (by omega), block_bot _ _ 3 (by omega)]; decide
  have w1 : c 1 (1 + i*(3*n+1) + 3*n) = 1 := by
    rw [hcy 1 (by omega) _ le_rfl, block_top n _ _ 1 hjl hjr (by omega)]; decide
  have w2 : c 2 (1 + i*(3*n+1) + 3*n) = 0 := by
    rw [hcy 2 (by omega) _ le_rfl, block_top n _ _ 2 hjl hjr (by omega)]; decide
  have w3 : c 3 (1 + i*(3*n+1) + 3*n) = 1 := by
    rw [hcy 3 (by omega) _ le_rfl, block_top n _ _ 3 hjl hjr (by omega)]; decide
  rw [v1, v2, v3, w1, w2, w3]
  have rz : stepF 0 2 + stepF 2 0 - (stepF 1 0 + stepF 0 1) = 0 := by decide
  rw [rz]
  have s3 : ∑ j ∈ Finset.range (3*n), stepF (c 3 (1+i*(3*n+1)+j)) (c 3 (1+i*(3*n+1)+j+1))
      = hgt jr (3*n) - hgt jr 0 := by
    rw [← colTel (hgt jr) (3*n) (fun j _ => hgt_step jr j)]
    apply Finset.sum_congr rfl
    intro j hj
    have hj' := Finset.mem_range.1 hj
    rw [hcy 3 (by omega) j (by omega), show 1+i*(3*n+1)+j+1 = 1+i*(3*n+1)+(j+1) by ring,
      hcy 3 (by omega) (j+1) (by omega)]
    simp [blockC]
  have s1 : ∑ j ∈ Finset.range (3*n), stepF (c 1 (1+i*(3*n+1)+j)) (c 1 (1+i*(3*n+1)+j+1))
      = hgt jl (3*n) - hgt jl 0 := by
    rw [← colTel (hgt jl) (3*n) (fun j _ => hgt_step jl j)]
    apply Finset.sum_congr rfl
    intro j hj
    have hj' := Finset.mem_range.1 hj
    rw [hcy 1 (by omega) j (by omega), show 1+i*(3*n+1)+j+1 = 1+i*(3*n+1)+(j+1) by ring,
      hcy 1 (by omega) (j+1) (by omega)]
    simp [blockC]
  rw [s3, s1, hgt_top n jr hjr, hgt_top n jl hjl]
  have h0 : ∀ j, hgt j 0 = 0 := fun j => by simp [hgt]
  rw [h0, h0]
  obtain ⟨e, he⟩ : ∃ e : Int, (jr:Int) - jl = ((n:Int) - names i + t) + 2*n*e := by
    by_cases hlt : names i < t
    · refine ⟨-1, ?_⟩
      simp only [jl, jr, jLof, jRof, gOf, hlt, if_true]
      omega
    · refine ⟨0, ?_⟩
      simp only [jl, jr, jLof, jRof, gOf, hlt, if_false]
      omega
  have : (0:Int) + (4 + 6*(jr:Int) - 3*n - 0 - (4 + 6*(jl:Int) - 3*n - 0))
      = 6*((n:Int) - names i + t) + (6*((2*n : Nat) : Int)) * e := by
    push_cast; linarith
  rw [this, Int.add_mul_emod_self_left]

theorem fitsOfMiss (k : Nat) (names : Nat → Nat) (t : Nat) (ht : t < 2*(k+1))
    (hnm : ∀ i < 2*(k+1), names i < 2*(k+1)) (hne : ∀ i < 2*(k+1), names i ≠ t) :
  letI : ∀ Q : Prop, Decidable Q := Classical.propDecidable
  let n := k+1
  let p := 2*n
  let m := p
  let h := 3*n
  let bottom := fun (i : Nat) => 1+i*(h+1)
  let fits := fun (holes : Nat) (names : Nat → Nat) =>
    let Y := bottom holes
    let live := fun (x y : Nat) => ∀ i < holes, ¬ (x=2 ∧ bottom i < y ∧ y < bottom i+h)
    let step := fun (a b : Fin 3) => if (a.val+1) % 3 = b.val then (1 : Int) else -1
    let ok := fun (f : Fin 5 → Fin (Y+1) → Fin 3) (name : Nat → Nat) (t : Nat) =>
      let c := fun (x y : Nat) => f (Fin.ofNat 5 x) (Fin.ofNat (Y+1) y)
      (∀ x ≤ 4, ∀ y ≤ Y,
        (¬ live x y → c x y = 0) ∧
        (live x y → (x < 4 → live (x+1) y → c x y ≠ c (x+1) y) ∧
          (y < Y → live x (y+1) → c x y ≠ c x (y+1)))) ∧
      (∀ x ≤ 4, x ≠ 2 →
        let b : Fin 3 := if x=0 ∨ x=4 then 1 else 0
        let u : Fin 3 := if x=0 ∨ x=4 then 0 else 1
        c x 0 = u ∧ c x Y = b ∧ ∀ i < holes, c x (bottom i) = b ∧ c x (bottom i+h) = u) ∧
      (∀ i < holes,
        let y := bottom i
        let rise :=
          (∑ x ∈ Finset.range 2, (step (c (1+x) y) (c (2+x) y) -
            step (c (1+x) (y+h)) (c (2+x) (y+h)))) +
          (∑ j ∈ Finset.range h, (step (c 3 (y+j)) (c 3 (y+j+1)) -
            step (c 1 (y+j)) (c 1 (y+j+1))))
        rise % (6*(p : Int)) = (6*((n : Int) - (name i : Int) + (t : Int))) % (6*(p : Int)))
    ∃ (f : Fin 5 → Fin (Y+1) → Fin 3) (t : Fin p), ok f names t.val
  fits m names := by
  intro n p m h bottom fits
  have hn : 1 ≤ n := by omega
  have hm : 1 ≤ m := by omega
  let jL := fun i => jLof n t (names i)
  let jR := fun i => jRof n t (names i)
  have hjl : ∀ i, jL i + 1 ≤ n := fun i => jLof_le n t _ hn
  have hjr : ∀ i, jR i + 1 ≤ n := fun i => jRof_le n t _ hn
  have hc : ∀ x ≤ 4, ∀ y ≤ 1 + m*(3*n+1),
      cellC n m jL jR (Fin.ofNat 5 x).val (Fin.ofNat (bottom m + 1) y).val = cellC n m jL jR x y := by
    intro x hx y hy
    simp only [Fin.val_ofNat]
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (show y < 1 + m*(3*n+1) + 1 by omega)]
  refine ⟨fun a b => cellC n m jL jR a.val b.val, ⟨t, ht⟩, ?_, ?_, ?_⟩
  · exact okPart1 n m hn hm jL jR hjl hjr
      (fun x y => cellC n m jL jR (Fin.ofNat 5 x).val (Fin.ofNat (bottom m + 1) y).val) hc
  · intro x hx hx2
    have hY : cellC n m jL jR x (bottom m) = (if x = 0 ∨ x = 4 then 1 else if x = 2 then 2 else 0) := by
      show cellC n m jL jR x (1 + m*(3*n+1)) = _
      have h1 : 1 + m*(3*n+1) ≠ 0 := by omega
      simp only [cellC, h1, ↓reduceIte]
    have h0 : cellC n m jL jR x 0 = (if x = 1 ∨ x = 3 then 1 else 0) := by simp [cellC]
    have hb : ∀ i < m, cellC n m jL jR x (bottom i) = blockC (jL i) (jR i) 0 x := by
      intro i hi
      have := cell_block n m jL jR i 0 x hi (by omega)
      simpa using this
    have hu : ∀ i < m, cellC n m jL jR x (bottom i + h) = blockC (jL i) (jR i) (3*n) x := by
      intro i hi
      exact cell_block n m jL jR i (3*n) x hi le_rfl
    dsimp only
    rw [hc x hx 0 (by omega), hc x hx (bottom m) le_rfl, h0, hY]
    refine ⟨?_, ?_, fun i hi => ⟨?_, ?_⟩⟩
    · interval_cases x <;> simp_all
    · interval_cases x <;> simp_all
    · have hbm : bottom i ≤ 1 + m*(3*n+1) := by
        have := sepLemma i m (3*n) hi; show 1 + i*(3*n+1) ≤ _; omega
      rw [hc x hx _ hbm, hb i hi, block_bot _ _ _ hx]
      interval_cases x <;> simp_all
    · have hbm : bottom i + h ≤ 1 + m*(3*n+1) := by
        have := sepLemma i m (3*n) hi; show 1 + i*(3*n+1) + 3*n ≤ _; omega
      rw [hc x hx _ hbm, hu i hi, block_top n _ _ _ (hjl i) (hjr i) hx]
      interval_cases x <;> simp_all
  · intro i hi
    dsimp only
    simp only [ite_step]
    exact riseEq n m hn t names
      (fun x y => cellC n m jL jR (Fin.ofNat 5 x).val (Fin.ofNat (bottom m + 1) y).val) hc i hi ht
      (hnm i hi) (hne i hi)

theorem stepF_pair (a b : Fin 3) (hab : a ≠ b) : stepF a b + stepF b a = 0 := by
  revert a b; decide

theorem colSum (g : Nat → Fin 3) (L : Nat) (hd : ∀ j < L, g j ≠ g (j+1)) :
    ((∑ j ∈ Finset.range L, stepF (g j) (g (j+1))) - (((g L).val : Int) - (g 0).val)) % 3 = 0 ∧
    -(L:Int) ≤ ∑ j ∈ Finset.range L, stepF (g j) (g (j+1)) ∧
    ∑ j ∈ Finset.range L, stepF (g j) (g (j+1)) ≤ L := by
  induction L with
  | zero => simp
  | succ L ih =>
    obtain ⟨h1, h2, h3⟩ := ih (fun j hj => hd j (by omega))
    have hne := hd L (by omega)
    have hne' : (g L).val ≠ (g (L+1)).val := fun e => hne (Fin.ext e)
    have a1 := (g L).isLt
    have a2 := (g (L+1)).isLt
    rw [Finset.sum_range_succ]
    unfold stepF at *
    split_ifs with hc <;> push_cast <;> omega

theorem riseNe (n : Nat) (c : Nat → Nat → Fin 3) (y : Nat)
    (hcol : ∀ x, (x = 1 ∨ x = 3) → ∀ j < 3*n, c x (y+j) ≠ c x (y+j+1))
    (hb1 : c 1 y = 0) (hb3 : c 3 y = 0) (hu1 : c 1 (y+3*n) = 1) (hu3 : c 3 (y+3*n) = 1)
    (hr1 : c 1 y ≠ c 2 y) (hr2 : c 1 (y+3*n) ≠ c 2 (y+3*n)) (t : Int)
    (hr : ((∑ x ∈ Finset.range 2, (stepF (c (1+x) y) (c (2+x) y) -
            stepF (c (1+x) (y+3*n)) (c (2+x) (y+3*n)))) +
          (∑ j ∈ Finset.range (3*n), (stepF (c 3 (y+j)) (c 3 (y+j+1)) -
            stepF (c 1 (y+j)) (c 1 (y+j+1))))) % (6*((2*n : Nat) : Int)) =
          (6*((n : Int) - t + t)) % (6*((2*n : Nat) : Int))) : False := by
  have k3 := colSum (fun j => c 3 (y+j)) (3*n) (fun j hj => hcol 3 (Or.inr rfl) j hj)
  have k1 := colSum (fun j => c 1 (y+j)) (3*n) (fun j hj => hcol 1 (Or.inl rfl) j hj)
  simp only [add_zero, hb1, hb3, hu1, hu3, ← add_assoc, Fin.val_one, Fin.val_zero] at k3 k1
  push_cast at k3 k1
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Finset.sum_sub_distrib] at hr
  norm_num at hr
  rw [hb1, hb3, hu1, hu3] at hr
  have p1 := stepF_pair 0 (c 2 y) (hb1 ▸ hr1)
  have p2 := stepF_pair 1 (c 2 (y+3*n)) (hu1 ▸ hr2)
  set S3 := ∑ j ∈ Finset.range (3*n), stepF (c 3 (y+j)) (c 3 (y+j+1))
  set S1 := ∑ j ∈ Finset.range (3*n), stepF (c 1 (y+j)) (c 1 (y+j+1))
  have e : (stepF 0 (c 2 y) + stepF (c 2 y) 0 - (stepF 1 (c 2 (y + 3 * n)) + stepF (c 2 (y + 3 * n)) 1) +
      (S3 - S1)) = S3 - S1 := by rw [p1, p2]; ring
  rw [e] at hr
  obtain ⟨a1, a2, a3⟩ := k3
  obtain ⟨b1, b2, b3⟩ := k1
  have hn : 0 < n := by
    rcases Nat.eq_zero_or_pos n with h0 | h0
    · subst h0; simp at a2 a3; omega
    · exact h0
  have hnz : (0:Int) < n := by exact_mod_cast hn
  rw [Int.emod_eq_of_lt (a := (n:Int)) (b := 2*(n:Int)) (by omega) (by omega)] at hr
  have hdiv := Int.emod_def (S3 - S1) (6 * (2 * (n:Int)))
  rw [hr] at hdiv
  set Q := (S3 - S1) / (6 * (2 * (n:Int)))
  have hb1 : S3 - S1 ≤ 6*n - 3 := by omega
  have hb2 : -(6*(n:Int) - 3) ≤ S3 - S1 := by omega
  rcases lt_trichotomy Q 0 with hq | hq | hq
  · have : Q ≤ -1 := by omega
    have := mul_le_mul_of_nonneg_left this hnz.le
    nlinarith
  · rw [hq] at hdiv; omega
  · have : 1 ≤ Q := by omega
    have := mul_le_mul_of_nonneg_left this hnz.le
    nlinarith

theorem fitsMiss (k : Nat) (names : Nat → Nat) :
  letI : ∀ Q : Prop, Decidable Q := Classical.propDecidable
  let n := k+1
  let p := 2*n
  let m := p
  let h := 3*n
  let bottom := fun (i : Nat) => 1+i*(h+1)
  let fits := fun (holes : Nat) (names : Nat → Nat) =>
    let Y := bottom holes
    let live := fun (x y : Nat) => ∀ i < holes, ¬ (x=2 ∧ bottom i < y ∧ y < bottom i+h)
    let step := fun (a b : Fin 3) => if (a.val+1) % 3 = b.val then (1 : Int) else -1
    let ok := fun (f : Fin 5 → Fin (Y+1) → Fin 3) (name : Nat → Nat) (t : Nat) =>
      let c := fun (x y : Nat) => f (Fin.ofNat 5 x) (Fin.ofNat (Y+1) y)
      (∀ x ≤ 4, ∀ y ≤ Y,
        (¬ live x y → c x y = 0) ∧
        (live x y → (x < 4 → live (x+1) y → c x y ≠ c (x+1) y) ∧
          (y < Y → live x (y+1) → c x y ≠ c x (y+1)))) ∧
      (∀ x ≤ 4, x ≠ 2 →
        let b : Fin 3 := if x=0 ∨ x=4 then 1 else 0
        let u : Fin 3 := if x=0 ∨ x=4 then 0 else 1
        c x 0 = u ∧ c x Y = b ∧ ∀ i < holes, c x (bottom i) = b ∧ c x (bottom i+h) = u) ∧
      (∀ i < holes,
        let y := bottom i
        let rise :=
          (∑ x ∈ Finset.range 2, (step (c (1+x) y) (c (2+x) y) -
            step (c (1+x) (y+h)) (c (2+x) (y+h)))) +
          (∑ j ∈ Finset.range h, (step (c 3 (y+j)) (c 3 (y+j+1)) -
            step (c 1 (y+j)) (c 1 (y+j+1))))
        rise % (6*(p : Int)) = (6*((n : Int) - (name i : Int) + (t : Int))) % (6*(p : Int)))
    ∃ (f : Fin 5 → Fin (Y+1) → Fin 3) (t : Fin p), ok f names t.val
  fits m names → ∃ t < 2*(k+1), ∀ i < 2*(k+1), names i ≠ t := by
  intro n p m h bottom fits hf
  obtain ⟨f, t, hA, hB, hC⟩ := hf
  refine ⟨t.val, t.isLt, fun i hi heq => ?_⟩
  have hr := hC i hi
  dsimp only at hr
  simp only [ite_step] at hr
  rw [heq] at hr
  have hsep : ∀ a b, a < b → bottom a + h + 1 ≤ bottom b := fun a b hab => sepLemma a b h hab
  have him : bottom i + h + 1 ≤ bottom m := hsep i m hi
  have live2 : ∀ s, (s = 0 ∨ s = h) → ∀ i' < m, ¬ (2 = 2 ∧ bottom i' < bottom i + s ∧ bottom i + s < bottom i' + h) := by
    intro s hs i' _ hc
    rcases lt_trichotomy i' i with hlt | heq' | hgt
    · have := hsep i' i hlt; omega
    · subst heq'; omega
    · have := hsep i i' hgt; omega
  have hB1 := (hB 1 (by norm_num) (by norm_num)).2.2 i hi
  have hB3 := (hB 3 (by norm_num) (by norm_num)).2.2 i hi
  simp only [] at hB1 hB3
  refine riseNe n (fun x y => f (Fin.ofNat 5 x) (Fin.ofNat (bottom m + 1) y)) (bottom i) ?_
    (by simpa using hB1.1) (by simpa using hB3.1) (by simpa using hB1.2) (by simpa using hB3.2)
    ?_ ?_ (t.val : Int) hr
  · intro x hx j hj
    have hx4 : x ≤ 4 := by omega
    exact ((hA x hx4 (bottom i + j) (by omega)).2 (fun i' _ hc => by omega)).2 (by omega)
      (fun i' _ hc => by omega)
  · have := ((hA 1 (by norm_num) (bottom i) (by omega)).2 (fun i' _ hc => by omega)).1 (by norm_num)
      (by simpa using live2 0 (Or.inl rfl))
    exact this
  · have := ((hA 1 (by norm_num) (bottom i + h) (by omega)).2 (fun i' _ hc => by omega)).1 (by norm_num)
      (by simpa using live2 h (Or.inr rfl))
    exact this

theorem plotkinCore {ι κ α : Type} [Fintype α] [DecidableEq α] [DecidableEq ι]
    (I : Finset ι) (U : Finset κ) (code : ι → κ → α) (hh : Nat)
    (hd : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → hh ≤ (U.filter (fun u => code i u ≠ code j u)).card) :
    I.card * (Fintype.card α * hh) ≤
      Fintype.card α * hh + I.card * ((Fintype.card α - 1) * U.card) := by
  set q := Fintype.card α
  set N := I.card

  have perU : ∀ u ∈ U, q * (∑ i ∈ I, ∑ j ∈ I, (if code i u ≠ code j u then 1 else 0 : Nat))
      ≤ (q-1) * (N*N) := by
    intro u _
    set S := ∑ i ∈ I, ∑ j ∈ I, (if code i u ≠ code j u then 1 else 0 : Nat)
    set E := ∑ i ∈ I, ∑ j ∈ I, (if code i u = code j u then 1 else 0 : Nat)
    have hSE : S + E = N*N := by
      simp only [S, E, ← Finset.sum_add_distrib]
      have : ∀ i ∈ I, ∀ j ∈ I, ((if code i u ≠ code j u then 1 else 0 : Nat) +
          (if code i u = code j u then 1 else 0)) = 1 := by
        intro i _ j _; by_cases hc : code i u = code j u <;> simp [hc]
      rw [Finset.sum_congr rfl (fun i hi => Finset.sum_congr rfl (fun j hj => this i hi j hj))]
      simp [N]
    set cnt : α → Nat := fun a => (I.filter (fun j => code j u = a)).card
    have hE : E = ∑ a, cnt a ^ 2 := by
      have h1 : E = ∑ i ∈ I, cnt (code i u) := by
        simp only [E, cnt]
        refine Finset.sum_congr rfl (fun i _ => ?_)
        rw [Finset.card_filter]
        refine Finset.sum_congr rfl (fun j _ => ?_)
        by_cases hc : code i u = code j u <;> simp [hc, eq_comm]
      rw [h1, ← Finset.sum_fiberwise I (fun i => code i u)]
      refine Finset.sum_congr rfl (fun a _ => ?_)
      rw [Finset.sum_congr rfl (fun i hi => show cnt (code i u) = cnt a by rw [(Finset.mem_filter.1 hi).2])]
      simp [cnt, sq]
    have hN : N = ∑ a, cnt a := by
      simp only [N, cnt]
      exact Finset.card_eq_sum_card_fiberwise (fun i _ => Finset.mem_univ _)
    have hCS : (∑ a, cnt a) ^ 2 ≤ q * ∑ a, cnt a ^ 2 := by
      have := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset α)) (f := cnt)
      simpa [q] using this
    rw [← hN, ← hE] at hCS
    have h2 : q * S + q * E = q * (N*N) := by rw [← mul_add, hSE]
    have h3 : (q-1) * (N*N) = q*(N*N) - N*N := by rw [Nat.sub_mul, one_mul]
    rw [h3]; rw [sq] at hCS; omega
  have hsum : ∑ i ∈ I, ∑ j ∈ I, (U.filter (fun u => code i u ≠ code j u)).card
      = ∑ u ∈ U, ∑ i ∈ I, ∑ j ∈ I, (if code i u ≠ code j u then 1 else 0 : Nat) := by
    simp only [Finset.card_filter]
    rw [Finset.sum_congr rfl (fun i _ => Finset.sum_comm)]
    exact Finset.sum_comm
  have upper : q * ∑ i ∈ I, ∑ j ∈ I, (U.filter (fun u => code i u ≠ code j u)).card
      ≤ U.card * ((q-1) * (N*N)) := by
    rw [hsum, Finset.mul_sum]
    calc _ ≤ ∑ u ∈ U, (q-1) * (N*N) := Finset.sum_le_sum perU
      _ = _ := by simp
  have lower : N * ((N-1) * hh) ≤ ∑ i ∈ I, ∑ j ∈ I, (U.filter (fun u => code i u ≠ code j u)).card := by
    have : ∀ i ∈ I, (N-1) * hh ≤ ∑ j ∈ I, (U.filter (fun u => code i u ≠ code j u)).card := by
      intro i hi
      calc (N-1) * hh = ∑ j ∈ I.erase i, hh := by simp [Finset.card_erase_of_mem hi, N]
        _ ≤ ∑ j ∈ I.erase i, (U.filter (fun u => code i u ≠ code j u)).card := by
          apply Finset.sum_le_sum; intro j hj
          exact hd i hi j (Finset.mem_of_mem_erase hj) (Finset.ne_of_mem_erase hj).symm
        _ ≤ _ := Finset.sum_le_sum_of_subset (Finset.erase_subset _ _)
    calc N * ((N-1) * hh) = ∑ i ∈ I, (N-1) * hh := by simp [N]
      _ ≤ _ := Finset.sum_le_sum this
  rcases Nat.eq_zero_or_pos N with h0 | hpos
  · rw [h0]; simp
  have key : N * (q * ((N-1) * hh)) ≤ N * (U.card * ((q-1) * N)) := by
    have := le_trans (Nat.mul_le_mul_left q lower) upper
    calc N * (q * ((N-1) * hh)) = q * (N * ((N-1) * hh)) := by ring
      _ ≤ _ := this
      _ = _ := by ring
  have key2 := Nat.le_of_mul_le_mul_left key hpos
  obtain ⟨M, hM⟩ : ∃ M, N = M + 1 := ⟨N-1, by omega⟩
  rw [hM] at key2 ⊢
  simp only [Nat.add_sub_cancel] at key2
  nlinarith [key2]

theorem codeBounds (D q R hh : Nat) (hq : 2 ≤ q) (hR : 0 < R) (h0 : 0 < hh) (h3 : hh ≤ R)
    (code : Fin D → Fin R → Fin q)
    (hd : ∀ i j : Fin D, i ≠ j →
      hh ≤ ((Finset.univ : Finset (Fin R)).filter (fun u => code i u ≠ code j u)).card) :
    D ≤ q^R ∧ ((q-1)*R ≤ q*hh → D ≤ q*R) ∧ ((q-1)*R < q*hh → D*(q*hh-(q-1)*R) ≤ q*hh) := by
  have inj : Function.Injective code := by
    intro i j hij
    by_contra hne
    have := hd i j hne
    rw [hij] at this
    simp at this; omega
  have full := plotkinCore (Finset.univ : Finset (Fin D)) (Finset.univ : Finset (Fin R)) code hh
    (fun i _ j _ hij => hd i j hij)
  simp only [Finset.card_univ, Fintype.card_fin] at full
  have strict : (q-1)*R < q*hh → D*(q*hh-(q-1)*R) ≤ q*hh := by
    intro hlt
    rw [Nat.mul_sub]
    have : D * ((q - 1) * R) ≤ D * (q * hh) := Nat.mul_le_mul_left _ hlt.le
    omega
  refine ⟨?_, ?_, strict⟩
  · have := Fintype.card_le_of_injective code inj
    simpa using this
  · intro hle
    rcases Nat.lt_or_ge ((q-1)*R) (q*hh) with hlt | hge
    · have h1 := strict hlt
      have h2 : 1 ≤ q*hh-(q-1)*R := by omega
      calc D ≤ D*(q*hh-(q-1)*R) := Nat.le_mul_of_pos_right _ h2
        _ ≤ q*hh := h1
        _ ≤ q*R := Nat.mul_le_mul_left _ h3
    · have heq : (q-1)*R = q*hh := le_antisymm hle hge

      set u0 : Fin R := ⟨0, hR⟩
      have fiber : ∀ a : Fin q,
          ((Finset.univ : Finset (Fin D)).filter (fun i => code i u0 = a)).card ≤ R := by
        intro a
        have := plotkinCore ((Finset.univ : Finset (Fin D)).filter (fun i => code i u0 = a))
          ((Finset.univ : Finset (Fin R)).erase u0) code hh (by
            intro i hi j hj hij
            have hi' := (Finset.mem_filter.1 hi).2
            have hj' := (Finset.mem_filter.1 hj).2
            have e : ((Finset.univ : Finset (Fin R)).erase u0).filter (fun u => code i u ≠ code j u)
                = (Finset.univ : Finset (Fin R)).filter (fun u => code i u ≠ code j u) := by
              ext u
              simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true, true_and]
              constructor
              · exact fun h => h.2
              · intro h; refine ⟨?_, h⟩
                rintro rfl; exact h (hi'.trans hj'.symm)
            rw [e]; exact hd i j hij)
        simp only [Fintype.card_fin, Finset.card_erase_of_mem (Finset.mem_univ _),
          Finset.card_univ] at this
        set c := ((Finset.univ : Finset (Fin D)).filter (fun i => code i u0 = a)).card

        have e2 : (q-1)*(R-1) + (q-1) = q*hh := by
          rw [← heq, ← Nat.mul_add_one]; congr 1; omega
        have h4 : c * (q-1) ≤ (q-1)*R := by
          have : c*(q*hh) = c*((q-1)*(R-1)) + c*(q-1) := by rw [← e2, Nat.mul_add]
          omega
        have hq1 : 0 < q - 1 := by omega
        have : c * (q-1) ≤ R * (q-1) := by linarith [h4, Nat.mul_comm R (q-1)]
        exact Nat.le_of_mul_le_mul_right this hq1
      have hsum := Finset.card_eq_sum_card_fiberwise (s := (Finset.univ : Finset (Fin D)))
        (t := (Finset.univ : Finset (Fin q))) (f := fun i => code i u0) (fun i _ => Finset.mem_univ _)
      simp only [Finset.card_univ, Fintype.card_fin] at hsum
      calc D = _ := hsum
        _ ≤ ∑ _a : Fin q, R := Finset.sum_le_sum (fun a _ => fiber a)
        _ = q*R := by simp

theorem chooseMono (p s0 s : Nat) (h1 : s0 ≤ s) (h2 : s ≤ p - s0) :
    Nat.choose p s0 ≤ Nat.choose p s := by
  have half : ∀ t, s0 ≤ t → t ≤ p/2 → Nat.choose p s0 ≤ Nat.choose p t := by
    intro t ht1 ht2
    induction t, ht1 using Nat.le_induction with
    | base => exact le_rfl
    | succ t ht ih =>
      exact le_trans (ih (by omega)) (Nat.choose_le_succ_of_lt_half_left (by omega))
  rcases le_or_gt s (p/2) with hs | hs
  · exact half s h1 hs
  · rw [← Nat.choose_symm (show s ≤ p by omega)]
    exact half (p - s) (by omega) (by omega)

theorem findCut {p : Nat} (hp : 2 ≤ p) (cuts : Finset (Finset (Fin p)))
    (hne : ∀ S ∈ cuts, S.Nonempty)
    (hsplit : ∀ S ∈ cuts, 2 ≤ S.card → ∃ L ∈ cuts, ∃ R ∈ cuts, Disjoint L R ∧ L ∪ R = S) :
    ∀ n, ∀ U ∈ cuts, U.card = n → (p+2)/3 ≤ n → n ≤ p →
      ∃ S ∈ cuts, (p+2)/3 ≤ S.card ∧ S.card ≤ p - (p+2)/3 := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro U hU hc h1 h2
    by_cases hsm : n ≤ p - (p+2)/3
    · exact ⟨U, hU, by omega, by omega⟩
    obtain ⟨L, hL, M, hM, hdis, hunion⟩ := hsplit U hU (by omega)
    have hcard : L.card + M.card = n := by rw [← hc, ← hunion, Finset.card_union_of_disjoint hdis]
    have hLp := (hne L hL).card_pos
    have hMp := (hne M hM).card_pos
    rcases Nat.le_total M.card L.card with hle | hle
    · exact ih L.card (by omega) L hL rfl (by omega) (by omega)
    · exact ih M.card (by omega) M hM rfl (by omega) (by omega)

theorem determined {p q R : Nat} (cuts : Finset (Finset (Fin p)))
    (hne : ∀ S ∈ cuts, S.Nonempty)
    (hlam : ∀ S ∈ cuts, ∀ T ∈ cuts, S ⊆ T ∨ T ⊆ S ∨ Disjoint S T)
    (hsplit : ∀ S ∈ cuts, 2 ≤ S.card → ∃ L ∈ cuts, ∃ R ∈ cuts, Disjoint L R ∧ L ∪ R = S)
    (msg : Fin R → Finset (Fin p) → (Fin p → Fin p) → Fin q)
    (loc : ∀ j, ∀ S ∈ cuts, ∀ x y : Fin p → Fin p, (∀ i ∈ S, x i = y i) → msg j S x = msg j S y)
    (join : ∀ j, ∀ L ∈ cuts, ∀ M ∈ cuts, ∀ U ∈ cuts, Disjoint L M → L ∪ M = U →
      ∃ op : Fin q → Fin q → Fin q, ∀ x, msg j U x = op (msg j L x) (msg j M x))
    (S : Finset (Fin p)) (hS : S ∈ cuts) (j : Fin R) (x y : Fin p → Fin p)
    (hxy : msg j S x = msg j S y) :
    ∀ n, ∀ U ∈ cuts, U.card = n → S ⊆ U → (∀ v ∈ U, v ∉ S → x v = y v) →
      msg j U x = msg j U y := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro U hU hc hSU hout
    by_cases hEq : U = S
    · subst hEq; exact hxy
    have hssub : S ⊂ U := Finset.ssubset_iff_subset_ne.2 ⟨hSU, fun h => hEq h.symm⟩
    have hlt := Finset.card_lt_card hssub
    have hSp := (hne S hS).card_pos
    obtain ⟨L, hL, M, hM, hdis, hunion⟩ := hsplit U hU (by omega)
    obtain ⟨op, hop⟩ := join j L hL M hM U hU hdis hunion
    have hLU : L ⊆ U := hunion ▸ Finset.subset_union_left
    have hMU : M ⊆ U := hunion ▸ Finset.subset_union_right
    have hcard : L.card + M.card = n := by rw [← hc, ← hunion, Finset.card_union_of_disjoint hdis]
    have hLp := (hne L hL).card_pos
    have hMp := (hne M hM).card_pos

    have side : S ⊆ L ∨ S ⊆ M := by
      by_cases dM : Disjoint S M
      · left
        intro v hv
        have : v ∈ L ∪ M := hunion ▸ hSU hv
        rcases Finset.mem_union.1 this with h | h
        · exact h
        · exact absurd h (Finset.disjoint_left.1 dM hv)
      by_cases dL : Disjoint S L
      · right
        intro v hv
        have : v ∈ L ∪ M := hunion ▸ hSU hv
        rcases Finset.mem_union.1 this with h | h
        · exact absurd h (Finset.disjoint_left.1 dL hv)
        · exact h
      rcases hlam S hS L hL with h | h | h
      · exact Or.inl h
      · rcases hlam S hS M hM with h' | h' | h'
        · exact Or.inr h'
        · exfalso; apply hEq
          apply Finset.Subset.antisymm _ hSU
          rw [← hunion]; exact Finset.union_subset h h'
        · exact absurd h' dM
      · exact absurd h dL
    rw [hop x, hop y]
    rcases side with h | h
    · have e1 : msg j L x = msg j L y :=
        ih L.card (by omega) L hL rfl h (fun v hv hvS => hout v (hLU hv) hvS)
      have e2 : msg j M x = msg j M y := loc j M hM x y (fun v hv => by
        apply hout v (hMU hv)
        intro hvS
        exact Finset.disjoint_left.1 hdis (h hvS) hv)
      rw [e1, e2]
    · have e1 : msg j M x = msg j M y :=
        ih M.card (by omega) M hM rfl h (fun v hv hvS => hout v (hMU hv) hvS)
      have e2 : msg j L x = msg j L y := loc j L hL x y (fun v hv => by
        apply hout v (hLU hv)
        intro hvS
        exact Finset.disjoint_right.1 hdis (h hvS) hv)
      rw [e1, e2]

theorem wordFor {p : Nat} (S A : Finset (Fin p)) (hc : A.card = S.card) :
    ∃ w : Fin p → Fin p, Function.Surjective w ∧ ∀ v, (v ∈ S ↔ w v ∈ A) := by
  have c1 : Fintype.card {v // v ∈ S} = Fintype.card {v // v ∈ A} := by simp [hc]
  have c2 : Fintype.card {v // ¬ v ∈ S} = Fintype.card {v // ¬ v ∈ A} := by
    rw [Fintype.card_subtype_compl, Fintype.card_subtype_compl]; simp [hc]
  obtain e := Fintype.equivOfCardEq c1
  obtain f := Fintype.equivOfCardEq c2
  refine ⟨fun v => if h : v ∈ S then (e ⟨v, h⟩).1 else (f ⟨v, h⟩).1, ?_, ?_⟩
  · intro t
    by_cases ht : t ∈ A
    · refine ⟨(e.symm ⟨t, ht⟩).1, ?_⟩
      have hm := (e.symm ⟨t, ht⟩).2
      simp only [hm]
      simp
    · refine ⟨(f.symm ⟨t, ht⟩).1, ?_⟩
      have hm := (f.symm ⟨t, ht⟩).2
      simp only [hm]
      simp
  · intro v
    by_cases hv : v ∈ S
    · simp only [hv, true_iff]; exact (e ⟨v, hv⟩).2
    · simp only [hv, false_iff]; exact (f ⟨v, hv⟩).2

theorem embChoose (p s : Nat) (h1 : (p+2)/3 ≤ s) (h2 : s ≤ p - (p+2)/3) :
    ∃ f : Fin (Nat.choose p ((p+2)/3)) → Finset (Fin p), Function.Injective f ∧ ∀ i, (f i).card = s := by
  have hcardle : Fintype.card (Fin (Nat.choose p ((p+2)/3))) ≤
      Fintype.card (Finset.powersetCard s (Finset.univ : Finset (Fin p))) := by
    rw [Fintype.card_coe, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin,
      Fintype.card_fin]
    exact chooseMono p _ _ h1 h2
  obtain ⟨emb⟩ := Function.Embedding.nonempty_of_card_le hcardle
  refine ⟨fun i => (emb i).1, fun i j h => emb.injective (Subtype.ext h), fun i => ?_⟩
  exact (Finset.mem_powersetCard.1 (emb i).2).2

open Classical in
theorem fooling {p q R hh : Nat} (hp : 2 ≤ p) (cuts : Finset (Finset (Fin p)))
    (hroot : (Finset.univ : Finset (Fin p)) ∈ cuts)
    (hne : ∀ S ∈ cuts, S.Nonempty)
    (hlam : ∀ S ∈ cuts, ∀ T ∈ cuts, S ⊆ T ∨ T ⊆ S ∨ Disjoint S T)
    (hsplit : ∀ S ∈ cuts, 2 ≤ S.card → ∃ L ∈ cuts, ∃ R ∈ cuts, Disjoint L R ∧ L ∪ R = S)
    (msg : Fin R → Finset (Fin p) → (Fin p → Fin p) → Fin q)
    (loc : ∀ j, ∀ S ∈ cuts, ∀ x y : Fin p → Fin p, (∀ i ∈ S, x i = y i) → msg j S x = msg j S y)
    (join : ∀ j, ∀ L ∈ cuts, ∀ M ∈ cuts, ∀ U ∈ cuts, Disjoint L M → L ∪ M = U →
      ∃ op : Fin q → Fin q → Fin q, ∀ x, msg j U x = op (msg j L x) (msg j M x))
    (accept : Fin R → Fin q → Prop)
    (hacc : ∀ x : Fin p → Fin p,
      (Function.Surjective x →
        ((Finset.univ : Finset (Fin R)).filter (fun j => accept j (msg j Finset.univ x))).card = 0) ∧
      (¬ Function.Surjective x →
        hh ≤ ((Finset.univ : Finset (Fin R)).filter (fun j => accept j (msg j Finset.univ x))).card)) :
    ∃ code : Fin (Nat.choose p ((p+2)/3)) → Fin R → Fin q, ∀ i j, i ≠ j →
      hh ≤ ((Finset.univ : Finset (Fin R)).filter (fun u => code i u ≠ code j u)).card := by
  obtain ⟨S, hS, hs1, hs2⟩ := findCut hp cuts hne hsplit p Finset.univ hroot (by simp) (by omega) le_rfl
  obtain ⟨emb, hinj, hcard⟩ := embChoose p S.card hs1 hs2
  have hw : ∀ A : Finset (Fin p), A.card = S.card →
      ∃ w : Fin p → Fin p, Function.Surjective w ∧ ∀ v, (v ∈ S ↔ w v ∈ A) :=
    fun A hA => wordFor S A hA
  choose W hWs hWm using hw
  refine ⟨fun i u => msg u S (W (emb i) (hcard i)), ?_⟩
  intro i j hij
  have hAB : emb i ≠ emb j := fun h => hij (hinj h)
  have hAc := hcard i
  have hBc := hcard j
  set A := emb i
  set B := emb j
  obtain ⟨t, htB, htA⟩ : ∃ t, t ∈ B ∧ t ∉ A := by
    by_contra hcon
    push Not at hcon
    exact hAB (Finset.eq_of_subset_of_card_le hcon (by omega)).symm
  set z : Fin p → Fin p := fun v => if v ∈ S then W A hAc v else W B hBc v
  have hz : ¬ Function.Surjective z := by
    intro hsur
    obtain ⟨v, hv⟩ := hsur t
    by_cases hvS : v ∈ S
    · simp only [z, hvS, ite_true] at hv
      exact htA (hv ▸ (hWm A hAc v).1 hvS)
    · simp only [z, hvS, ite_false] at hv
      exact hvS ((hWm B hBc v).2 (hv ▸ htB))
  refine le_trans ((hacc z).2 hz) (Finset.card_le_card ?_)
  intro u hu
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
  intro hcode
  have e1 : msg u S z = msg u S (W A hAc) := loc u S hS _ _ (fun v hv => by simp [z, hv])
  have e2 : msg u S z = msg u S (W B hBc) := e1.trans hcode
  have e3 : msg u Finset.univ z = msg u Finset.univ (W B hBc) :=
    determined cuts hne hlam hsplit msg loc join S hS u z (W B hBc) e2 p Finset.univ hroot (by simp)
      (Finset.subset_univ _) (fun v _ hvS => by simp [z, hvS])
  have h0 := (hacc (W B hBc)).1 (hWs B hBc)
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff] at h0
  exact h0 (Finset.mem_univ u) (e3 ▸ hu)

end PEqualNP.Outside.L_lib_2838

theorem PEqualNP.Outside.L_lib_2838 :
letI : ∀ Q : Prop, Decidable Q := Classical.propDecidable
∀ k : Nat,
  let n := k+1
  let p := 2*n
  let m := p
  let V := Fin m
  let h := 3*n
  let bottom := fun (i : Nat) => 1+i*(h+1)
  let fits := fun (holes : Nat) (names : Nat → Nat) =>
    let Y := bottom holes
    let live := fun (x y : Nat) => ∀ i < holes, ¬ (x=2 ∧ bottom i < y ∧ y < bottom i+h)
    let step := fun (a b : Fin 3) => if (a.val+1) % 3 = b.val then (1 : Int) else -1
    let ok := fun (f : Fin 5 → Fin (Y+1) → Fin 3) (name : Nat → Nat) (t : Nat) =>
      let c := fun (x y : Nat) => f (Fin.ofNat 5 x) (Fin.ofNat (Y+1) y)
      (∀ x ≤ 4, ∀ y ≤ Y,
        (¬ live x y → c x y = 0) ∧
        (live x y → (x < 4 → live (x+1) y → c x y ≠ c (x+1) y) ∧
          (y < Y → live x (y+1) → c x y ≠ c x (y+1)))) ∧
      (∀ x ≤ 4, x ≠ 2 →
        let b : Fin 3 := if x=0 ∨ x=4 then 1 else 0
        let u : Fin 3 := if x=0 ∨ x=4 then 0 else 1
        c x 0 = u ∧ c x Y = b ∧ ∀ i < holes, c x (bottom i) = b ∧ c x (bottom i+h) = u) ∧
      (∀ i < holes,
        let y := bottom i
        let rise :=
          (∑ x ∈ Finset.range 2, (step (c (1+x) y) (c (2+x) y) -
            step (c (1+x) (y+h)) (c (2+x) (y+h)))) +
          (∑ j ∈ Finset.range h, (step (c 3 (y+j)) (c 3 (y+j+1)) -
            step (c 1 (y+j)) (c 1 (y+j+1))))
        rise % (6*(p : Int)) = (6*((n : Int) - (name i : Int) + (t : Int))) % (6*(p : Int)))
    ∃ (f : Fin 5 → Fin (Y+1) → Fin 3) (t : Fin p), ok f names t.val
  let Cut := Finset V
  let tree := fun (cuts : Finset Cut) =>
    (Finset.univ : Cut) ∈ cuts ∧ (∀ S ∈ cuts, S.Nonempty) ∧
    (∀ S ∈ cuts, ∀ T ∈ cuts, S ⊆ T ∨ T ⊆ S ∨ Disjoint S T) ∧
    (∀ S ∈ cuts, 2 ≤ S.card → ∃ L ∈ cuts, ∃ R ∈ cuts, Disjoint L R ∧ L ∪ R = S)
  let F := fun (x : V → Fin p) => fits m (fun i => (x (Fin.ofNat m i)).val)
  let D := Nat.choose p ((p+2)/3)
  ∀ q R h : Nat, 2 ≤ q → 0 < R → 0 < h → h ≤ R →
  ∀ cuts : Finset Cut, tree cuts →
  ∀ msg : Fin R → Cut → (V → Fin p) → Fin q,
    (∀ j, ∀ S ∈ cuts, ∀ x y : V → Fin p, (∀ i ∈ S, x i = y i) → msg j S x = msg j S y) →
    (∀ j, ∀ L ∈ cuts, ∀ M ∈ cuts, ∀ U ∈ cuts, Disjoint L M → L ∪ M = U →
      ∃ op : Fin q → Fin q → Fin q, ∀ x, msg j U x = op (msg j L x) (msg j M x)) →
  ∀ accept : Fin R → Fin q → Prop,
    (∀ x : V → Fin p,
      let wins := (Finset.univ : Finset (Fin R)).filter (fun j => accept j (msg j Finset.univ x))
      (¬ F x → wins.card = 0) ∧ (F x → h ≤ wins.card)) →
    (∃ code : Fin D → Fin R → Fin q, ∀ i j : Fin D, i ≠ j →
      h ≤ ((Finset.univ : Finset (Fin R)).filter (fun u => code i u ≠ code j u)).card) ∧
    D ≤ q^R ∧
    ((q-1)*R ≤ q*h → D ≤ q*R) ∧
    ((q-1)*R < q*h → D*(q*h-(q-1)*R) ≤ q*h) := by
  intro k n p m V h bottom fits Cut tree F D q R hh hq hR h0 hle cuts htree msg loc join accept hacc
  obtain ⟨hroot, hne, hlam, hsplit⟩ := htree
  have hp : 2 ≤ 2*(k+1) := by omega
  have hFiff : ∀ x : Fin (2*(k+1)) → Fin (2*(k+1)), F x ↔ ¬ Function.Surjective x := by
    intro x
    constructor
    · intro hFx hs
      obtain ⟨t, ht, hmiss⟩ := PEqualNP.Outside.L_lib_2838.fitsMiss k _ hFx
      obtain ⟨v, hv⟩ := hs ⟨t, ht⟩
      apply hmiss v.val v.isLt
      have e : (Fin.ofNat (2*(k+1)) v.val : Fin (2*(k+1))) = v := by
        apply Fin.ext; simp [Fin.val_ofNat, Nat.mod_eq_of_lt v.isLt]
      show (x (Fin.ofNat (2*(k+1)) v.val)).val = t
      rw [e, hv]
    · intro hs
      have : ∃ t : Fin (2*(k+1)), ∀ v, x v ≠ t := by
        by_contra hc
        push Not at hc
        exact hs (fun t => by obtain ⟨v, hv⟩ := hc t; exact ⟨v, hv⟩)
      obtain ⟨t, ht⟩ := this
      exact PEqualNP.Outside.L_lib_2838.fitsOfMiss k _ t.val t.isLt
        (fun i _ => (x (Fin.ofNat (2*(k+1)) i)).isLt)
        (fun i _ e => ht _ (Fin.ext e))
  have hsplit' : ∀ S ∈ cuts, 2 ≤ S.card →
      ∃ L ∈ cuts, ∃ R ∈ cuts, Disjoint L R ∧ L ∪ R = S := by
    intro S hS h2
    obtain ⟨L, hL, R', hR', hd, hu⟩ := hsplit S hS h2
    exact ⟨L, hL, R', hR', hd, by convert hu⟩
  have join' : ∀ j, ∀ L ∈ cuts, ∀ M ∈ cuts, ∀ U ∈ cuts, Disjoint L M → L ∪ M = U →
      ∃ op : Fin q → Fin q → Fin q, ∀ x, msg j U x = op (msg j L x) (msg j M x) := by
    intro j L hL M hM U hU hd hu
    exact join j L hL M hM U hU hd (by convert hu)
  obtain ⟨code, hcode⟩ := PEqualNP.Outside.L_lib_2838.fooling (p := 2*(k+1)) (hh := hh) hp cuts
    hroot hne hlam hsplit' msg loc join' accept (fun x => by
      have := hacc x
      rw [hFiff x] at this
      simp only [not_not] at this
      exact ⟨this.1, this.2⟩)
  have cb := PEqualNP.Outside.L_lib_2838.codeBounds _ q R hh hq hR h0 hle code hcode
  refine ⟨⟨code, fun i j hij => ?_⟩, cb.1, cb.2.1, cb.2.2⟩
  convert hcode i j hij
