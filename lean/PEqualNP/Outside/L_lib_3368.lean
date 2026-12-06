import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_3368

open Classical

lemma pi_filter_eq {α : Type} [DecidableEq α] {q : Nat} (P : Fin q → Finset α) (i : Fin q) (w : α)
    (hw : w ∈ P i) :
    (Fintype.piFinset P).filter (fun a => a i = w) = Fintype.piFinset (Function.update P i {w}) := by
  ext a
  simp only [Finset.mem_filter, Fintype.mem_piFinset]
  constructor
  · rintro ⟨h1, h2⟩ j
    by_cases hj : j = i
    · subst hj; simp [h2]
    · rw [Function.update_of_ne hj]; exact h1 j
  · intro h
    have hi := h i
    simp only [Function.update_self, Finset.mem_singleton] at hi
    refine ⟨fun j => ?_, hi⟩
    by_cases hj : j = i
    · subst hj; rw [hi]; exact hw
    · have := h j; rwa [Function.update_of_ne hj] at this

lemma pi_fiber {α : Type} [DecidableEq α] {q : Nat} (P : Fin q → Finset α) (i : Fin q) (w : α)
    (hw : w ∈ P i) :
    ((Fintype.piFinset P).filter (fun a => a i = w)).card * (P i).card =
      (Fintype.piFinset P).card := by
  rw [pi_filter_eq P i w hw, Fintype.card_piFinset, Fintype.card_piFinset]
  have h1 : (fun j => (Function.update P i {w} j).card) =
      Function.update (fun j => (P j).card) i 1 := by
    funext j
    by_cases hj : j = i
    · subst hj; simp
    · simp [Function.update_of_ne hj]
  rw [h1, Finset.prod_update_of_mem (Finset.mem_univ i), one_mul,
    ← Finset.prod_erase_mul _ _ (Finset.mem_univ i)]
  congr 1
  apply Finset.prod_congr _ (fun _ _ => rfl)
  ext j; simp

lemma sum_card_filter_swap {A B : Type} (s : Finset A) (t : Finset B) (R : A → B → Prop)
    [∀ a, DecidablePred (R a)] [∀ b, DecidablePred (fun a => R a b)] :
    s.sum (fun a => (t.filter (fun b => R a b)).card) =
      t.sum (fun b => (s.filter (fun a => R a b)).card) := by
  simp only [Finset.card_filter]
  exact Finset.sum_comm

lemma exists_good (q n m : Nat) (z : Fin n → Fin q) (G : SimpleGraph (Fin n))
    (M : Finset (Fin n × Fin n))
    (hM : ∀ e, e ∈ M ↔ (e.1 < e.2 ∧ z e.1 ≠ z e.2 ∧ ¬G.Adj e.1 e.2))
    (P : Fin q → Finset (Fin n)) (hP : ∀ i v, v ∈ P i ↔ z v = i) (hPm : ∀ i, m ≤ (P i).card)
    (ht : 3 * M.card < m ^ 2) :
    ∃ a : Fin q → Fin n, (∀ i, z (a i) = i) ∧ (∀ i j, i ≠ j → G.Adj (a i) (a j)) ∧
      ((Finset.univ : Finset (Fin n × Fin n)).filter
        (fun e => z e.1 ≠ z e.2 ∧ ¬G.Adj e.1 e.2 ∧ a (z e.2) = e.2)).card < m := by
  have hm : 0 < m := by
    rcases Nat.eq_zero_or_pos m with h | h
    · subst h; simp at ht
    · exact h
  let T := Fintype.piFinset P
  have hT : ∀ a, a ∈ T ↔ ∀ i, z (a i) = i := by
    intro a; simp only [T, Fintype.mem_piFinset, hP]
  have hTpos : 0 < T.card := by
    rw [Fintype.card_piFinset]
    apply Finset.prod_pos
    intro i _; have := hPm i; omega
  let O := (Finset.univ : Finset (Fin n × Fin n)).filter (fun e => z e.1 ≠ z e.2 ∧ ¬G.Adj e.1 e.2)
  have hO : O.card ≤ 2 * M.card := by
    have hsub : O ⊆ M ∪ M.image Prod.swap := by
      intro e he
      simp only [O, Finset.mem_filter, Finset.mem_univ, true_and] at he
      have hne : e.1 ≠ e.2 := fun h => he.1 (by rw [h])
      rcases lt_or_gt_of_ne hne with h | h
      · exact Finset.mem_union_left _ ((hM e).2 ⟨h, he.1, he.2⟩)
      · apply Finset.mem_union_right
        refine Finset.mem_image.2 ⟨e.swap, (hM _).2 ⟨h, fun h' => he.1 h'.symm,
          fun h' => he.2 h'.symm⟩, by simp⟩
    calc O.card ≤ (M ∪ M.image Prod.swap).card := Finset.card_le_card hsub
      _ ≤ M.card + (M.image Prod.swap).card := Finset.card_union_le _ _
      _ ≤ M.card + M.card := by have := Finset.card_image_le (s := M) (f := Prod.swap); omega
      _ = 2 * M.card := by ring
  let inner := fun a : Fin q → Fin n => (M.filter (fun e => a (z e.1) = e.1 ∧ a (z e.2) = e.2)).card
  let miss := fun a : Fin q → Fin n => (O.filter (fun e => a (z e.2) = e.2)).card
  have hinner : T.sum (fun a => m ^ 2 * inner a) ≤ M.card * T.card := by
    rw [← Finset.mul_sum]
    simp only [inner]
    rw [sum_card_filter_swap T M (fun a e => a (z e.1) = e.1 ∧ a (z e.2) = e.2), Finset.mul_sum]
    calc M.sum (fun e => m ^ 2 * (T.filter (fun a => a (z e.1) = e.1 ∧ a (z e.2) = e.2)).card)
        ≤ M.sum (fun _ => T.card) := by
          apply Finset.sum_le_sum
          intro e he
          have he' := (hM e).1 he
          have h1 : e.1 ∈ P (z e.1) := (hP _ _).2 rfl
          have h2 : e.2 ∈ Function.update P (z e.1) {e.1} (z e.2) := by
            rw [Function.update_of_ne (Ne.symm he'.2.1)]; exact (hP _ _).2 rfl
          have hf1 := pi_fiber P (z e.1) e.1 h1
          have hf2 := pi_fiber (Function.update P (z e.1) {e.1}) (z e.2) e.2 h2
          rw [← pi_filter_eq P (z e.1) e.1 h1, Finset.filter_filter,
            Function.update_of_ne (Ne.symm he'.2.1)] at hf2
          have hc1 := hPm (z e.1)
          have hc2 := hPm (z e.2)
          set X := (T.filter (fun a => a (z e.1) = e.1 ∧ a (z e.2) = e.2)).card
          have hfx : X * (P (z e.2)).card * (P (z e.1)).card = T.card := by
            rw [← hf1, ← hf2]
          rw [← hfx, sq]
          calc m * m * X ≤ (P (z e.2)).card * (P (z e.1)).card * X := by
                apply Nat.mul_le_mul_right; exact Nat.mul_le_mul hc2 hc1
            _ = X * (P (z e.2)).card * (P (z e.1)).card := by ring
      _ = M.card * T.card := by rw [Finset.sum_const, smul_eq_mul]
  have hmiss : T.sum (fun a => m * miss a) ≤ 2 * M.card * T.card := by
    rw [← Finset.mul_sum]
    simp only [miss]
    rw [sum_card_filter_swap T O (fun a e => a (z e.2) = e.2), Finset.mul_sum]
    calc O.sum (fun e => m * (T.filter (fun a => a (z e.2) = e.2)).card)
        ≤ O.sum (fun _ => T.card) := by
          apply Finset.sum_le_sum
          intro e _
          have hf1 := pi_fiber P (z e.2) e.2 ((hP _ _).2 rfl)
          have hc := hPm (z e.2)
          rw [← hf1, mul_comm]
          exact Nat.mul_le_mul_left _ hc
      _ = O.card * T.card := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ 2 * M.card * T.card := Nat.mul_le_mul_right _ hO
  have hlt : T.sum (fun a => m ^ 2 * inner a + m * miss a) < T.sum (fun _ => m ^ 2) := by
    rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul]
    have : 3 * M.card * T.card < m ^ 2 * T.card := Nat.mul_lt_mul_of_pos_right ht hTpos
    nlinarith
  obtain ⟨a, haT, ha⟩ := Finset.exists_lt_of_sum_lt hlt
  have hza := (hT a).1 haT
  have hin : inner a = 0 := by
    by_contra h
    have : 1 ≤ inner a := Nat.one_le_iff_ne_zero.2 h
    nlinarith
  refine ⟨a, hza, ?_, ?_⟩
  · intro i j hij
    by_contra hadj
    have hne : a i ≠ a j := fun h => hij (by rw [← hza i, ← hza j, h])
    have hpos : 0 < inner a := by
      apply Finset.card_pos.2
      rcases lt_or_gt_of_ne hne with h | h
      · refine ⟨(a i, a j), Finset.mem_filter.2 ⟨(hM _).2 ⟨h, ?_, hadj⟩, ?_⟩⟩
        · simp [hza, hij]
        · simp [hza]
      · refine ⟨(a j, a i), Finset.mem_filter.2 ⟨(hM _).2 ⟨h, ?_, fun h' => hadj h'.symm⟩, ?_⟩⟩
        · simp [hza, Ne.symm hij]
        · simp [hza]
    omega
  · have h2 : m * miss a < m * m := by nlinarith
    have h3 := Nat.lt_of_mul_lt_mul_left h2
    have : miss a = ((Finset.univ : Finset (Fin n × Fin n)).filter
        (fun e => z e.1 ≠ z e.2 ∧ ¬G.Adj e.1 e.2 ∧ a (z e.2) = e.2)).card := by
      simp only [miss, O, Finset.filter_filter, and_assoc]
    omega

lemma balanced_le (q h : Nat) (hq : 1 ≤ q) (hh : Fin q → Nat) (hs : Finset.univ.sum hh = h) :
    (h % q) * (h / q + 1) ^ 2 + (q - h % q) * (h / q) ^ 2 ≤ Finset.univ.sum (fun j => hh j ^ 2) := by
  have hr : h % q < q := Nat.mod_lt _ (by omega)
  have hdiv : q * (h / q) + h % q = h := Nat.div_add_mod h q
  set b := h / q
  set r := h % q
  have key : ∀ j, (0 : ℤ) ≤ ((hh j : ℤ) - b) * ((hh j : ℤ) - b - 1) := by
    intro j
    rcases le_or_gt (hh j : ℤ) b with h1 | h1
    · nlinarith
    · nlinarith
  have hsum := Finset.sum_nonneg (fun j (_ : j ∈ Finset.univ) => key j)
  have hexp : Finset.univ.sum (fun j => ((hh j : ℤ) - b) * ((hh j : ℤ) - b - 1)) =
      Finset.univ.sum (fun j => ((hh j : ℤ)) ^ 2) - (2 * b + 1) * Finset.univ.sum (fun j => (hh j : ℤ))
        + q * (b * (b + 1)) := by
    have : ∀ j, ((hh j : ℤ) - b) * ((hh j : ℤ) - b - 1) =
        ((hh j : ℤ)) ^ 2 - (2 * b + 1) * (hh j : ℤ) + (b * (b + 1)) := fun j => by ring
    simp only [this, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  have hs' : Finset.univ.sum (fun j => (hh j : ℤ)) = h := by exact_mod_cast hs
  rw [hexp, hs'] at hsum
  have hz : ((r * (b + 1) ^ 2 + (q - r) * b ^ 2 : Nat) : ℤ) ≤
      Finset.univ.sum (fun j => ((hh j : ℤ)) ^ 2) := by
    push_cast [Nat.cast_sub hr.le]
    have hdz : (q : ℤ) * b + r = h := by exact_mod_cast hdiv
    nlinarith
  exact_mod_cast hz

lemma alg (q m t h : Nat) (hq : 3 ≤ q) (f s hh x y : Fin q → Nat)
    (ha : ∀ j, m ≤ f j + hh j + x j) (hb : ∀ j, s j + hh j = h + y j) (hhle : ∀ j, hh j ≤ h)
    (hsumh : Finset.univ.sum hh = h) (hxy : Finset.univ.sum x ≤ Finset.univ.sum y)
    (hs : Finset.univ.sum s < m) (hfs : Finset.univ.sum (fun j => f j * s j) ≤ t)
    (ht : 3 * t < m ^ 2) :
    2 * (q - 1) * h < m ∧
      (q - 1) * m * h ≤ t + (h ^ 2 - ((h % q) * (h / q + 1) ^ 2 + (q - h % q) * (h / q) ^ 2)) := by
  have hbal := balanced_le q h (by omega) hh hsumh

  have hsZ : (Finset.univ.sum (fun j => (s j : ℤ))) = (q : ℤ) * h - h + Finset.univ.sum (fun j => (y j : ℤ)) := by
    have : ∀ j, (s j : ℤ) = h - hh j + y j := fun j => by have := hb j; push_cast [← this]; ring_nf; omega
    simp only [this, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have : Finset.univ.sum (fun j => (hh j : ℤ)) = h := by exact_mod_cast hsumh
    rw [this]
  have hsm : (Finset.univ.sum (fun j => (s j : ℤ))) < m := by exact_mod_cast hs
  have hqZ : (3 : ℤ) ≤ q := by exact_mod_cast hq
  set Y := Finset.univ.sum (fun j => (y j : ℤ))
  set X := Finset.univ.sum (fun j => (x j : ℤ))
  have hXY : X ≤ Y := by simp only [X, Y]; exact_mod_cast hxy
  have hY0 : 0 ≤ Y := Finset.sum_nonneg (fun j _ => by positivity)
  have hhZ : (0 : ℤ) ≤ h := by positivity
  have hmk : ((q : ℤ) - 1) * h + Y < m := by nlinarith
  have hterm : ∀ j, ((m : ℤ) - hh j) * ((h : ℤ) - hh j) + h * y j - h * x j ≤ (f j : ℤ) * s j := by
    intro j
    have hxj : (x j : ℤ) ≤ X := by
      simp only [X]
      exact_mod_cast Finset.single_le_sum (f := fun j => x j) (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
    have hhj : (hh j : ℤ) ≤ h := by exact_mod_cast hhle j
    have hfj : (m : ℤ) - hh j - x j ≤ f j := by have := ha j; push_cast at this ⊢; linarith
    have hsj : (s j : ℤ) = h - hh j + y j := by have := hb j; push_cast [← this]; ring_nf; omega
    have hg : (h : ℤ) ≤ (m : ℤ) - hh j - x j := by nlinarith
    have hy0 : (0 : ℤ) ≤ y j := by positivity
    have hx0 : (0 : ℤ) ≤ x j := by positivity
    have hh0 : (0 : ℤ) ≤ hh j := by positivity
    have hs0 : (0 : ℤ) ≤ s j := by positivity
    have e1 := mul_le_mul_of_nonneg_right hfj hs0
    rw [hsj] at e1 ⊢
    nlinarith [mul_nonneg (sub_nonneg.2 hg) hy0, mul_nonneg hx0 hh0]
  have hsumterm := Finset.sum_le_sum (fun j (_ : j ∈ Finset.univ) => hterm j)
  have hlhs : Finset.univ.sum (fun j => ((m : ℤ) - hh j) * ((h : ℤ) - hh j) + h * y j - h * x j) =
      (q : ℤ) * m * h - m * h - h * h + Finset.univ.sum (fun j => ((hh j : ℤ)) ^ 2) + h * Y - h * X := by
    have : ∀ j, ((m : ℤ) - hh j) * ((h : ℤ) - hh j) + h * y j - h * x j =
        (m : ℤ) * h - (m + h) * hh j + (hh j : ℤ) ^ 2 + h * y j - h * x j := fun j => by ring
    simp only [this, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, X, Y]
    have : Finset.univ.sum (fun j => (hh j : ℤ)) = h := by exact_mod_cast hsumh
    rw [this]; ring
  rw [hlhs] at hsumterm
  have hfsZ : Finset.univ.sum (fun j => (f j : ℤ) * s j) ≤ t := by exact_mod_cast hfs
  have hbalZ : (((h % q) * (h / q + 1) ^ 2 + (q - h % q) * (h / q) ^ 2 : Nat) : ℤ) ≤
      Finset.univ.sum (fun j => ((hh j : ℤ)) ^ 2) := by exact_mod_cast hbal
  have hsq0 : (0 : ℤ) ≤ Finset.univ.sum (fun j => ((hh j : ℤ)) ^ 2) :=
    Finset.sum_nonneg (fun j _ => by positivity)
  have hmain : ((q : ℤ) - 1) * m * h + (((h % q) * (h / q + 1) ^ 2 + (q - h % q) * (h / q) ^ 2 : Nat) : ℤ)
      ≤ t + h ^ 2 := by
    have hp : 0 ≤ (h : ℤ) * (Y - X) := mul_nonneg hhZ (sub_nonneg.2 hXY)
    have hr : ((q : ℤ) - 1) * m * h = q * m * h - m * h := by ring
    rw [hr]
    have : (h : ℤ) * Y - h * X = h * (Y - X) := by ring
    linarith
  have htZ : 3 * (t : ℤ) < (m : ℤ) ^ 2 := by exact_mod_cast ht
  constructor
  · by_contra hcon
    have hc : (m : ℤ) ≤ 2 * ((q : ℤ) - 1) * h := by
      have : m ≤ 2 * (q - 1) * h := by omega
      have h' : ((m : Nat) : ℤ) ≤ ((2 * (q - 1) * h : Nat) : ℤ) := by exact_mod_cast this
      push_cast [Nat.cast_sub (by omega : 1 ≤ q)] at h'; linarith
    set k := ((q : ℤ) - 1) * h
    have hk2 : 2 * (h : ℤ) ≤ k := by simp only [k]; nlinarith
    have hmk' : k < m := by linarith
    have hprod : 0 ≤ (2 * k - m) * (m - k) := mul_nonneg (by linarith) (by linarith)
    have hk0 : 0 ≤ k := by linarith
    have hB0 : (0 : ℤ) ≤ (((h % q) * (h / q + 1) ^ 2 + (q - h % q) * (h / q) ^ 2 : Nat) : ℤ) := by positivity
    have ht1 : (m : ℤ) * k - (h : ℤ) ^ 2 ≤ t := by
      have : (m : ℤ) * k = ((q : ℤ) - 1) * m * h := by simp only [k]; ring
      linarith
    have hkk : (2 * (h : ℤ)) * (2 * h) ≤ k * k := mul_le_mul hk2 hk2 (by linarith) hk0
    have hexp : (2 * k - m) * (m - k) = 3 * m * k - 2 * k * k - (m : ℤ) ^ 2 := by ring
    have hkk' : 4 * (h : ℤ) ^ 2 ≤ k * k := by
      have := hkk; ring_nf at this ⊢; linarith
    have hh2 : 0 ≤ (h : ℤ) ^ 2 := by positivity
    linarith
  · have hmainN : (q - 1) * m * h + ((h % q) * (h / q + 1) ^ 2 + (q - h % q) * (h / q) ^ 2) ≤ t + h ^ 2 := by
      have : (((q - 1) * m * h + ((h % q) * (h / q + 1) ^ 2 + (q - h % q) * (h / q) ^ 2) : Nat) : ℤ) ≤
          ((t + h ^ 2 : Nat) : ℤ) := by
        push_cast [Nat.cast_sub (by omega : 1 ≤ q)]
        push_cast at hmain
        linarith
      exact_mod_cast this
    omega

lemma iter_stable {V β : Type} [Fintype V] (step : (V → Finset β) → V → Finset β)
    (hsub : ∀ L v, step L v ⊆ L v) (start : V → Finset β) (N : Nat)
    (hN : Finset.univ.sum (fun v => (start v).card) ≤ N) :
    step (step^[N] start) = step^[N] start := by
  by_contra hcon
  let g := fun k => Finset.univ.sum (fun v => (step^[k] start v).card)
  have hnot : ∀ k, k ≤ N → step (step^[k] start) ≠ step^[k] start := by
    intro k hk hfix
    apply hcon
    have : step^[N] start = step^[N - k] (step^[k] start) := by
      rw [← Function.iterate_add_apply]; congr 1; omega
    rw [this, Function.iterate_fixed hfix]
    exact hfix
  have hdec : ∀ k, k ≤ N → g (k + 1) < g k := by
    intro k hk
    simp only [g, Function.iterate_succ_apply']
    have hne := hnot k hk
    obtain ⟨v, hv⟩ : ∃ v, step (step^[k] start) v ≠ step^[k] start v := by
      by_contra h; push_neg at h; exact hne (funext h)
    apply Finset.sum_lt_sum
    · intro w _; exact Finset.card_le_card (hsub _ w)
    · exact ⟨v, Finset.mem_univ _, Finset.card_lt_card (Finset.ssubset_iff_subset_ne.2 ⟨hsub _ v, hv⟩)⟩
  have hind : ∀ k, k ≤ N + 1 → g k + k ≤ g 0 := by
    intro k
    induction k with
    | zero => intro _; simp
    | succ k ih =>
      intro hk
      have := hdec k (by omega)
      have := ih (by omega)
      omega
  have := hind (N + 1) le_rfl
  have h0 : g 0 = Finset.univ.sum (fun v => (start v).card) := rfl
  omega

lemma core (q n m : Nat) (hq : 3 ≤ q) (z : Fin n → Fin q) (G : SimpleGraph (Fin n))
    (a : Fin q → Fin n) (hza : ∀ i, z (a i) = i) (L : Fin n → Finset (Fin q))
    (hne : ∀ v, (L v).Nonempty) (h1 : ∀ v i, i ∈ L v → ¬G.Adj v (a i))
    (h2 : ∀ v i, i ∈ L v → ∀ u, G.Adj u v → L u ≠ {i})
    (M : Finset (Fin n × Fin n))
    (hM : ∀ e, e ∈ M ↔ (e.1 < e.2 ∧ z e.1 ≠ z e.2 ∧ ¬G.Adj e.1 e.2))
    (P : Fin q → Finset (Fin n)) (hP : ∀ i v, v ∈ P i ↔ z v = i) (hPm : ∀ i, m ≤ (P i).card)
    (ht : 3 * M.card < m ^ 2)
    (hmiss : ((Finset.univ : Finset (Fin n × Fin n)).filter
        (fun e => z e.1 ≠ z e.2 ∧ ¬G.Adj e.1 e.2 ∧ a (z e.2) = e.2)).card < m)
    (H : Finset (Fin n)) (hH : ∀ v, v ∈ H ↔ L v = Finset.univ) :
    2 * (q - 1) * H.card < m ∧
      (q - 1) * m * H.card ≤ M.card + (H.card ^ 2 - ((H.card % q) * (H.card / q + 1) ^ 2 +
        (q - H.card % q) * (H.card / q) ^ 2)) := by
  have huniv1 : ∀ j : Fin q, (Finset.univ : Finset (Fin q)) ≠ {j} := by
    intro j hj
    have := congrArg Finset.card hj
    simp at this; omega
  let F := fun j : Fin q => (Finset.univ : Finset (Fin n)).filter (fun u => z u = j ∧ L u = {j})
  let S := fun j : Fin q => (Finset.univ : Finset (Fin n)).filter (fun v => z v ≠ j ∧ j ∈ L v)
  let Hj := fun j : Fin q => H.filter (fun v => z v = j)
  let Hc := fun j : Fin q => H.filter (fun v => ¬ z v = j)
  let N := fun j : Fin q => (Finset.univ : Finset (Fin n)).filter
    (fun u => z u = j ∧ L u ≠ {j} ∧ L u ≠ Finset.univ)
  let Y := fun j : Fin q => (Finset.univ : Finset (Fin n)).filter
    (fun v => z v ≠ j ∧ j ∈ L v ∧ L v ≠ Finset.univ)

  have hA : ∀ j, m ≤ (F j).card + (Hj j).card + (N j).card := by
    intro j
    have hsub : P j ⊆ F j ∪ Hj j ∪ N j := by
      intro u hu
      have hz := (hP j u).1 hu
      simp only [F, Hj, N, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, hH]
      by_cases h3 : L u = {j}
      · left; left; exact ⟨hz, h3⟩
      · by_cases h4 : L u = Finset.univ
        · left; right; exact ⟨h4, hz⟩
        · right; exact ⟨hz, h3, h4⟩
    calc m ≤ (P j).card := hPm j
      _ ≤ (F j ∪ Hj j ∪ N j).card := Finset.card_le_card hsub
      _ ≤ (F j ∪ Hj j).card + (N j).card := Finset.card_union_le _ _
      _ ≤ (F j).card + (Hj j).card + (N j).card := by
          have := Finset.card_union_le (F j) (Hj j); omega

  have hB : ∀ j, (S j).card + (Hj j).card = H.card + (Y j).card := by
    intro j
    have hSU : S j = Hc j ∪ Y j := by
      ext v
      simp only [S, Hc, Y, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, hH]
      constructor
      · rintro ⟨hz, hj⟩
        by_cases h4 : L v = Finset.univ
        · left; exact ⟨h4, hz⟩
        · right; exact ⟨hz, hj, h4⟩
      · rintro (⟨h4, hz⟩ | ⟨hz, hj, _⟩)
        · exact ⟨hz, by rw [h4]; exact Finset.mem_univ _⟩
        · exact ⟨hz, hj⟩
    have hdisj : Disjoint (Hc j) (Y j) := by
      rw [Finset.disjoint_left]
      intro v hv hv'
      simp only [Hc, Y, Finset.mem_filter, Finset.mem_univ, true_and, hH] at hv hv'
      exact hv'.2.2 hv.1
    have hsplit : (Hj j).card + (Hc j).card = H.card :=
      Finset.card_filter_add_card_filter_not _
    rw [hSU, Finset.card_union_of_disjoint hdisj]
    omega
  have hHle : ∀ j, (Hj j).card ≤ H.card := fun j => Finset.card_filter_le _ _
  have hHsum : Finset.univ.sum (fun j => (Hj j).card) = H.card :=
    (Finset.card_eq_sum_card_fiberwise (fun x _ => Finset.mem_univ (z x))).symm

  have hC : Finset.univ.sum (fun j => (N j).card) ≤ Finset.univ.sum (fun j => (Y j).card) := by
    let NN := (Finset.univ : Finset (Fin n)).filter (fun u => L u ≠ {z u} ∧ L u ≠ Finset.univ)
    have h1' : NN.card = Finset.univ.sum (fun j => (N j).card) := by
      rw [Finset.card_eq_sum_card_fiberwise (fun x _ => Finset.mem_univ (z x))]
      apply Finset.sum_congr rfl
      intro j _
      congr 1
      ext u
      simp only [NN, N, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨⟨h3, h4⟩, hz⟩; subst hz; exact ⟨rfl, h3, h4⟩
      · rintro ⟨hz, h3, h4⟩; subst hz; exact ⟨⟨h3, h4⟩, rfl⟩
    have hsub : NN ⊆ Finset.univ.biUnion Y := by
      intro u hu
      simp only [NN, Finset.mem_filter, Finset.mem_univ, true_and] at hu
      obtain ⟨k, hk, hkz⟩ : ∃ k ∈ L u, k ≠ z u := by
        by_contra hc
        push_neg at hc
        apply hu.1
        obtain ⟨k0, hk0⟩ := hne u
        ext k
        simp only [Finset.mem_singleton]
        constructor
        · exact hc k
        · intro hk; rw [hk, ← hc k0 hk0]; exact hk0
      rw [Finset.mem_biUnion]
      exact ⟨k, Finset.mem_univ _, by
        simp only [Y, Finset.mem_filter, Finset.mem_univ, true_and]; exact ⟨Ne.symm hkz, hk, hu.2⟩⟩
    rw [← h1']
    exact (Finset.card_le_card hsub).trans Finset.card_biUnion_le

  have hD : Finset.univ.sum (fun j => (F j).card * (S j).card) ≤ M.card := by
    let PP := (Finset.univ : Finset (Fin n × Fin n)).filter
      (fun p => L p.1 = {z p.1} ∧ z p.2 ≠ z p.1 ∧ z p.1 ∈ L p.2)
    have hPP : PP.card = Finset.univ.sum (fun j => (F j).card * (S j).card) := by
      rw [Finset.card_eq_sum_card_fiberwise (f := fun p => z p.1) (t := Finset.univ)
        (fun x _ => Finset.mem_univ _)]
      apply Finset.sum_congr rfl
      intro j _
      rw [← Finset.card_product]
      congr 1
      ext p
      simp only [PP, F, S, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_product]
      constructor
      · rintro ⟨⟨h3, h4, h5⟩, hz⟩; subst hz; exact ⟨⟨rfl, h3⟩, h4, h5⟩
      · rintro ⟨⟨hz, h3⟩, h4, h5⟩; subst hz; exact ⟨⟨h3, h4, h5⟩, rfl⟩
    rw [← hPP]
    let srt := fun p : Fin n × Fin n => if p.1 < p.2 then p else p.swap
    have hmaps : ∀ p ∈ PP, srt p ∈ M := by
      intro p hp
      simp only [PP, Finset.mem_filter, Finset.mem_univ, true_and] at hp
      have hnadj : ¬ G.Adj p.1 p.2 := by
        intro hadj
        exact h2 p.2 (z p.1) hp.2.2 p.1 hadj hp.1
      have hne' : p.1 ≠ p.2 := fun h => hp.2.1 (by rw [h])
      simp only [srt]
      split_ifs with hlt
      · exact (hM _).2 ⟨hlt, Ne.symm hp.2.1, hnadj⟩
      · have hgt : p.2 < p.1 := lt_of_le_of_ne (not_lt.1 hlt) (Ne.symm hne')
        exact (hM _).2 ⟨hgt, hp.2.1, fun h => hnadj h.symm⟩
    have hinj : Set.InjOn srt PP := by
      intro p hp p' hp' heq
      simp only [Finset.coe_filter, PP, Finset.mem_univ, true_and, Set.mem_setOf_eq] at hp hp'
      simp only [srt] at heq
      split_ifs at heq with h3 h4 h4
      · exact heq
      ·
        exfalso
        have e1 : p.1 = p'.2 := by rw [heq]; rfl
        have e2 : p.2 = p'.1 := by rw [heq]; rfl
        have : z p.2 ∈ L p.1 := by rw [e2, e1]; exact hp'.2.2
        rw [hp.1, Finset.mem_singleton] at this
        exact hp.2.1 this
      · exfalso
        have e1 : p.2 = p'.1 := by rw [← heq]; rfl
        have e2 : p.1 = p'.2 := by rw [← heq]; rfl
        have : z p'.2 ∈ L p'.1 := by rw [← e2, ← e1]; exact hp.2.2
        rw [hp'.1, Finset.mem_singleton] at this
        exact hp'.2.1 this
      · exact Prod.swap_injective heq
    exact Finset.card_le_card_of_injOn srt hmaps hinj

  have hE : Finset.univ.sum (fun j => (S j).card) < m := by
    let SS := (Finset.univ : Finset (Fin q × Fin n)).filter (fun p => z p.2 ≠ p.1 ∧ p.1 ∈ L p.2)
    have hSS : SS.card = Finset.univ.sum (fun j => (S j).card) := by
      rw [Finset.card_eq_sum_card_fiberwise (f := fun p => p.1) (t := Finset.univ)
        (fun x _ => Finset.mem_univ _)]
      apply Finset.sum_congr rfl
      intro j _
      apply Finset.card_nbij' (fun p => p.2) (fun v => (j, v))
      · intro p hp
        simp only [SS, S, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
        rw [← hp.2]; exact hp.1
      · intro v hv
        simp only [SS, S, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
        exact ⟨hv, trivial⟩
      · intro p hp
        simp only [SS, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hp
        rw [← hp.2]
      · intro v _; rfl
    rw [← hSS]
    refine lt_of_le_of_lt ?_ hmiss
    apply Finset.card_le_card_of_injOn (fun p => (p.2, a p.1))
    · intro p hp
      simp only [SS, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_coe] at hp ⊢
      refine ⟨by rw [hza]; exact hp.1, h1 _ _ hp.2, by simp [hza]⟩
    · intro p _ p' _ heq
      simp only [Prod.mk.injEq] at heq
      have : p.1 = p'.1 := by rw [← hza p.1, ← hza p'.1, heq.2]
      exact Prod.ext this heq.1
  exact alg q m M.card H.card hq (fun j => (F j).card) (fun j => (S j).card) (fun j => (Hj j).card)
    (fun j => (N j).card) (fun j => (Y j).card) hA hB hHle hHsum hC hE hD ht

lemma iter_subset {V β : Type} (step : (V → Finset β) → V → Finset β)
    (hsub : ∀ L v, step L v ⊆ L v) (start : V → Finset β) : ∀ k v, step^[k] start v ⊆ start v := by
  intro k
  induction k with
  | zero => intro v; exact le_rfl
  | succ k ih =>
    intro v
    rw [Function.iterate_succ_apply']
    exact (hsub _ v).trans (ih v)

lemma mem_filter_imp {α : Type} {p : α → Prop} {inst : DecidablePred p} {s : Finset α} {x : α}
    (h : x ∈ @Finset.filter α p inst s) : p x := (Finset.mem_filter.1 h).2

lemma iter_mem_sub {V β : Type} (P : (V → Finset β) → V → β → Prop)
    {inst : ∀ L v, DecidablePred (P L v)} (start : V → Finset β) (N : Nat) :
    ∀ v i, i ∈ (fun L v => @Finset.filter β (P L v) (inst L v) (L v))^[N] start v → i ∈ start v :=
  fun v _ hi => iter_subset _ (fun L v => Finset.filter_subset _ _) start N v hi

lemma fix_mem {V β : Type} [Fintype V] (P : (V → Finset β) → V → β → Prop)
    {inst : ∀ L v, DecidablePred (P L v)} (start : V → Finset β) (N : Nat)
    (hN : Finset.univ.sum (fun v => (start v).card) ≤ N) :
    ∀ v i, i ∈ (fun L v => @Finset.filter β (P L v) (inst L v) (L v))^[N] start v →
      P ((fun L v => @Finset.filter β (P L v) (inst L v) (L v))^[N] start) v i := by
  intro v i hi
  have hfix := iter_stable (fun L v => @Finset.filter β (P L v) (inst L v) (L v))
    (fun L v => Finset.filter_subset _ _) start N hN
  rw [← hfix] at hi
  exact (Finset.mem_filter.1 hi).2

def inB (q m s : Nat) (v : Fin q × Fin m) : Prop := v.2.val * q + v.1.val < s

def Gr (q m s : Nat) : SimpleGraph (Fin q × Fin m) where
  Adj u v := u.1 ≠ v.1 ∧ (inB q m s u ↔ inB q m s v)
  symm := ⟨fun _ _ h => ⟨Ne.symm h.1, h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

lemma filter_congr' {α : Type} {p r : α → Prop} {i1 : DecidablePred p} {i2 : DecidablePred r}
    (s : Finset α) (h : ∀ x, p x ↔ r x) : @Finset.filter α p i1 s = @Finset.filter α r i2 s := by
  ext x; simp [Finset.mem_filter, h]

lemma mem_filter' {α : Type} {p : α → Prop} {inst : DecidablePred p} {s : Finset α} {x : α} :
    x ∈ @Finset.filter α p inst s ↔ x ∈ s ∧ p x := Finset.mem_filter

lemma iterate_eq_start {V β : Type} (P : (V → Finset β) → V → β → Prop)
    {inst : ∀ L v, DecidablePred (P L v)} (start : V → Finset β)
    (hfix : ∀ v, ∀ i ∈ start v, P start v i) (N : Nat) :
    (fun L v => @Finset.filter β (P L v) (inst L v) (L v))^[N] start = start := by
  apply Function.iterate_fixed
  funext v
  exact Finset.filter_true_of_mem (hfix v)

lemma divmod_fst (q a b : Nat) (ha : a < q) : (b * q + a) % q = a := by
  rw [show b * q + a = a + q * b by ring, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt ha]

lemma divmod_snd (q a b : Nat) (ha : a < q) : (b * q + a) / q = b := by
  rw [show b * q + a = a + q * b by ring, Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt ha]
  simp

lemma card_B (q m s : Nat) (hq : 1 ≤ q) (hm : 1 ≤ m) (hs : s ≤ m) :
    ((Finset.univ : Finset (Fin q × Fin m)).filter (fun v => inB q m s v)).card = s := by
  refine Eq.trans ?_ (Finset.card_range s)
  apply Finset.card_nbij' (fun v => v.2.val * q + v.1.val)
    (fun j => (⟨j % q, Nat.mod_lt _ (by omega)⟩, ⟨min (j / q) (m - 1), by omega⟩))
  · intro v hv
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_range] at hv ⊢
    exact hv
  · intro j hj
    simp only [Finset.mem_coe, Finset.mem_range] at hj
    have hjq : j / q ≤ m - 1 := by have := Nat.div_le_self j q; omega
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]
    show min (j / q) (m - 1) * q + j % q < s
    rw [min_eq_left hjq, Nat.div_add_mod']
    exact hj
  · intro v _
    have h1 := divmod_fst q v.1.val v.2.val v.1.isLt
    have h2 := divmod_snd q v.1.val v.2.val v.1.isLt
    have h3 : v.2.val ≤ m - 1 := by have := v.2.isLt; omega
    ext
    · simp [h1]
    · simp [h2, min_eq_left h3]
  · intro j hj
    simp only [Finset.mem_coe, Finset.mem_range] at hj
    have hjq : j / q ≤ m - 1 := by have := Nat.div_le_self j q; omega
    simp only [min_eq_left hjq]
    exact Nat.div_add_mod' j q

lemma card_notB (q m s : Nat) (hq : 1 ≤ q) (hm : 1 ≤ m) (hs : s ≤ m) :
    ((Finset.univ : Finset (Fin q × Fin m)).filter (fun v => ¬ inB q m s v)).card = q * m - s := by
  have h := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin q × Fin m)))
    (fun v => inB q m s v)
  rw [card_B q m s hq hm hs, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
    Fintype.card_fin] at h
  omega

def sc (q m s : Nat) (c : Fin q) : Nat :=
  ((Finset.univ : Finset (Fin m)).filter (fun k => k.val * q + c.val < s)).card

lemma sc_eq (q m s : Nat) (hq : 2 ≤ q) (hs : s ≤ m) (c : Fin q) :
    sc q m s c = s / q + (if c.val < s % q then 1 else 0) := by
  have hdm : s / q * q + s % q = s := Nat.div_add_mod' s q
  have hr : s % q < q := Nat.mod_lt _ (by omega)
  have hc := c.isLt
  set b := s / q
  set r := s % q
  set δ := (if c.val < r then 1 else 0)
  have hiff : ∀ k : Fin m, (k.val * q + c.val < s ↔ k.val < b + δ) := by
    intro k
    constructor
    · intro h
      by_contra hk
      push_neg at hk
      by_cases hcr : c.val < r
      · have hd : δ = 1 := by simp [δ, hcr]
        have : (b + 1) * q ≤ k.val * q := Nat.mul_le_mul_right _ (by omega)
        nlinarith
      · have hd : δ = 0 := by simp [δ, hcr]
        have : b * q ≤ k.val * q := Nat.mul_le_mul_right _ (by omega)
        omega
    · intro h
      rcases Nat.lt_or_ge k.val b with hk | hk
      · have : (k.val + 1) * q ≤ b * q := Nat.mul_le_mul_right _ (by omega)
        nlinarith
      · have hkb : k.val = b := by
          by_cases hcr : c.val < r
          · have hd : δ = 1 := by simp [δ, hcr]
            omega
          · have hd : δ = 0 := by simp [δ, hcr]
            omega
        have hcr : c.val < r := by
          by_contra hcr
          have hd : δ = 0 := by simp [δ, hcr]
          omega
        rw [hkb]; omega
  unfold sc
  rw [filter_congr' (i2 := fun k => inferInstance) _ hiff, Fin.card_filter_val_lt]
  apply min_eq_right
  by_cases hcr : c.val < r
  · have hd : δ = 1 := by simp [δ, hcr]
    have hs1 : 1 ≤ s := by omega
    have : b < s := Nat.div_lt_self (by omega) (by omega)
    omega
  · have hd : δ = 0 := by simp [δ, hcr]
    have : b ≤ s := Nat.div_le_self _ _
    omega

lemma sum_delta (q r : Nat) (hr : r < q) :
    Finset.univ.sum (fun c : Fin q => (if c.val < r then 1 else 0 : Nat)) = r := by
  rw [Finset.sum_boole]
  simp only [Nat.cast_id]
  rw [Fin.card_filter_val_lt]
  omega

lemma card_class (q m s : Nat) (c : Fin q) :
    ((Finset.univ : Finset (Fin q × Fin m)).filter (fun w => w.1 = c ∧ inB q m s w)).card = sc q m s c := by
  unfold sc
  apply Finset.card_nbij' (fun w => w.2) (fun k => (c, k))
  · intro w hw
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
    have h2 : w.2.val * q + w.1.val < s := hw.2
    rw [← hw.1]; exact h2
  · intro k hk
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
    exact hk
  · intro w hw
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hw
    ext <;> simp [hw.1]
  · intro k _; rfl

lemma card_class_all (q m : Nat) (c : Fin q) :
    ((Finset.univ : Finset (Fin q × Fin m)).filter (fun w => w.1 = c)).card = m := by
  refine Eq.trans ?_ (by simp : (Finset.univ : Finset (Fin m)).card = m)
  apply Finset.card_nbij' (fun w => w.2) (fun k => (c, k))
  · intro w _; simp
  · intro k _; simp
  · intro w hw
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hw
    ext <;> simp [hw]
  · intro k _; rfl

lemma count_eq (q m s : Nat) (hq : 3 ≤ q) (hm : 2 ≤ m) (hs : s ≤ m) :
    ((Finset.univ : Finset ((Fin q × Fin m) × (Fin q × Fin m))).filter
      (fun e => e.1.1 < e.2.1 ∧ ¬(Gr q m s).Adj e.1 e.2)).card =
      (q - 1) * m * s - (s ^ 2 - ((s % q) * (s / q + 1) ^ 2 + (q - s % q) * (s / q) ^ 2)) := by
  let E' := (Finset.univ : Finset ((Fin q × Fin m) × (Fin q × Fin m))).filter
    (fun p => inB q m s p.1 ∧ ¬ inB q m s p.2 ∧ p.1.1 ≠ p.2.1)
  have h1 : ((Finset.univ : Finset ((Fin q × Fin m) × (Fin q × Fin m))).filter
      (fun e => e.1.1 < e.2.1 ∧ ¬(Gr q m s).Adj e.1 e.2)).card = E'.card := by
    apply Finset.card_nbij' (fun e => if inB q m s e.1 then e else e.swap)
      (fun p => if p.1.1 < p.2.1 then p else p.swap)
    · intro e he
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and, E'] at he ⊢
      have hn : ¬(inB q m s e.1 ↔ inB q m s e.2) := fun h => he.2 ⟨ne_of_lt he.1, h⟩
      split_ifs with hb
      · exact ⟨hb, fun h => hn (iff_of_true hb h), ne_of_lt he.1⟩
      · exact ⟨by tauto, hb, Ne.symm (ne_of_lt he.1)⟩
    · intro p hp
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and, E'] at hp ⊢
      have hn : ¬ (Gr q m s).Adj p.1 p.2 := fun h => hp.2.1 (h.2.1 hp.1)
      split_ifs with hl
      · exact ⟨hl, hn⟩
      · exact ⟨lt_of_le_of_ne (not_lt.1 hl) (Ne.symm hp.2.2), fun h => hn h.symm⟩
    · intro e he
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at he
      by_cases hb : inB q m s e.1
      · simp [hb, he.1]
      · simp only [hb, if_false, Prod.fst_swap, Prod.snd_swap]
        rw [if_neg (not_lt.2 he.1.le)]
        simp
    · intro p hp
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and, E'] at hp
      by_cases hl : p.1.1 < p.2.1
      · simp [hl, hp.1]
      · simp only [hl, if_false, Prod.fst_swap]
        rw [if_neg hp.2.1]
        simp
  let Bs := (Finset.univ : Finset (Fin q × Fin m)).filter (fun v => inB q m s v)
  let W := fun b : Fin q × Fin m => (Finset.univ : Finset (Fin q × Fin m)).filter
    (fun w => ¬ inB q m s w ∧ b.1 ≠ w.1)
  have h2 : E'.card = Bs.sum (fun b => (W b).card) := by
    rw [Finset.card_eq_sum_card_fiberwise (f := Prod.fst) (t := Bs)]
    · apply Finset.sum_congr rfl
      intro b _
      apply Finset.card_nbij' (fun p => p.2) (fun w => (b, w))
      · intro p hp
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and, E', W] at hp ⊢
        rw [← hp.2]; exact hp.1.2
      · intro w hw
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and, E', W, Bs] at hw ⊢
        refine ⟨⟨?_, hw⟩, trivial⟩
        rename_i hb
        simp only [Bs, Finset.mem_filter, Finset.mem_univ, true_and] at hb
        exact hb
      · intro p hp
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hp
        rw [← hp.2]
      · intro w _; rfl
    · intro p hp
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and, E', Bs] at hp ⊢
      exact hp.1
  have hq1 : 1 ≤ q := by omega
  have hm1 : 1 ≤ m := by omega
  have hsc_le : ∀ c, sc q m s c ≤ m := by
    intro c; unfold sc
    exact (Finset.card_filter_le _ _).trans (by simp)
  have h3 : ∀ b : Fin q × Fin m, (W b).card + (m - sc q m s b.1) = q * m - s := by
    intro b
    let notB := (Finset.univ : Finset (Fin q × Fin m)).filter (fun v => ¬ inB q m s v)
    have hsplit := Finset.card_filter_add_card_filter_not (s := notB) (fun w => b.1 ≠ w.1)
    have hW : notB.filter (fun w => b.1 ≠ w.1) = W b := by
      ext w; simp [notB, W]
    have hZ : (notB.filter (fun w => ¬ b.1 ≠ w.1)).card + sc q m s b.1 = m := by
      have hc := Finset.card_filter_add_card_filter_not
        (s := (Finset.univ : Finset (Fin q × Fin m)).filter (fun w => w.1 = b.1)) (fun w => inB q m s w)
      rw [card_class_all] at hc
      have e1 : ((Finset.univ : Finset (Fin q × Fin m)).filter (fun w => w.1 = b.1)).filter
          (fun w => inB q m s w) = (Finset.univ : Finset (Fin q × Fin m)).filter
          (fun w => w.1 = b.1 ∧ inB q m s w) := by
        ext w; simp [Finset.mem_filter]
      have e2 : ((Finset.univ : Finset (Fin q × Fin m)).filter (fun w => w.1 = b.1)).filter
          (fun w => ¬ inB q m s w) = notB.filter (fun w => ¬ b.1 ≠ w.1) := by
        ext w; simp only [notB, Finset.mem_filter, Finset.mem_univ, true_and, not_not]
        constructor
        · rintro ⟨h1, h2⟩; exact ⟨h2, h1.symm⟩
        · rintro ⟨h1, h2⟩; exact ⟨h2.symm, h1⟩
      rw [e1, e2, card_class] at hc
      omega
    rw [hW, card_notB q m s hq1 hm1 hs] at hsplit
    have := hsc_le b.1
    omega
  have h4 : Bs.sum (fun b => (W b).card) =
      Finset.univ.sum (fun c : Fin q => sc q m s c * ((q * m - s) - (m - sc q m s c))) := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := Prod.fst) (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
    apply Finset.sum_congr rfl
    intro c _
    have hcard : (Bs.filter (fun b => b.1 = c)).card = sc q m s c := by
      rw [← card_class q m s c]
      congr 1
      ext w; simp [Bs, Finset.mem_filter, and_comm]
    have hW : ∀ b ∈ Bs.filter (fun b => b.1 = c), (W b).card = (q * m - s) - (m - sc q m s c) := by
      intro b hb
      have hbc : b.1 = c := (Finset.mem_filter.1 hb).2
      have := h3 b
      rw [hbc] at this
      omega
    rw [Finset.sum_congr rfl hW, Finset.sum_const, smul_eq_mul, hcard]
  rw [h1, h2, h4]

  have hr : s % q < q := Nat.mod_lt _ (by omega)
  have hdm : q * (s / q) + s % q = s := Nat.div_add_mod s q
  set b := s / q
  set r := s % q
  have hscq : ∀ c : Fin q, sc q m s c = b + (if c.val < r then 1 else 0) :=
    fun c => sc_eq q m s (by omega) hs c
  have hS1 : Finset.univ.sum (fun c : Fin q => sc q m s c) = s := by
    simp only [hscq, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      smul_eq_mul, sum_delta q r hr]
    linarith
  have hS2 : Finset.univ.sum (fun c : Fin q => sc q m s c ^ 2) = q * b ^ 2 + 2 * b * r + r := by
    have : ∀ c : Fin q, sc q m s c ^ 2 = b ^ 2 + 2 * b * (if c.val < r then 1 else 0) +
        (if c.val < r then 1 else 0) := by
      intro c; rw [hscq]; split_ifs <;> ring
    simp only [this, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      smul_eq_mul, ← Finset.mul_sum, sum_delta q r hr]
  have hsA : s ≤ q * m := by nlinarith
  have hterm : ∀ c : Fin q, sc q m s c * ((q * m - s) - (m - sc q m s c)) + sc q m s c * m =
      sc q m s c * (q * m - s) + sc q m s c ^ 2 := by
    intro c
    have h1 := hsc_le c
    have h2 : m ≤ q * m - s := by
      have : 3 * m ≤ q * m := Nat.mul_le_mul_right _ hq
      omega
    zify [h1, h2, hsA, (by omega : m - sc q m s c ≤ q * m - s)]
    ring
  have hsum := Finset.sum_congr rfl (fun c (_ : c ∈ Finset.univ) => hterm c)
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul, hS1, hS2] at hsum
  have hB : r * (b + 1) ^ 2 + (q - r) * b ^ 2 = q * b ^ 2 + 2 * b * r + r := by
    zify [hr.le]; ring
  have hBle : q * b ^ 2 + 2 * b * r + r ≤ s ^ 2 := by
    rw [← hdm]
    have : r ≤ r * r := Nat.le_mul_self r
    have e : (q * b + r) ^ 2 = q * (q * b ^ 2) + 2 * q * b * r + r * r := by ring
    have h5 : q * b ^ 2 ≤ q * (q * b ^ 2) := Nat.le_mul_of_pos_left _ (by omega)
    have h6 : 2 * b * r ≤ 2 * q * b * r := by
      have : 2 * b * r * 1 ≤ 2 * b * r * q := Nat.mul_le_mul_left _ (by omega)
      linarith
    omega
  have hge : s ^ 2 ≤ (q - 1) * m * s := by
    have : 2 ≤ q - 1 := by omega
    have : s * s ≤ m * s := Nat.mul_le_mul_right _ hs
    nlinarith
  rw [hB]
  set X := Finset.univ.sum (fun c : Fin q => sc q m s c * ((q * m - s) - (m - sc q m s c)))
  zify [hBle, hsA, (by omega : 1 ≤ q), (by omega : s ^ 2 - (q * b ^ 2 + 2 * b * r + r) ≤ (q - 1) * m * s)] at hsum ⊢
  linear_combination hsum

lemma lists_props (q m s : Nat) (hq : 2 ≤ q) (a : Fin q → Fin q × Fin m)
    (hcl : ∀ i j, i ≠ j → (Gr q m s).Adj (a i) (a j)) (start : Fin q × Fin m → Finset (Fin q))
    (hst : ∀ v i, i ∈ start v ↔ ¬(Gr q m s).Adj v (a i)) :
    (∀ v, ∀ i ∈ start v, ∀ u, (Gr q m s).Adj u v → start u ≠ {i}) ∧ (∀ v, (start v).Nonempty) ∧
      (∀ v, start v = Finset.univ ↔ ¬(inB q m s v ↔ inB q m s (a ⟨0, by omega⟩))) := by
  set i0 : Fin q := ⟨0, by omega⟩
  set β := inB q m s (a i0)
  have hstat : ∀ i, inB q m s (a i) ↔ β := by
    intro i
    by_cases h : i = i0
    · rw [h]
    · exact (hcl i i0 h).2
  have hinj : Function.Injective (fun i => (a i).1) := by
    intro i j hij
    by_contra h
    exact (hcl i j h).1 hij
  have hsurj : Function.Surjective (fun i => (a i).1) := Finite.surjective_of_injective hinj
  have hst' : ∀ v i, i ∈ start v ↔ ((a i).1 = v.1 ∨ ¬(inB q m s v ↔ β)) := by
    intro v i
    rw [hst]
    simp only [Gr, hstat i]
    constructor
    · intro h
      by_cases h1 : (a i).1 = v.1
      · exact Or.inl h1
      · exact Or.inr (fun h2 => h ⟨fun h3 => h1 h3.symm, h2⟩)
    · rintro (h | h) ⟨h1, h2⟩
      · exact h1 h.symm
      · exact h h2
  have hfull : ∀ v, start v = Finset.univ ↔ ¬(inB q m s v ↔ β) := by
    intro v
    constructor
    · intro h hb
      have i1 : Fin q := ⟨1, by omega⟩
      have e0 : (a i0).1 = v.1 := by
        have := (hst' v i0).1 (by rw [h]; exact Finset.mem_univ _)
        tauto
      have e1 : (a ⟨1, by omega⟩).1 = v.1 := by
        have := (hst' v ⟨1, by omega⟩).1 (by rw [h]; exact Finset.mem_univ _)
        tauto
      have := hinj (e0.trans e1.symm)
      simp [i0, Fin.ext_iff] at this
    · intro h
      ext i
      simp only [Finset.mem_univ, iff_true]
      exact (hst' v i).2 (Or.inr h)
  have hne1 : ∀ i : Fin q, (Finset.univ : Finset (Fin q)) ≠ {i} := by
    intro i h
    have := congrArg Finset.card h
    simp at this; omega
  refine ⟨?_, ?_, hfull⟩
  · intro v i hi u hadj hu
    by_cases hb : (inB q m s v ↔ β)
    · have hiv : (a i).1 = v.1 := by
        have := (hst' v i).1 hi; tauto
      have hbu : (inB q m s u ↔ β) := hadj.2.trans hb
      have hiu : i ∈ start u := by rw [hu]; exact Finset.mem_singleton_self _
      have : (a i).1 = u.1 := by
        have := (hst' u i).1 hiu; tauto
      exact hadj.1 (this.symm.trans hiv)
    · have hbu : ¬(inB q m s u ↔ β) := fun h => hb (hadj.2.symm.trans h)
      exact hne1 i (((hfull u).2 hbu).symm.trans hu)
  · intro v
    obtain ⟨i, hi⟩ := hsurj v.1
    exact ⟨i, (hst' v i).2 (Or.inl hi)⟩

lemma full_props (q m s : Nat) (hq : 3 ≤ q) (hm : 1 ≤ m) (hs : s ≤ m) (a : Fin q → Fin q × Fin m)
    (hcl : ∀ i j, i ≠ j → (Gr q m s).Adj (a i) (a j))
    {i1 : ∀ (L : Fin q × Fin m → Finset (Fin q)) v,
      DecidablePred (fun i => ∀ u, (Gr q m s).Adj u v → L u ≠ {i})}
    {i2 : ∀ v, DecidablePred (fun i => ¬(Gr q m s).Adj v (a i))}
    {i3 : DecidablePred (fun v => (fun (L : Fin q × Fin m → Finset (Fin q)) v =>
        @Finset.filter (Fin q) (fun i => ∀ u, (Gr q m s).Adj u v → L u ≠ {i}) (i1 L v) (L v))^[N]
        (fun v => @Finset.filter (Fin q) (fun i => ¬(Gr q m s).Adj v (a i)) (i2 v) Finset.univ) v
        = Finset.univ)} :
    (∀ v, ((fun (L : Fin q × Fin m → Finset (Fin q)) v =>
        @Finset.filter (Fin q) (fun i => ∀ u, (Gr q m s).Adj u v → L u ≠ {i}) (i1 L v) (L v))^[N]
        (fun v => @Finset.filter (Fin q) (fun i => ¬(Gr q m s).Adj v (a i)) (i2 v) Finset.univ) v).Nonempty) ∧
    (@Finset.filter (Fin q × Fin m) (fun v => (fun (L : Fin q × Fin m → Finset (Fin q)) v =>
        @Finset.filter (Fin q) (fun i => ∀ u, (Gr q m s).Adj u v → L u ≠ {i}) (i1 L v) (L v))^[N]
        (fun v => @Finset.filter (Fin q) (fun i => ¬(Gr q m s).Adj v (a i)) (i2 v) Finset.univ) v
        = Finset.univ) i3 Finset.univ).card =
      (if inB q m s (a ⟨0, by omega⟩) then q * m - s else s) := by
  have hst : ∀ v i, i ∈ @Finset.filter (Fin q) (fun i => ¬(Gr q m s).Adj v (a i)) (i2 v) Finset.univ ↔
      ¬(Gr q m s).Adj v (a i) := by
    intro v i; rw [mem_filter']; simp
  obtain ⟨hfix, hne, hfull⟩ := lists_props q m s (by omega) a hcl _ hst
  have hit := iterate_eq_start (fun L v i => ∀ u, (Gr q m s).Adj u v → L u ≠ {i}) (inst := i1) _ hfix N
  refine ⟨fun v => by rw [hit]; exact hne v, ?_⟩
  rw [filter_congr' (r := fun v => ¬(inB q m s v ↔ inB q m s (a ⟨0, by omega⟩)))
    (i2 := fun v => Classical.propDecidable _) _ (fun v => by rw [hit]; exact hfull v)]
  split_ifs with hb
  · refine Eq.trans ?_ (card_notB q m s (by omega) hm hs)
    congr 1; ext v; simp [hb]
  · refine Eq.trans ?_ (card_B q m s (by omega) hm hs)
    congr 1; ext v; simp [hb]

end PEqualNP.Outside.L_lib_3368

theorem PEqualNP.Outside.L_lib_3368 :
letI : ∀ P : Prop, Decidable P := Classical.propDecidable
∀ q : Nat, 3 ≤ q →
  let C := Fin q
  let colors := (Finset.univ : Finset C)
  let clique := fun {V : Type} (G : SimpleGraph V) (a : C → V) =>
    ∀ i j, i ≠ j → G.Adj (a i) (a j)
  let lists := fun {V : Type} [Fintype V] (G : SimpleGraph V) (a : C → V) =>
    let start := fun v => colors.filter (fun i => ¬G.Adj v (a i))
    let step := fun (L : V → Finset C) (v : V) => (L v).filter
      (fun i => ∀ u : V, G.Adj u v → L u ≠ {i})
    (step^[Fintype.card V*q]) start
  let full := fun {V : Type} [Fintype V] (L : V → Finset C) =>
    ((Finset.univ : Finset V).filter (fun v => L v = colors)).card
  let saving := fun h : Nat =>
    h^2 - ((h % q)*(h/q+1)^2 + (q - h % q)*(h/q)^2)
  (∀ (n m : Nat) (z : Fin n → C) (G : SimpleGraph (Fin n)),
    (∀ i, m ≤ ((Finset.univ : Finset (Fin n)).filter (fun v => z v = i)).card) →
    let t := ((Finset.univ : Finset (Fin n × Fin n)).filter
      (fun e => e.1 < e.2 ∧ z e.1 ≠ z e.2 ∧ ¬G.Adj e.1 e.2)).card
    3*t < m^2 → ∃ a : C → Fin n, (∀ i, z (a i) = i) ∧ clique G a ∧
      ((∃ v, lists G a v = ∅) ∨
        (let h := full (lists G a)
         2*(q-1)*h < m ∧ (q-1)*m*h ≤ t + saving h))) ∧
  ∀ m s : Nat, 2 ≤ m → s ≤ m →
    let V := C × Fin m
    ∃ G : SimpleGraph V, (∀ u v, G.Adj u v → u.1 ≠ v.1) ∧
      ((Finset.univ : Finset (V × V)).filter
        (fun e => e.1.1 < e.2.1 ∧ ¬G.Adj e.1 e.2)).card = (q-1)*m*s - saving s ∧
      (∃ a : C → V, clique G a ∧ full (lists G a) = s) ∧
      ∀ a : C → V, clique G a → (∀ v, (lists G a v).Nonempty) ∧ s ≤ full (lists G a) := by
  intro q hq
  dsimp only
  refine ⟨?_, ?_⟩
  · intro n m z G hP ht
    obtain ⟨a, hza, hcl, hmiss⟩ := PEqualNP.Outside.L_lib_3368.exists_good q n m z G _
      (fun e => by simp only [Finset.mem_filter, Finset.mem_univ, true_and]) _
      (fun i v => by simp only [Finset.mem_filter, Finset.mem_univ, true_and]) hP ht
    refine ⟨a, hza, hcl, or_iff_not_imp_left.2 (fun hemp => ?_)⟩
    have hN : ∀ (start : Fin n → Finset (Fin q)),
        Finset.univ.sum (fun v => (start v).card) ≤ Fintype.card (Fin n) * q := by
      intro start
      calc Finset.univ.sum (fun v => (start v).card) ≤ Finset.univ.sum (fun _ : Fin n => q) :=
            Finset.sum_le_sum (fun v _ => (Finset.card_le_univ _).trans (by simp))
        _ = Fintype.card (Fin n) * q := by simp
    refine PEqualNP.Outside.L_lib_3368.core q n m hq z G a hza _
      (fun v => Finset.nonempty_iff_ne_empty.2 (fun h => hemp ⟨v, h⟩)) ?_ ?_ _
      (fun e => by simp only [Finset.mem_filter, Finset.mem_univ, true_and]) _
      (fun i v => by simp only [Finset.mem_filter, Finset.mem_univ, true_and]) hP ht hmiss _
      (fun v => by simp only [Finset.mem_filter, Finset.mem_univ, true_and])
    · intro v i hi
      have := PEqualNP.Outside.L_lib_3368.iter_mem_sub
        (fun L v i => ∀ u : Fin n, G.Adj u v → L u ≠ {i}) _ _ v i hi
      exact PEqualNP.Outside.L_lib_3368.mem_filter_imp (p := fun i => ¬G.Adj v (a i)) this
    · exact PEqualNP.Outside.L_lib_3368.fix_mem (fun L v i => ∀ u : Fin n, G.Adj u v → L u ≠ {i}) _ _ (hN _)
  · intro m s hm hs
    have hnotB : ∀ i : Fin q, ¬ PEqualNP.Outside.L_lib_3368.inB q m s (i, ⟨m - 1, by omega⟩) := by
      intro i h
      have h' : (m - 1) * q + i.val < s := h
      have : (m - 1) * 3 ≤ (m - 1) * q := Nat.mul_le_mul_left _ hq
      omega
    refine ⟨PEqualNP.Outside.L_lib_3368.Gr q m s, fun u v h => h.1, ?_, ?_, ?_⟩
    · exact (congrArg Finset.card (PEqualNP.Outside.L_lib_3368.filter_congr' _ (fun _ => Iff.rfl))).trans
        (PEqualNP.Outside.L_lib_3368.count_eq q m s hq hm hs)
    · have hcl : ∀ i j : Fin q, i ≠ j → (PEqualNP.Outside.L_lib_3368.Gr q m s).Adj
          (i, ⟨m - 1, by omega⟩) (j, ⟨m - 1, by omega⟩) :=
        fun i j hij => ⟨hij, iff_of_false (hnotB i) (hnotB j)⟩
      refine ⟨fun i => (i, ⟨m - 1, by omega⟩), hcl, ?_⟩
      refine (PEqualNP.Outside.L_lib_3368.full_props q m s hq (by omega) hs _ hcl).2.trans ?_
      exact if_neg (hnotB _)
    · intro a hcl
      refine ⟨(PEqualNP.Outside.L_lib_3368.full_props q m s hq (by omega) hs a hcl
        (i3 := fun _ => Classical.propDecidable _)).1, ?_⟩
      refine le_of_le_of_eq ?_ (PEqualNP.Outside.L_lib_3368.full_props q m s hq (by omega) hs a hcl).2.symm
      have : 3 * m ≤ q * m := Nat.mul_le_mul_right _ hq
      split_ifs <;> omega
