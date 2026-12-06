import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_61216

open Finset

lemma z3 (v : ZMod 3) : v = 0 ∨ v = 1 ∨ v = 2 := by
  revert v; decide

lemma z3_01 : (0 : ZMod 3) ≠ 1 := by decide
lemma z3_02 : (0 : ZMod 3) ≠ 2 := by decide
lemma z3_12 : (1 : ZMod 3) ≠ 2 := by decide

lemma unif {X : Type*} [Fintype X] (Q : X → Prop) [DecidablePred Q] (g : X → ZMod 3) (τ : X ≃ X)
    (hQ : ∀ x, Q (τ x) ↔ Q x) (hg : ∀ x, g (τ x) = g x + 1) :
    3 * ∑ x, (if Q x ∧ g x = 0 then (1:ℚ) else 0) = ∑ x, if Q x then (1:ℚ) else 0 := by
  have step : ∀ c : ZMod 3, ∑ x, (if Q x ∧ g x = c + 1 then (1:ℚ) else 0)
      = ∑ x, (if Q x ∧ g x = c then (1:ℚ) else 0) := by
    intro c
    rw [← Equiv.sum_comp τ]
    apply Finset.sum_congr rfl
    intro x _
    simp only [hQ, hg, add_left_inj]
  have h1 : ∑ x, (if Q x ∧ g x = 1 then (1:ℚ) else 0)
      = ∑ x, (if Q x ∧ g x = 0 then (1:ℚ) else 0) := by simpa using step 0
  have h2 : ∑ x, (if Q x ∧ g x = 2 then (1:ℚ) else 0)
      = ∑ x, (if Q x ∧ g x = 1 then (1:ℚ) else 0) := step 1
  have split : ∀ x, (if Q x then (1:ℚ) else 0) = (if Q x ∧ g x = 0 then 1 else 0)
      + (if Q x ∧ g x = 1 then 1 else 0) + (if Q x ∧ g x = 2 then 1 else 0) := by
    intro x
    by_cases hq : Q x
    · simp only [hq, true_and, ite_true]
      rcases z3 (g x) with hv | hv | hv <;> rw [hv] <;> simp [z3_01, z3_02, z3_12, z3_01.symm, z3_02.symm, z3_12.symm]
    · simp [hq]
  rw [Finset.sum_congr rfl (fun x _ => split x), Finset.sum_add_distrib, Finset.sum_add_distrib,
    h2, h1]
  ring

def dot {m : ℕ} (f g : Fin m → ZMod 3) : ZMod 3 := ∑ e, f e * g e

lemma dot_add_right {m : ℕ} (f s t : Fin m → ZMod 3) : dot f (s + t) = dot f s + dot f t := by
  simp [dot, mul_add, Finset.sum_add_distrib]

lemma dot_add_left {m : ℕ} (f g s : Fin m → ZMod 3) : dot (f + g) s = dot f s + dot g s := by
  simp [dot, add_mul, Finset.sum_add_distrib]

lemma dot_sub_right {m : ℕ} (f s t : Fin m → ZMod 3) : dot f (s - t) = dot f s - dot f t := by
  simp [dot, mul_sub, Finset.sum_sub_distrib]

lemma dot_sub_left {m : ℕ} (f g s : Fin m → ZMod 3) : dot (f - g) s = dot f s - dot g s := by
  simp [dot, sub_mul, Finset.sum_sub_distrib]

lemma dot_neg_right {m : ℕ} (f s : Fin m → ZMod 3) : dot f (-s) = - dot f s := by
  simp [dot]

lemma dot_neg_left {m : ℕ} (f s : Fin m → ZMod 3) : dot (-f) s = - dot f s := by
  simp [dot]

lemma dot_smul_right {m : ℕ} (f : Fin m → ZMod 3) (c : ZMod 3) (s : Fin m → ZMod 3) :
    dot f (c • s) = c * dot f s := by
  simp [dot, Finset.mul_sum, mul_left_comm]

lemma dot_smul_left {m : ℕ} (f : Fin m → ZMod 3) (c : ZMod 3) (s : Fin m → ZMod 3) :
    dot (c • f) s = c * dot f s := by
  simp [dot, Finset.mul_sum, mul_assoc]

lemma dot_single_right {m : ℕ} (f : Fin m → ZMod 3) (e : Fin m) (a : ZMod 3) :
    dot f (Pi.single e a) = f e * a := by
  simp [dot, Pi.single_apply]

lemma dot_single_left {m : ℕ} (w : Fin m → ZMod 3) (e : Fin m) (a : ZMod 3) :
    dot (Pi.single e a) w = a * w e := by
  simp [dot, Pi.single_apply]

lemma dot_zero_left {m : ℕ} (w : Fin m → ZMod 3) : dot 0 w = 0 := by simp [dot]


section
variable {k h m : ℕ} (ends : Fin m → (Fin k ⊕ Fin h) × (Fin k ⊕ Fin h))

def dd (y : Fin h → ZMod 3) : Fin m → ZMod 3 :=
  fun e => Sum.elim (fun _ : Fin k => (0 : ZMod 3)) y (ends e).2
    - Sum.elim (fun _ : Fin k => (0 : ZMod 3)) y (ends e).1

lemma elim_add (y y' : Fin h → ZMod 3) (v : Fin k ⊕ Fin h) :
    Sum.elim (fun _ : Fin k => (0 : ZMod 3)) (y + y') v
      = Sum.elim (fun _ : Fin k => (0 : ZMod 3)) y v
        + Sum.elim (fun _ : Fin k => (0 : ZMod 3)) y' v := by
  cases v <;> simp

lemma elim_smul (c : ZMod 3) (y : Fin h → ZMod 3) (v : Fin k ⊕ Fin h) :
    Sum.elim (fun _ : Fin k => (0 : ZMod 3)) (c • y) v
      = c * Sum.elim (fun _ : Fin k => (0 : ZMod 3)) y v := by
  cases v <;> simp

lemma dd_add (y y' : Fin h → ZMod 3) : dd ends (y + y') = dd ends y + dd ends y' := by
  funext e; simp only [dd, elim_add, Pi.add_apply]; ring

lemma dd_smul (c : ZMod 3) (y : Fin h → ZMod 3) : dd ends (c • y) = c • dd ends y := by
  funext e; simp only [dd, elim_smul, Pi.smul_apply, smul_eq_mul]; ring

lemma dd_neg (y : Fin h → ZMod 3) : dd ends (-y) = - dd ends y := by
  have := dd_smul ends (-1) y
  simpa using this

def bal (f : Fin m → ZMod 3) : Prop := ∀ y : Fin h → ZMod 3, dot f (dd ends y) = 0

def Tm (D : Finset (Fin m)) (f : Fin m → ZMod 3) : Prop := bal ends f ∧ ∀ e ∈ D, f e = 0

def cnt (D : Finset (Fin m)) (t : Fin m → ZMod 3) : ℕ :=
  ((Finset.univ : Finset (Fin h → ZMod 3)).filter (fun y => ∀ e ∉ D, dd ends y e ≠ t e)).card

def Nn (h : ℕ) (D : Finset (Fin m)) : ℚ := 3^h * 3^D.card * 2^(m-D.card)

def nu (D : Finset (Fin m)) (t : Fin m → ZMod 3) : ℚ :=
  (cnt ends D t : ℚ) / (3^h * 3^D.card * 2^(m-D.card))

def pr (D : Finset (Fin m)) (f : Fin m → ZMod 3) : ℚ :=
  ∑ s ∈ (Finset.univ : Finset (Fin m → ZMod 3)).filter (fun s => dot f s = 0), nu ends D s

def JJ (D : Finset (Fin m)) (f : Fin m → ZMod 3) : ℚ :=
  ∑ p : (Fin m → ZMod 3) × (Fin h → ZMod 3),
    if (∀ e ∉ D, dd ends p.2 e ≠ p.1 e) ∧ dot f p.1 = 0 then 1 else 0

def SS (D : Finset (Fin m)) : ℚ :=
  ∑ p : (Fin m → ZMod 3) × (Fin h → ZMod 3), if (∀ e ∉ D, dd ends p.2 e ≠ p.1 e) then 1 else 0

lemma Nn_pos (D : Finset (Fin m)) : 0 < Nn (m := m) h D := by unfold Nn; positivity

lemma pr_eq (D : Finset (Fin m)) (f : Fin m → ZMod 3) : pr ends D f = JJ ends D f / Nn h D := by
  unfold pr nu cnt JJ Nn
  rw [← Finset.sum_div]
  congr 1
  rw [Finset.sum_filter, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro s _
  by_cases hs : dot f s = 0
  · rw [Finset.natCast_card_filter]; simp [hs]
  · simp [hs]

lemma count_avoid (D : Finset (Fin m)) (c : Fin m → ZMod 3) :
    ∑ s : Fin m → ZMod 3, (if ∀ e ∉ D, c e ≠ s e then (1:ℚ) else 0)
      = 3^D.card * 2^(m-D.card) := by
  have h1 : ∀ s : Fin m → ZMod 3, (if ∀ e ∉ D, c e ≠ s e then (1:ℚ) else 0)
      = ∏ e, (if e ∈ D ∨ c e ≠ s e then (1:ℚ) else 0) := by
    intro s
    rw [Finset.prod_boole]
    congr 1
    apply propext
    constructor
    · intro H e _
      by_cases he : e ∈ D
      · exact Or.inl he
      · exact Or.inr (H e he)
    · intro H e he
      exact (H e (Finset.mem_univ _)).resolve_left he
  simp_rw [h1]
  rw [← Fintype.prod_sum (fun e a => if e ∈ D ∨ c e ≠ a then (1:ℚ) else 0)]
  have h2 : ∀ e, ∑ a : ZMod 3, (if e ∈ D ∨ c e ≠ a then (1:ℚ) else 0)
      = if e ∈ D then 3 else 2 := by
    intro e
    by_cases he : e ∈ D
    · simp [he]
    · simp only [he, false_or, ite_false]
      rw [Finset.sum_boole]
      rw [Finset.filter_ne]
      rw [Finset.card_erase_of_mem (Finset.mem_univ _)]
      simp
  simp_rw [h2]
  rw [Finset.prod_ite]
  simp only [Finset.prod_const]
  rw [Finset.filter_mem_eq_inter, Finset.univ_inter]
  congr 2
  rw [Finset.filter_not, Finset.filter_mem_eq_inter, Finset.univ_inter,
    ← Finset.compl_eq_univ_sdiff, Finset.card_compl]
  simp

lemma SS_eq (D : Finset (Fin m)) : SS ends D = Nn h D := by
  unfold SS Nn
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  simp only [count_avoid]
  simp
  ring


lemma pr_notT (D : Finset (Fin m)) (f : Fin m → ZMod 3) (hT : ¬ Tm ends D f) :
    pr ends D f = 1/3 := by
  have h3 : 3 * JJ ends D f = SS ends D := by
    unfold JJ SS
    by_cases hz : ∀ e ∈ D, f e = 0
    · have hb : ¬ bal ends f := fun hb => hT ⟨hb, hz⟩
      unfold bal at hb
      push_neg at hb
      obtain ⟨y0, hy0⟩ := hb
      set y1 := (dot f (dd ends y0))⁻¹ • y0 with hy1
      have hd1 : dot f (dd ends y1) = 1 := by
        rw [hy1, dd_smul, dot_smul_right, inv_mul_cancel₀ hy0]
      exact unif (fun p : (Fin m → ZMod 3) × (Fin h → ZMod 3) => ∀ e ∉ D, dd ends p.2 e ≠ p.1 e)
        (fun p => dot f p.1) (Equiv.addRight (dd ends y1, y1))
        (by
          intro p
          simp only [Equiv.coe_addRight, Prod.fst_add, Prod.snd_add, dd_add, Pi.add_apply,
            ne_eq, add_left_inj])
        (by
          intro p
          simp only [Equiv.coe_addRight, Prod.fst_add, dot_add_right, hd1])
    · push_neg at hz
      obtain ⟨e, he, hfe⟩ := hz
      exact unif (fun p : (Fin m → ZMod 3) × (Fin h → ZMod 3) => ∀ e ∉ D, dd ends p.2 e ≠ p.1 e)
        (fun p => dot f p.1) (Equiv.addRight (Pi.single e (f e)⁻¹, 0))
        (by
          intro p
          simp only [Equiv.coe_addRight, Prod.fst_add, Prod.snd_add, add_zero, Pi.add_apply]
          apply forall_congr'
          intro e'
          apply imp_congr_right
          intro he'
          have hne : e' ≠ e := fun hh => he' (hh ▸ he)
          rw [Pi.single_eq_of_ne hne, add_zero])
        (by
          intro p
          simp only [Equiv.coe_addRight, Prod.fst_add, dot_add_right, dot_single_right,
            mul_inv_cancel₀ hfe])
  rw [pr_eq, SS_eq] at *
  have hN := Nn_pos (h := h) D
  rw [div_eq_iff hN.ne']
  linarith

lemma pr_insert (D : Finset (Fin m)) (f : Fin m → ZMod 3) (e : Fin m) (he : e ∉ D)
    (hfe : f e = 0) : pr ends D f = pr ends (insert e D) f := by
  rw [pr_eq, pr_eq]
  have hU := unif (fun p : (Fin m → ZMod 3) × (Fin h → ZMod 3) =>
      (∀ e' ∉ insert e D, dd ends p.2 e' ≠ p.1 e') ∧ dot f p.1 = 0)
    (fun p => p.1 e - dd ends p.2 e) (Equiv.addRight (Pi.single e 1, 0))
    (by
      intro p
      simp only [Equiv.coe_addRight, Prod.fst_add, Prod.snd_add, add_zero, Pi.add_apply,
        dot_add_right, dot_single_right, hfe, zero_mul]
      apply and_congr_left'
      apply forall_congr'
      intro e'
      apply imp_congr_right
      intro he'
      have hne : e' ≠ e := fun hh => he' (hh ▸ Finset.mem_insert_self _ _)
      rw [Pi.single_eq_of_ne hne, add_zero])
    (by
      intro p
      simp only [Equiv.coe_addRight, Prod.fst_add, Prod.snd_add, add_zero, Pi.add_apply,
        Pi.single_eq_same]
      ring)
  have hJ : 3 * JJ ends D f = 2 * JJ ends (insert e D) f := by
    have key : ∀ p : (Fin m → ZMod 3) × (Fin h → ZMod 3),
        (if (∀ e' ∉ D, dd ends p.2 e' ≠ p.1 e') ∧ dot f p.1 = 0 then (1:ℚ) else 0)
        = (if (∀ e' ∉ insert e D, dd ends p.2 e' ≠ p.1 e') ∧ dot f p.1 = 0 then 1 else 0)
          - (if ((∀ e' ∉ insert e D, dd ends p.2 e' ≠ p.1 e') ∧ dot f p.1 = 0)
              ∧ p.1 e - dd ends p.2 e = 0 then 1 else 0) := by
      intro p
      have hiff : (∀ e' ∉ D, dd ends p.2 e' ≠ p.1 e')
          ↔ (∀ e' ∉ insert e D, dd ends p.2 e' ≠ p.1 e') ∧ dd ends p.2 e ≠ p.1 e := by
        constructor
        · intro H
          refine ⟨fun e' he' => H e' (fun hh => he' (Finset.mem_insert_of_mem hh)), H e he⟩
        · rintro ⟨H, H2⟩ e' he'
          by_cases hee : e' = e
          · subst hee; exact H2
          · exact H e' (by simp [hee, he'])
      have hg : p.1 e - dd ends p.2 e = 0 ↔ ¬ dd ends p.2 e ≠ p.1 e := by
        rw [sub_eq_zero, not_not, eq_comm]
      simp only [hiff]
      by_cases A : ∀ e' ∉ insert e D, dd ends p.2 e' ≠ p.1 e'
      · by_cases B : dd ends p.2 e ≠ p.1 e
        · have : ¬ (p.1 e - dd ends p.2 e = 0) := fun hh => (hg.mp hh) B
          simp [A, B, this]
        · have : (p.1 e - dd ends p.2 e = 0) := hg.mpr B
          simp [A, B, this]
      · rw [if_neg (fun hh => A hh.1.1), if_neg (fun hh => A hh.1), if_neg (fun hh => A hh.1.1)]
        simp
    unfold JJ
    rw [Finset.sum_congr rfl (fun p _ => key p), Finset.sum_sub_distrib]
    linarith
  have hcard : D.card < m := by
    have := Finset.card_le_univ (insert e D)
    rw [Finset.card_insert_of_notMem he, Fintype.card_fin] at this
    omega
  have hN : 2 * Nn h (insert e D) = 3 * Nn h D := by
    unfold Nn
    rw [Finset.card_insert_of_notMem he]
    obtain ⟨r, hr⟩ : ∃ r, m - D.card = r + 1 := ⟨m - D.card - 1, by omega⟩
    have : m - (D.card + 1) = r := by omega
    rw [hr, this]
    ring
  have h1 := Nn_pos (h := h) D
  have h2 := Nn_pos (h := h) (insert e D)
  rw [div_eq_div_iff h1.ne' h2.ne']
  linear_combination (Nn h (insert e D) / 3) * hJ + (JJ ends (insert e D) f / 3) * hN

lemma pr_empty (f : Fin m → ZMod 3) (D : Finset (Fin m)) (hz : ∀ e ∈ D, f e = 0) :
    pr ends D f = pr ends ∅ f := by
  induction D using Finset.induction_on with
  | empty => rfl
  | insert e D he ih =>
    rw [← pr_insert ends D f e he (hz e (Finset.mem_insert_self _ _))]
    exact ih (fun x hx => hz x (Finset.mem_insert_of_mem hx))

lemma pr_bal_ne (f : Fin m → ZMod 3) (hb : bal ends f) : pr ends ∅ f ≠ 1/3 := by
  rw [pr_eq]
  have hJ : JJ ends ∅ f = 3^h * ∑ u : Fin m → ZMod 3,
      (if (∀ e, u e ≠ 0) ∧ dot f u = 0 then (1:ℚ) else 0) := by
    unfold JJ
    rw [Fintype.sum_prod_type, Finset.sum_comm]
    have inner : ∀ y : Fin h → ZMod 3, ∑ s : Fin m → ZMod 3,
        (if (∀ e ∉ (∅ : Finset (Fin m)), dd ends y e ≠ s e) ∧ dot f s = 0 then (1:ℚ) else 0)
        = ∑ u : Fin m → ZMod 3, (if (∀ e, u e ≠ 0) ∧ dot f u = 0 then (1:ℚ) else 0) := by
      intro y
      rw [← Equiv.sum_comp (Equiv.addRight (dd ends y))]
      apply Finset.sum_congr rfl
      intro u _
      simp only [Equiv.coe_addRight, Pi.add_apply, dot_add_right, hb y, add_zero,
        Finset.notMem_empty, not_false_eq_true, forall_const]
      congr 1
      apply propext
      constructor
      · rintro ⟨H, H2⟩; refine ⟨fun e hh => H e ?_, H2⟩; rw [hh, zero_add]
      · rintro ⟨H, H2⟩; refine ⟨fun e hh => H e ?_, H2⟩
        have := congrArg (fun z => z - dd ends y e) hh
        simpa using this.symm
    simp only [inner]
    simp
  rw [hJ, Finset.sum_boole]
  intro H
  unfold Nn at H
  simp only [Finset.card_empty, pow_zero, mul_one, Nat.sub_zero] at H
  have h3 : ((3 * ((Finset.univ.filter
      (fun u : Fin m → ZMod 3 => (∀ e, u e ≠ 0) ∧ dot f u = 0)).card) : ℕ) : ℚ) = ((2^m : ℕ) : ℚ) := by
    push_cast
    have hp : (0:ℚ) < 3^h := by positivity
    have hq : (0:ℚ) < 2^m := by positivity
    field_simp at H
    linarith
  have h4 := Nat.cast_injective h3
  have h5 : 3 ∣ 2^m := ⟨_, h4.symm⟩
  have := (Nat.Prime.dvd_of_dvd_pow Nat.prime_three h5)
  omega


lemma nu_neg (D : Finset (Fin m)) (t : Fin m → ZMod 3) : nu ends D (-t) = nu ends D t := by
  unfold nu cnt
  congr 2
  apply Finset.card_equiv (Equiv.neg _)
  intro y
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Equiv.neg_apply, dd_neg,
    Pi.neg_apply, ne_eq, neg_eq_iff_eq_neg]

lemma pr_sum (D : Finset (Fin m)) (f : Fin m → ZMod 3) :
    pr ends D f = ∑ s, if dot f s = 0 then nu ends D s else 0 := by
  unfold pr; rw [Finset.sum_filter]

end

lemma cntf {m : ℕ} (w : Fin m → ZMod 3) (hw : w ≠ 0) :
    3 * ∑ f : Fin m → ZMod 3, (if dot f w = 0 then (1:ℚ) else 0) = 3^m := by
  obtain ⟨e, he⟩ := Function.ne_iff.mp hw
  have := unif (fun _ : Fin m → ZMod 3 => True) (fun f => dot f w)
    (Equiv.addRight (Pi.single e (w e)⁻¹))
    (by intro x; simp)
    (by
      intro x
      simp only [Equiv.coe_addRight, dot_add_left, dot_single_left]
      rw [inv_mul_cancel₀ he])
  simp only [true_and, ite_true] at this
  rw [this]
  simp

lemma inv0 {m : ℕ} (δ : (Fin m → ZMod 3) → ℚ) (hsym : ∀ s, δ (-s) = δ s)
    (h0 : ∀ f, ∑ s, (if dot f s = 0 then δ s else 0) = 0) : ∀ t, δ t = 0 := by
  have htot : ∑ s, δ s = 0 := by
    have := h0 0
    simpa [dot_zero_left] using this
  have hall : ∀ f c, ∑ s, (if dot f s = c then δ s else 0) = 0 := by
    intro f
    have h12 : ∑ s, (if dot f s = 1 then δ s else 0) = ∑ s, (if dot f s = 2 then δ s else 0) := by
      rw [← Equiv.sum_comp (Equiv.neg _)]
      apply Finset.sum_congr rfl
      intro s _
      simp only [Equiv.neg_apply, dot_neg_right, hsym]
      have : (-dot f s = 1) ↔ dot f s = 2 := by
        rw [neg_eq_iff_eq_neg]; rfl
      simp only [this]
    have hsplit : ∀ s, δ s = (if dot f s = 0 then δ s else 0) + (if dot f s = 1 then δ s else 0)
        + (if dot f s = 2 then δ s else 0) := by
      intro s
      rcases z3 (dot f s) with hv | hv | hv <;> rw [hv] <;>
        simp [z3_01, z3_02, z3_12, z3_01.symm, z3_02.symm, z3_12.symm]
    have hsum : ∑ s, δ s = ∑ s, (if dot f s = 0 then δ s else 0)
        + ∑ s, (if dot f s = 1 then δ s else 0) + ∑ s, (if dot f s = 2 then δ s else 0) := by
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl (fun s _ => hsplit s)
    rw [htot, h0 f, h12] at hsum
    have h2 : ∑ s, (if dot f s = 2 then δ s else 0) = 0 := by linarith
    intro c
    rcases z3 c with hc | hc | hc <;> subst hc
    · exact h0 f
    · rw [h12, h2]
    · exact h2
  intro t
  have hz : ∑ f : Fin m → ZMod 3, ∑ s, (if dot f s = dot f t then δ s else 0) = 0 := by
    apply Finset.sum_eq_zero
    intro f _
    exact hall f _
  have hrw : ∀ f s, (if dot f s = dot f t then δ s else 0)
      = δ s * (if dot f (s - t) = 0 then (1:ℚ) else 0) := by
    intro f s
    simp only [dot_sub_right, sub_eq_zero]
    split_ifs <;> simp
  simp only [hrw] at hz
  rw [Finset.sum_comm] at hz
  simp only [← Finset.mul_sum] at hz
  have hc : ∀ s, ∑ f : Fin m → ZMod 3, (if dot f (s - t) = 0 then (1:ℚ) else 0)
      = 3^m / 3 + (if s = t then 2 * 3^m / 3 else 0) := by
    intro s
    by_cases hst : s = t
    · subst hst
      simp only [sub_self, ite_true]
      have : ∀ f : Fin m → ZMod 3, dot f 0 = 0 := by intro f; simp [dot]
      simp only [this, ite_true]
      simp
      ring
    · have := cntf (s - t) (sub_ne_zero.mpr hst)
      simp only [hst, ite_false]
      linarith
  simp only [hc, mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, htot, zero_mul, zero_add,
    mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true] at hz
  have hp : (0:ℚ) < 3^m := by positivity
  nlinarith

section
variable {k h m : ℕ} (ends : Fin m → (Fin k ⊕ Fin h) × (Fin k ⊕ Fin h))

def suppF (f : Fin m → ZMod 3) : Finset (Fin m) :=
  (Finset.univ : Finset (Fin m)).filter (fun e => f e ≠ 0)

def circF (f : Fin m → ZMod 3) : Prop :=
  f ≠ 0 ∧ bal ends f ∧ ∀ g : Fin m → ZMod 3, g ≠ 0 → bal ends g → ¬ suppF g ⊂ suppF f

lemma bal_comb (f g : Fin m → ZMod 3) (a : ZMod 3) (hf : bal ends f) (hg : bal ends g) :
    bal ends (f - a • g) := by
  intro y
  rw [dot_sub_left, dot_smul_left, hf y, hg y]
  ring

lemma bal_neg (f : Fin m → ZMod 3) (hf : bal ends f) : bal ends (-f) := by
  intro y; rw [dot_neg_left, hf y, neg_zero]

lemma circ_exists (n : ℕ) : ∀ f : Fin m → ZMod 3, (suppF f).card ≤ n → bal ends f →
    ∀ e, f e ≠ 0 → ∃ c, circF ends c ∧ suppF c ⊆ suppF f ∧ c e ≠ 0 := by
  induction n with
  | zero =>
    intro f hc _ e he
    have : e ∈ suppF f := by simp [suppF, he]
    have := Finset.card_pos.mpr ⟨e, this⟩
    omega
  | succ n ih =>
    intro f hc hb e he
    by_cases hmin : ∀ g : Fin m → ZMod 3, g ≠ 0 → bal ends g → ¬ suppF g ⊂ suppF f
    · refine ⟨f, ⟨?_, hb, hmin⟩, le_rfl, he⟩
      intro hf0; apply he; rw [hf0]; rfl
    · push_neg at hmin
      obtain ⟨g, hg0, hgb, hgs⟩ := hmin
      have hlt := Finset.card_lt_card hgs
      by_cases hge : g e ≠ 0
      · obtain ⟨c, hc1, hc2, hc3⟩ := ih g (by omega) hgb e hge
        exact ⟨c, hc1, hc2.trans hgs.subset, hc3⟩
      · push_neg at hge
        obtain ⟨e', he'⟩ := Function.ne_iff.mp hg0
        have he'0 : g e' ≠ 0 := he'
        set f' := f - (f e' * (g e')⁻¹) • g with hf'
        have hsub : suppF f' ⊆ suppF f := by
          intro x hx
          simp only [suppF, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
          intro hfx
          apply hx
          have hgx : g x = 0 := by
            by_contra hgx
            have : x ∈ suppF g := by simp [suppF, hgx]
            have := hgs.subset this
            simp [suppF, hfx] at this
          simp [hf', hfx, hgx]
        have he'f : e' ∈ suppF f := hgs.subset (by simp [suppF, he'0])
        have he'f' : e' ∉ suppF f' := by
          simp only [suppF, Finset.mem_filter, Finset.mem_univ, true_and, not_not]
          simp only [hf', Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
          rw [mul_assoc, inv_mul_cancel₀ he'0, mul_one, sub_self]
        have hss : suppF f' ⊂ suppF f :=
          Finset.ssubset_iff_subset_ne.mpr ⟨hsub, fun hh => he'f' (hh ▸ he'f)⟩
        have hlt2 := Finset.card_lt_card hss
        have hfe' : f' e ≠ 0 := by
          simp only [hf', Pi.sub_apply, Pi.smul_apply, smul_eq_mul, hge, mul_zero, sub_zero]
          exact he
        obtain ⟨c, hc1, hc2, hc3⟩ := ih f' (by omega) (bal_comb ends _ _ _ hb hgb) e hfe'
        exact ⟨c, hc1, hc2.trans hsub, hc3⟩

lemma circ_mult (c g : Fin m → ZMod 3) (hc : circF ends c) (hg : bal ends g)
    (hz : ∀ e, c e = 0 → g e = 0) : g = 0 ∨ g = c ∨ g = -c := by
  obtain ⟨hc0, hcb, hcm⟩ := hc
  obtain ⟨e0, he0⟩ := Function.ne_iff.mp hc0
  have he0' : c e0 ≠ 0 := he0
  set a := g e0 * (c e0)⁻¹ with ha
  set g' := g - a • c with hg'
  have hg'0 : g' = 0 := by
    by_contra hne
    apply hcm g' hne (bal_comb ends _ _ _ hg hcb)
    refine Finset.ssubset_iff_subset_ne.mpr ⟨?_, ?_⟩
    · intro x hx
      simp only [suppF, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
      intro hcx
      apply hx
      simp [hg', hcx, hz x hcx]
    · intro hh
      have : e0 ∈ suppF c := by simp [suppF, he0']
      rw [← hh] at this
      simp only [suppF, Finset.mem_filter, Finset.mem_univ, true_and] at this
      apply this
      simp only [hg', ha, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      rw [mul_assoc, inv_mul_cancel₀ he0', mul_one, sub_self]
  have hga : g = a • c := by
    have := hg'0
    rw [hg', sub_eq_zero] at this
    exact this
  rcases z3 a with h0 | h1 | h2
  · left; rw [hga, h0, zero_smul]
  · right; left; rw [hga, h1, one_smul]
  · right; right; rw [hga, h2]
    have : (2 : ZMod 3) = -1 := by decide
    rw [this, neg_one_smul]

end

section
variable {k h m : ℕ} (ends : Fin m → (Fin k ⊕ Fin h) × (Fin k ⊕ Fin h))

lemma prEq (D E : Finset (Fin m)) (f : Fin m → ZMod 3) (hT : Tm ends D f ↔ Tm ends E f) :
    pr ends D f = pr ends E f := by
  by_cases hD : Tm ends D f
  · rw [pr_empty ends f D hD.2, pr_empty ends f E (hT.mp hD).2]
  · rw [pr_notT ends D f hD, pr_notT ends E f (fun hh => hD (hT.mpr hh))]

lemma prNe (D E : Finset (Fin m)) (f : Fin m → ZMod 3) (hD : Tm ends D f) (hE : ¬ Tm ends E f) :
    pr ends D f ≠ pr ends E f := by
  rw [pr_empty ends f D hD.2, pr_notT ends E f hE]
  exact pr_bal_ne ends f hD.1

lemma prInv (D E : Finset (Fin m)) (hp : ∀ f, pr ends D f = pr ends E f) :
    ∀ t, nu ends D t = nu ends E t := by
  intro t
  have := inv0 (fun s => nu ends D s - nu ends E s)
    (by intro s; simp only [nu_neg])
    (by
      intro f
      have h1 := hp f
      rw [pr_sum, pr_sum] at h1
      show ∑ s, (if dot f s = 0 then nu ends D s - nu ends E s else 0) = 0
      have : ∑ s, (if dot f s = 0 then nu ends D s - nu ends E s else 0)
          = (∑ s, if dot f s = 0 then nu ends D s else 0)
            - ∑ s, if dot f s = 0 then nu ends E s else 0 := by
        rw [← Finset.sum_sub_distrib]
        apply Finset.sum_congr rfl
        intro s _
        split_ifs <;> simp
      rw [this, h1, sub_self]) t
  linarith

end

theorem main :
∀ k h m : ℕ,
  let F := ZMod 3
  let V := Fin k ⊕ Fin h
  let I := Fin m
  let W := I → F
  let allE := (Finset.univ : Finset I)
  ∀ ends : I → V × V,
    let diff := fun (y : V → F) (e : I) => y (ends e).2 - y (ends e).1
    let dot := fun (f g : W) => ∑ e : I, f e * g e
    let supp := fun f : W => allE.filter (fun e => f e ≠ 0)
    let bal := fun f : W => ∀ y : Fin h → F, dot f (diff (Sum.elim (fun _ => 0) y)) = 0
    let circ := fun f : W => f ≠ 0 ∧ bal f ∧
      ∀ g : W, g ≠ 0 → bal g → ¬ supp g ⊂ supp f
    let mass := fun (D : Finset I) (x : Fin k → F) (s : W) =>
      (((Finset.univ : Finset (Fin h → F)).filter (fun y => ∀ e ∉ D,
        diff (Sum.elim x y) e ≠ s e)).card : ℚ) /
          (3^h * 3^D.card * 2^(m-D.card) : ℚ)
    let probe := fun (D : Finset I) (f : W) =>
      ∑ s ∈ (Finset.univ : Finset W).filter (fun s => dot f s = 0), mass D (fun _ => 0) s
    let same := fun (D E : Finset I) => ∀ x s, mass D x s = mass E x s
    let agree := fun (B : Finset W) (D E : Finset I) => ∀ f ∈ B, probe D f = probe E f
    ∀ B : Finset W,
      ((∀ D E : Finset I, agree B D E → same D E) ↔
        ∀ f : W, circ f → f ∈ B ∨ -f ∈ B) ∧
      ((∀ D : Finset I, agree B D allE → same D allE) ↔
        ∀ f : W, circ f → f ∈ B ∨ -f ∈ B) := by
  intro k h m F V I W allE ends diff dot0 supp bal0 circ mass probe same agree B
  have hmass : ∀ (D : Finset I) (x : Fin k → F) (s : W),
      mass D x s = nu ends D (fun e => s e - diff (Sum.elim x (fun _ => 0)) e) := by
    intro D x s
    simp only [mass, nu, cnt]
    congr 3
    apply Finset.filter_congr
    intro y _
    apply forall_congr'; intro e; apply imp_congr_right; intro _
    simp only [diff, dd]
    generalize ends e = p
    obtain ⟨u, v⟩ := p
    constructor
    · intro H HH; apply H
      cases u <;> cases v <;> simp at HH ⊢ <;> linear_combination HH
    · intro H HH; apply H
      cases u <;> cases v <;> simp at HH ⊢ <;> linear_combination HH
  have key1 : ∀ D E : Finset I, (∀ f, (Tm ends D f ↔ Tm ends E f)) → same D E := by
    intro D E hT x s
    rw [hmass, hmass]
    exact prInv ends D E (fun f => prEq ends D E f (hT f)) _
  have keyX : (∀ f : W, circ f → f ∈ B ∨ -f ∈ B) → ∀ D E, agree B D E → same D E := by
    intro hB D E hag
    apply key1
    have dir : ∀ D E : Finset I, agree B D E → ∀ f, Tm ends D f → Tm ends E f := by
      intro D E hag f hTD
      refine ⟨hTD.1, ?_⟩
      intro e he
      by_contra hfe
      obtain ⟨c, hc, hsub, hce⟩ := circ_exists ends _ f le_rfl hTD.1 e hfe
      have hTc : Tm ends D c := by
        refine ⟨hc.2.1, ?_⟩
        intro x hx
        by_contra hcx
        have : x ∈ suppF c := by simp [suppF, hcx]
        have := hsub this
        simp [suppF, hTD.2 x hx] at this
      have hTc' : Tm ends D (-c) := ⟨bal_neg ends c hc.2.1, fun x hx => by simp [hTc.2 x hx]⟩
      rcases hB c hc with hm | hm
      · have hpe : pr ends D c = pr ends E c := hag c hm
        by_cases hE : Tm ends E c
        · exact hce (hE.2 e he)
        · exact prNe ends D E c hTc hE hpe
      · have hpe : pr ends D (-c) = pr ends E (-c) := hag (-c) hm
        by_cases hE : Tm ends E (-c)
        · have := hE.2 e he
          simp only [Pi.neg_apply, neg_eq_zero] at this
          exact hce this
        · exact prNe ends D E (-c) hTc' hE hpe
    intro f
    exact ⟨dir D E hag f, dir E D (fun g hg => (hag g hg).symm) f⟩
  have keyY : ¬ (∀ f : W, circ f → f ∈ B ∨ -f ∈ B) →
      ∃ D : Finset I, agree B D allE ∧ ¬ same D allE := by
    intro hn
    push_neg at hn
    obtain ⟨c, hc, hcB, hncB⟩ := hn
    have hcF : circF ends c := hc
    refine ⟨Finset.univ.filter (fun e => c e = 0), ?_, ?_⟩
    · intro f hf
      apply prEq
      have hU : Tm ends allE f ↔ f = 0 := by
        constructor
        · intro hT; funext e; exact hT.2 e (Finset.mem_univ e)
        · intro hf0; subst hf0
          exact ⟨fun y => dot_zero_left _, fun _ _ => rfl⟩
      rw [hU]
      constructor
      · intro hT
        rcases circ_mult ends c f hcF hT.1 (fun e he => hT.2 e (by simp [he])) with h0 | h1 | h2
        · exact h0
        · exact absurd (h1 ▸ hf) hcB
        · exact absurd (h2 ▸ hf) hncB
      · intro hf0; subst hf0
        exact ⟨fun y => dot_zero_left _, fun _ _ => rfl⟩
    · intro hs
      have hnu : ∀ s, nu ends (Finset.univ.filter (fun e => c e = 0)) s = nu ends allE s :=
        fun s => hs (fun _ => 0) s
      have hpr : pr ends (Finset.univ.filter (fun e => c e = 0)) c = pr ends allE c := by
        unfold pr
        exact Finset.sum_congr rfl (fun s _ => hnu s)
      refine prNe ends _ allE c ⟨hcF.2.1, fun e he => by simpa using he⟩ ?_ hpr
      intro hT
      apply hcF.1
      funext e
      exact hT.2 e (Finset.mem_univ e)
  refine ⟨⟨fun H => ?_, fun hB D E => keyX hB D E⟩, ⟨fun H => ?_, fun hB D => keyX hB D allE⟩⟩
  · by_contra hn
    obtain ⟨D, hag, hns⟩ := keyY hn
    exact hns (H D allE hag)
  · by_contra hn
    obtain ⟨D, hag, hns⟩ := keyY hn
    exact hns (H D hag)

end PEqualNP.Outside.L_meta_61216

theorem PEqualNP.Outside.L_meta_61216 :
letI : ∀ P : Prop, Decidable P := Classical.propDecidable
∀ k h m : ℕ,
  let F := ZMod 3
  let V := Fin k ⊕ Fin h
  let I := Fin m
  let W := I → F
  let allE := (Finset.univ : Finset I)
  ∀ ends : I → V × V,
    let diff := fun (y : V → F) (e : I) => y (ends e).2 - y (ends e).1
    let dot := fun (f g : W) => ∑ e : I, f e * g e
    let supp := fun f : W => allE.filter (fun e => f e ≠ 0)
    let bal := fun f : W => ∀ y : Fin h → F, dot f (diff (Sum.elim (fun _ => 0) y)) = 0
    let circ := fun f : W => f ≠ 0 ∧ bal f ∧
      ∀ g : W, g ≠ 0 → bal g → ¬ supp g ⊂ supp f
    let mass := fun (D : Finset I) (x : Fin k → F) (s : W) =>
      (((Finset.univ : Finset (Fin h → F)).filter (fun y => ∀ e ∉ D,
        diff (Sum.elim x y) e ≠ s e)).card : ℚ) /
          (3^h * 3^D.card * 2^(m-D.card) : ℚ)
    let probe := fun (D : Finset I) (f : W) =>
      ∑ s ∈ (Finset.univ : Finset W).filter (fun s => dot f s = 0), mass D (fun _ => 0) s
    let same := fun (D E : Finset I) => ∀ x s, mass D x s = mass E x s
    let agree := fun (B : Finset W) (D E : Finset I) => ∀ f ∈ B, probe D f = probe E f
    ∀ B : Finset W,
      ((∀ D E : Finset I, agree B D E → same D E) ↔
        ∀ f : W, circ f → f ∈ B ∨ -f ∈ B) ∧
      ((∀ D : Finset I, agree B D allE → same D allE) ↔
        ∀ f : W, circ f → f ∈ B ∨ -f ∈ B) := by
  intro k h m
  convert PEqualNP.Outside.L_meta_61216.main k h m
  all_goals (beta_reduce; congr! 2 <;> (try ext) <;> congr!)
