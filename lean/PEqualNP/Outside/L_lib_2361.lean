import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_2361
open Classical

section cover
variable {n m d : ℕ} (src dst : Fin m → Fin n)

def J (π : Fin m → Equiv.Perm (Fin d)) (x y : Fin n × Fin d) : Prop :=
  ∃ e, (x.1 = src e ∧ y.1 = dst e ∧ π e x.2 = y.2) ∨
    (y.1 = src e ∧ x.1 = dst e ∧ π e y.2 = x.2)

def Je (e : Fin m) (π : Fin m → Equiv.Perm (Fin d)) (x y : Fin n × Fin d) : Prop :=
  ∃ e', e' ≠ e ∧ ((x.1 = src e' ∧ y.1 = dst e' ∧ π e' x.2 = y.2) ∨
    (y.1 = src e' ∧ x.1 = dst e' ∧ π e' y.2 = x.2))

def AW (e : Fin m) (x y : Fin n) : Prop :=
  ∃ j : Fin m, j ≠ e ∧ ((src j = x ∧ dst j = y) ∨ (src j = y ∧ dst j = x))

lemma J_symm (π : Fin m → Equiv.Perm (Fin d)) {x y} (h : J src dst π x y) :
    J src dst π y x := by
  obtain ⟨e, h | h⟩ := h
  · exact ⟨e, Or.inr h⟩
  · exact ⟨e, Or.inl h⟩

lemma RJ_symm (π : Fin m → Equiv.Perm (Fin d)) {x y}
    (h : Relation.ReflTransGen (J src dst π) x y) :
    Relation.ReflTransGen (J src dst π) y x := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hbc ih => exact Relation.ReflTransGen.head (J_symm src dst π hbc) ih

lemma fiber_edge (e : Fin m) (π : Fin m → Equiv.Perm (Fin d)) (Z : Finset (Fin n × Fin d))
    (hZ : ∀ x y, Je src dst e π x y → (x ∈ Z ↔ y ∈ Z)) (j : Fin m) (hj : j ≠ e) :
    (Finset.univ.filter (fun s => (src j, s) ∈ Z)).card =
      (Finset.univ.filter (fun s => (dst j, s) ∈ Z)).card := by
  apply Finset.card_bij (fun s _ => π j s)
  · intro s hs
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs ⊢
    exact (hZ (src j, s) (dst j, π j s) ⟨j, hj, Or.inl ⟨rfl, rfl, rfl⟩⟩).1 hs
  · intro a _ b _ h; exact (π j).injective h
  · intro t ht
    refine ⟨(π j).symm t, ?_, by simp⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht ⊢
    exact (hZ (src j, (π j).symm t) (dst j, t) ⟨j, hj, Or.inl ⟨rfl, rfl, by simp⟩⟩).2 ht

lemma fiber_path (e : Fin m) (π : Fin m → Equiv.Perm (Fin d)) (Z : Finset (Fin n × Fin d))
    (hZ : ∀ x y, Je src dst e π x y → (x ∈ Z ↔ y ∈ Z)) {u w : Fin n}
    (h : Relation.ReflTransGen (AW src dst e) u w) :
    (Finset.univ.filter (fun s => (u, s) ∈ Z)).card =
      (Finset.univ.filter (fun s => (w, s) ∈ Z)).card := by
  induction h with
  | refl => rfl
  | tail _ hbc ih =>
    rw [ih]
    obtain ⟨j, hj, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ := hbc
    · subst h1; subst h2; exact fiber_edge src dst e π Z hZ j hj
    · subst h1; subst h2; exact (fiber_edge src dst e π Z hZ j hj).symm

lemma cycle_mem (e : Fin m) (π : Fin m → Equiv.Perm (Fin d)) (Z : Finset (Fin n × Fin d))
    (hZ : ∀ x y, Je src dst e π x y → (x ∈ Z ↔ y ∈ Z))
    (hb : Relation.ReflTransGen (AW src dst e) (src e) (dst e)) (a : Fin d)
    (h2 : ∀ s, s ≠ a → (src e, s) ∈ Z → (dst e, π e s) ∈ Z)
    (h3 : (dst e, π e a) ∈ Z) : (src e, a) ∈ Z := by
  by_contra ha
  have hc := fiber_path src dst e π Z hZ hb
  set Zs := Finset.univ.filter (fun s => (src e, s) ∈ Z)
  set Zd := Finset.univ.filter (fun s => (dst e, s) ∈ Z)
  have hsub : insert (π e a) (Zs.map (π e).toEmbedding) ⊆ Zd := by
    intro t ht
    simp only [Finset.mem_insert, Finset.mem_map, Equiv.coe_toEmbedding, Zs, Zd,
      Finset.mem_filter, Finset.mem_univ, true_and] at ht ⊢
    rcases ht with rfl | ⟨s, hs, rfl⟩
    · exact h3
    · exact h2 s (fun h => ha (h ▸ hs)) hs
  have hnot : π e a ∉ Zs.map (π e).toEmbedding := by
    simp only [Finset.mem_map, Equiv.coe_toEmbedding, Zs, Finset.mem_filter,
      Finset.mem_univ, true_and, not_exists, not_and]
    intro s hs h; rw [(π e).injective h] at hs; exact ha hs
  have := Finset.card_le_card hsub
  rw [Finset.card_insert_of_notMem hnot, Finset.card_map] at this
  omega

def swp (π : Fin m → Equiv.Perm (Fin d)) (e : Fin m) (a b : Fin d) :
    Fin m → Equiv.Perm (Fin d) :=
  Function.update π e (π e * Equiv.swap a b)

lemma swp_ne (π : Fin m → Equiv.Perm (Fin d)) {e e' : Fin m} (a b : Fin d) (h : e' ≠ e) :
    swp π e a b e' = π e' := by
  simp [swp, Function.update_of_ne h]

lemma swp_eq (π : Fin m → Equiv.Perm (Fin d)) (e : Fin m) (a b t : Fin d) :
    swp π e a b e t = π e (Equiv.swap a b t) := by
  simp [swp]

lemma swap_grow (π : Fin m → Equiv.Perm (Fin d)) (e : Fin m)
    (hbase : Relation.ReflTransGen (AW src dst e) (src e) (dst e)) (x0 : Fin n × Fin d)
    (a b : Fin d) (ha : Relation.ReflTransGen (J src dst π) x0 (src e, a))
    (hb : ¬ Relation.ReflTransGen (J src dst π) x0 (src e, b)) :
    (∀ y, Relation.ReflTransGen (J src dst π) x0 y →
      Relation.ReflTransGen (J src dst (swp π e a b)) x0 y) ∧
    Relation.ReflTransGen (J src dst (swp π e a b)) x0 (src e, b) := by
  set π' := swp π e a b with hπ'
  have hab : a ≠ b := by rintro rfl; exact hb ha
  have JeJ : ∀ x y, Je src dst e π x y → J src dst π x y ∧ J src dst π' x y := by
    rintro x y ⟨e', he', h⟩
    refine ⟨⟨e', h⟩, ⟨e', ?_⟩⟩
    rw [hπ', swp_ne π a b he']; exact h

  have cyc : Relation.ReflTransGen (J src dst π') (dst e, π e a) (src e, a) := by
    let Z := Finset.univ.filter (fun x => Relation.ReflTransGen (J src dst π) x0 x ∧
      Relation.ReflTransGen (J src dst π') (dst e, π e a) x)
    have hZ : ∀ x y, Je src dst e π x y → (x ∈ Z ↔ y ∈ Z) := by
      intro x y hxy
      obtain ⟨h1, h2⟩ := JeJ x y hxy
      simp only [Z, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨p, q⟩; exact ⟨p.tail h1, q.tail h2⟩
      · rintro ⟨p, q⟩
        exact ⟨p.tail (J_symm src dst π h1), q.tail (J_symm src dst π' h2)⟩
    have hm := cycle_mem src dst e π Z hZ hbase a ?_ ?_
    · simp only [Z, Finset.mem_filter, Finset.mem_univ, true_and] at hm
      exact hm.2
    · intro s hs hsZ
      simp only [Z, Finset.mem_filter, Finset.mem_univ, true_and] at hsZ ⊢
      have hsb : s ≠ b := by rintro rfl; exact hb hsZ.1
      refine ⟨hsZ.1.tail ⟨e, Or.inl ⟨rfl, rfl, rfl⟩⟩, hsZ.2.tail ⟨e, Or.inl ⟨rfl, rfl, ?_⟩⟩⟩
      rw [hπ', swp_eq, Equiv.swap_apply_of_ne_of_ne hs hsb]
    · simp only [Z, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨ha.tail ⟨e, Or.inl ⟨rfl, rfl, rfl⟩⟩, Relation.ReflTransGen.refl⟩
  have cyc' := RJ_symm src dst π' cyc
  have part1 : ∀ y, Relation.ReflTransGen (J src dst π) x0 y →
      Relation.ReflTransGen (J src dst π') x0 y := by
    intro y hy
    induction hy with
    | refl => exact Relation.ReflTransGen.refl
    | @tail y z hxy hyz ih =>
      obtain ⟨e', h⟩ := hyz
      by_cases he : e' = e
      · subst he
        obtain ⟨y1, y2⟩ := y
        obtain ⟨z1, z2⟩ := z
        rcases h with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
        · simp only at h1 h2 h3; subst h1; subst h2; subst h3
          by_cases hya : y2 = a
          · subst hya; exact ih.trans cyc'
          by_cases hyb : y2 = b
          · subst hyb; exact absurd hxy hb
          refine ih.tail ⟨e', Or.inl ⟨rfl, rfl, ?_⟩⟩
          rw [hπ', swp_eq, Equiv.swap_apply_of_ne_of_ne hya hyb]
        · simp only at h1 h2 h3; subst h1; subst h2; subst h3
          by_cases hza : z2 = a
          · subst hza; exact ih.trans cyc
          by_cases hzb : z2 = b
          · subst hzb; exact absurd (hxy.tail ⟨e', Or.inr ⟨rfl, rfl, rfl⟩⟩) hb
          refine ih.tail ⟨e', Or.inr ⟨rfl, rfl, ?_⟩⟩
          rw [hπ', swp_eq, Equiv.swap_apply_of_ne_of_ne hza hzb]
      · refine ih.tail ⟨e', ?_⟩
        rw [hπ', swp_ne π a b he]; exact h
  refine ⟨part1, ?_⟩
  refine ((part1 _ ha).trans cyc').tail ⟨e, Or.inr ⟨rfl, rfl, ?_⟩⟩
  rw [hπ', swp_eq, Equiv.swap_apply_right]

variable {q : ℕ}

def Valid (R F : Fin m → Fin q → Fin q → Prop) (f : Fin n → Fin d → Fin q)
    (π : Fin m → Equiv.Perm (Fin d)) : Prop :=
  (∀ e t, R e (f (src e) t) (f (dst e) (π e t))) ∧
    ∀ e i j, F e i j → ∃ t, f (src e) t = i ∧ f (dst e) (π e t) = j

def Lk (F : Fin m → Fin q → Fin q → Prop) (x y : Fin n × Fin q) : Prop :=
  ∃ e, (x.1 = src e ∧ y.1 = dst e ∧ F e x.2 y.2) ∨
    (y.1 = src e ∧ x.1 = dst e ∧ F e y.2 x.2)

lemma valid_swp (R F : Fin m → Fin q → Fin q → Prop) (f : Fin n → Fin d → Fin q)
    (π : Fin m → Equiv.Perm (Fin d)) (hv : Valid src dst R F f π) (e : Fin m) (a b : Fin d)
    (hc : f (src e) a = f (src e) b ∨ f (dst e) (π e a) = f (dst e) (π e b)) :
    Valid src dst R F f (swp π e a b) := by
  obtain ⟨hR, hF⟩ := hv
  constructor
  · intro e' t
    by_cases he : e' = e
    · subst he
      rw [swp_eq]
      by_cases hta : t = a
      · subst hta; rw [Equiv.swap_apply_left]
        rcases hc with h | h
        · rw [h]; exact hR e' b
        · rw [← h]; exact hR e' t
      by_cases htb : t = b
      · subst htb; rw [Equiv.swap_apply_right]
        rcases hc with h | h
        · rw [← h]; exact hR e' a
        · rw [h]; exact hR e' t
      rw [Equiv.swap_apply_of_ne_of_ne hta htb]; exact hR e' t
    · rw [swp_ne π a b he]; exact hR e' t
  · intro e' i j hij
    obtain ⟨t, h1, h2⟩ := hF e' i j hij
    by_cases he : e' = e
    · subst he
      by_cases hta : t = a
      · subst hta
        rcases hc with h | h
        · refine ⟨b, h ▸ h1, ?_⟩
          rw [swp_eq, Equiv.swap_apply_right]; exact h2
        · refine ⟨t, h1, ?_⟩
          rw [swp_eq, Equiv.swap_apply_left, ← h]; exact h2
      by_cases htb : t = b
      · subst htb
        rcases hc with h | h
        · refine ⟨a, h ▸ h1, ?_⟩
          rw [swp_eq, Equiv.swap_apply_left]; exact h2
        · refine ⟨t, h1, ?_⟩
          rw [swp_eq, Equiv.swap_apply_right, h]; exact h2
      refine ⟨t, h1, ?_⟩
      rw [swp_eq, Equiv.swap_apply_of_ne_of_ne hta htb]; exact h2
    · exact ⟨t, h1, by rw [swp_ne π a b he]; exact h2⟩

lemma overlap (R F : Fin m → Fin q → Fin q → Prop) (f : Fin n → Fin d → Fin q)
    (π : Fin m → Equiv.Perm (Fin d)) (hv : Valid src dst R F f π)
    (Pos : Fin n × Fin q → Prop)
    (hlink : ∀ x y, Pos x → Pos y → Relation.ReflTransGen (Lk src dst F) x y)
    (hpos : ∀ v t, Pos (v, f v t)) (x0 : Fin n × Fin d)
    (hy : ∃ y, ¬ Relation.ReflTransGen (J src dst π) x0 y) :
    ∃ v a b, f v a = f v b ∧ Relation.ReflTransGen (J src dst π) x0 (v, a) ∧
      ¬ Relation.ReflTransGen (J src dst π) x0 (v, b) := by
  by_contra H
  push Not at H
  obtain ⟨⟨v, t⟩, hvt⟩ := hy
  let S : Fin n × Fin q → Prop := fun st =>
    ∃ a, Relation.ReflTransGen (J src dst π) x0 (st.1, a) ∧ f st.1 a = st.2
  have hS0 : S (x0.1, f x0.1 x0.2) := ⟨x0.2, Relation.ReflTransGen.refl, rfl⟩
  have key : ∀ st, Relation.ReflTransGen (Lk src dst F) (x0.1, f x0.1 x0.2) st → S st := by
    intro st hst
    induction hst with
    | refl => exact hS0
    | @tail y z _ hyz ih =>
      obtain ⟨a, ha, hfa⟩ := ih
      obtain ⟨e, ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩⟩ := hyz
      · obtain ⟨t, ht1, ht2⟩ := hv.2 e _ _ h3
        rw [h1] at ha hfa
        have := H _ a t (hfa.trans ht1.symm) ha
        refine ⟨π e t, ?_, by rw [h2]; exact ht2⟩
        rw [h2]; exact this.tail ⟨e, Or.inl ⟨rfl, rfl, rfl⟩⟩
      · obtain ⟨t, ht1, ht2⟩ := hv.2 e _ _ h3
        rw [h2] at ha hfa
        have := H _ a (π e t) (hfa.trans ht2.symm) ha
        refine ⟨t, ?_, by rw [h1]; exact ht1⟩
        rw [h1]; exact this.tail ⟨e, Or.inr ⟨rfl, rfl, rfl⟩⟩
  obtain ⟨a, ha, hfa⟩ := key (v, f v t) (hlink _ _ (hpos _ _) (hpos _ _))
  exact hvt (H v a t hfa ha)

lemma exists_conn (R F : Fin m → Fin q → Fin q → Prop) (f : Fin n → Fin d → Fin q)
    (hcyc : ∀ v : Fin n, ∃ e, (src e = v ∨ dst e = v) ∧
      Relation.ReflTransGen (AW src dst e) (src e) (dst e))
    (Pos : Fin n × Fin q → Prop)
    (hlink : ∀ x y, Pos x → Pos y → Relation.ReflTransGen (Lk src dst F) x y)
    (hpos : ∀ v t, Pos (v, f v t))
    (hex : ∃ π, Valid src dst R F f π) (x0 : Fin n × Fin d) :
    ∃ π, Valid src dst R F f π ∧ ∀ y, Relation.ReflTransGen (J src dst π) x0 y := by
  obtain ⟨π0, hπ0⟩ := hex
  have hne : (Finset.univ.filter (fun π => Valid src dst R F f π)).Nonempty :=
    ⟨π0, by simp [hπ0]⟩
  obtain ⟨π, hπ, hmax⟩ := Finset.exists_max_image _
    (fun π => (Finset.univ.filter (fun y => Relation.ReflTransGen (J src dst π) x0 y)).card) hne
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hπ hmax
  refine ⟨π, hπ, ?_⟩
  by_contra hy
  push Not at hy
  obtain ⟨v, a, b, hab, ha, hb⟩ := overlap src dst R F f π hπ Pos hlink hpos x0 hy
  obtain ⟨e, hve, hbase⟩ := hcyc v

  obtain ⟨a', b', hc, ha', hb'⟩ : ∃ a' b', (f (src e) a' = f (src e) b' ∨
      f (dst e) (π e a') = f (dst e) (π e b')) ∧
      Relation.ReflTransGen (J src dst π) x0 (src e, a') ∧
      ¬ Relation.ReflTransGen (J src dst π) x0 (src e, b') := by
    rcases hve with h | h
    · subst h; exact ⟨a, b, Or.inl hab, ha, hb⟩
    · subst h
      refine ⟨(π e).symm a, (π e).symm b, Or.inr (by simpa using hab), ?_, ?_⟩
      · exact ha.tail ⟨e, Or.inr ⟨rfl, rfl, by simp⟩⟩
      · intro h'; exact hb (h'.tail ⟨e, Or.inl ⟨rfl, rfl, by simp⟩⟩)
  obtain ⟨g1, g2⟩ := swap_grow src dst π e hbase x0 a' b' ha' hb'
  have hv' := valid_swp src dst R F f π hπ e a' b' hc
  have hlt : (Finset.univ.filter (fun y => Relation.ReflTransGen (J src dst π) x0 y)) ⊂
      (Finset.univ.filter (fun y => Relation.ReflTransGen (J src dst (swp π e a' b')) x0 y)) := by
    rw [Finset.ssubset_iff_of_subset]
    · exact ⟨(src e, b'), by simp [g2], by simp [hb']⟩
    · intro y; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact g1 y
  have := hmax _ hv'
  have := Finset.card_lt_card hlt
  omega

end cover

section count

lemma L1 {α γ : Type*} [Fintype α] [DecidableEq γ] (g : α → γ) (A : Finset γ) :
    (Finset.univ.filter (fun x => g x ∈ A)).card =
      ∑ c ∈ A, (Finset.univ.filter (fun x => g x = c)).card := by
  rw [Finset.card_eq_sum_card_fiberwise (f := g) (t := A)]
  · apply Finset.sum_congr rfl
    intro c hc
    rw [Finset.filter_filter]
    congr 1
    apply Finset.filter_congr
    intro x _
    constructor
    · exact fun h => h.2
    · intro h; exact ⟨h ▸ hc, h⟩
  · intro x hx; simpa using hx

lemma L2 {q : ℕ} (G : Fin q → Fin q → Prop) [∀ i j, Decidable (G i j)] (A N : Finset (Fin q)) :
    (Finset.univ.filter (fun p : Fin q × Fin q => p.1 ∉ A ∧ p.2 ∈ N ∧ G p.1 p.2)).card =
      ∑ i ∈ Finset.univ \ A, (N.filter (fun j => G i j)).card := by
  have h : Finset.univ.filter (fun p : Fin q × Fin q => p.1 ∉ A ∧ p.2 ∈ N ∧ G p.1 p.2) =
      ((Finset.univ \ A) ×ˢ N).filter (fun p => G p.1 p.2) := by
    ext p; simp [and_assoc]
  rw [h, Finset.card_filter, Finset.sum_product]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.card_filter]

lemma L3 {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α] (i : α) (Q : β → Prop)
    [DecidablePred Q] :
    (Finset.univ.filter (fun p : α × β => p.1 = i ∧ Q p.2)).card =
      (Finset.univ.filter Q).card := by
  have h : Finset.univ.filter (fun p : α × β => p.1 = i ∧ Q p.2) =
      (Finset.univ.filter Q).image (fun j => (i, j)) := by
    ext p; obtain ⟨a, b⟩ := p
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, Prod.mk.injEq]
    constructor
    · rintro ⟨rfl, h⟩; exact ⟨b, h, rfl, rfl⟩
    · rintro ⟨j, hj, rfl, rfl⟩; exact ⟨rfl, hj⟩
  rw [h, Finset.card_image_of_injective]
  intro a b h; simpa using h

lemma L3' {α β : Type*} [Fintype α] [Fintype β] [DecidableEq β] (j : β) (Q : α → Prop)
    [DecidablePred Q] :
    (Finset.univ.filter (fun p : α × β => p.2 = j ∧ Q p.1)).card =
      (Finset.univ.filter Q).card := by
  have h : Finset.univ.filter (fun p : α × β => p.2 = j ∧ Q p.1) =
      (Finset.univ.filter Q).image (fun i => (i, j)) := by
    ext p; obtain ⟨a, b⟩ := p
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, Prod.mk.injEq]
    constructor
    · rintro ⟨rfl, h⟩; exact ⟨a, h, rfl, rfl⟩
    · rintro ⟨i, hi, rfl, rfl⟩; exact ⟨rfl, hi⟩
  rw [h, Finset.card_image_of_injective]
  intro a b h; simpa using h

lemma inj_choose {α β γ : Type*} [Fintype α] [Fintype β] (k : α → γ) (h : β → γ)
    (S : Finset α) (b0 : β)
    (hcard : ∀ c, (S.filter (fun x => k x = c)).card ≤
      (Finset.univ.filter (fun y => h y = c)).card) :
    ∃ σ : α → β, (∀ x ∈ S, h (σ x) = k x) ∧ Set.InjOn σ S := by
  let t : {x // x ∈ S} → Finset β := fun x => Finset.univ.filter (fun y => h y = k x.1)
  obtain ⟨g, hg, hgt⟩ := (Finset.all_card_le_biUnion_card_iff_exists_injective t).1 (by
    intro s
    rw [Finset.card_eq_sum_card_image (fun x : {x // x ∈ S} => k x.1) s]
    have hb : s.biUnion t = Finset.univ.filter
        (fun y => h y ∈ s.image (fun x : {x // x ∈ S} => k x.1)) := by
      ext y; simp [t, eq_comm]
    rw [hb, L1]
    apply Finset.sum_le_sum
    intro c _
    refine le_trans ?_ (hcard c)
    apply Finset.card_le_card_of_injOn (fun x => x.1)
    · intro x hx
      simp only [Finset.coe_filter, Set.mem_ofPred_eq] at hx ⊢
      exact ⟨x.2, hx.2⟩
    · intro x _ y _ hxy; exact Subtype.ext hxy)
  refine ⟨fun x => if hx : x ∈ S then g ⟨x, hx⟩ else b0, ?_, ?_⟩
  · intro x hx
    have := hgt ⟨x, hx⟩
    simp only [t, Finset.mem_filter, Finset.mem_univ, true_and] at this
    simp [hx, this]
  · intro x hx y hy hxy
    simp only [Finset.mem_coe] at hx hy
    simp only [hx, hy, dite_true] at hxy
    exact congrArg Subtype.val (hg hxy)

lemma exists_coloring {q d : ℕ} (g : Fin q → ℕ) (hs : ∑ c, g c = d) :
    ∃ f : Fin d → Fin q, ∀ c, (Finset.univ.filter (fun t => f t = c)).card = g c := by
  subst hs
  let e := (finSigmaFinEquiv (n := g))
  refine ⟨fun t => (e.symm t).1, fun c => ?_⟩
  rw [← Fintype.card_subtype]
  rw [← Fintype.card_fin (g c)]
  apply Fintype.card_congr
  exact (e.symm.subtypeEquiv (fun _ => Iff.rfl)).trans (Equiv.sigmaSubtype c)

lemma edge_perm {q d : ℕ} (hd : 0 < d) (fs fd : Fin d → Fin q) (Rr Fr : Fin q → Fin q → Prop)
    (hFR : ∀ i j, Fr i j → Rr i j)
    (hnr : ∀ i, (Finset.univ.filter (fun j => Fr i j)).card ≤
      (Finset.univ.filter (fun t => fs t = i)).card)
    (hnc : ∀ j, (Finset.univ.filter (fun i => Fr i j)).card ≤
      (Finset.univ.filter (fun t => fd t = j)).card)
    (hcut : ∀ A : Finset (Fin q),
      (∑ i ∈ A, (Finset.univ.filter (fun t => fs t = i)).card) +
        (∑ i ∈ Finset.univ \ A, ((Finset.univ.filter (fun j => ∃ i ∈ A, Rr i j)).filter
          (fun j => Fr i j)).card) ≤
      ∑ j ∈ Finset.univ.filter (fun j => ∃ i ∈ A, Rr i j),
        (Finset.univ.filter (fun t => fd t = j)).card) :
    ∃ σ : Equiv.Perm (Fin d), (∀ t, Rr (fs t) (fd (σ t))) ∧
      ∀ i j, Fr i j → ∃ t, fs t = i ∧ fd (σ t) = j := by
  let Fset := Finset.univ.filter (fun p : Fin q × Fin q => Fr p.1 p.2)
  obtain ⟨σr, hσr, hσi⟩ := inj_choose Prod.fst fs Fset ⟨0, hd⟩ (by
    intro c
    have : Fset.filter (fun x => x.1 = c) =
        Finset.univ.filter (fun p : Fin q × Fin q => p.1 = c ∧ Fr c p.2) := by
      ext p; simp only [Fset, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨h, rfl⟩; exact ⟨rfl, h⟩
      · rintro ⟨rfl, h⟩; exact ⟨h, rfl⟩
    have h2 : (Fset.filter (fun x => x.1 = c)).card ≤
        (Finset.univ.filter (fun t => fs t = c)).card := by rw [this, L3]; exact hnr c
    convert h2)
  obtain ⟨τr, hτr, hτi⟩ := inj_choose Prod.snd fd Fset ⟨0, hd⟩ (by
    intro c
    have : Fset.filter (fun x => x.2 = c) =
        Finset.univ.filter (fun p : Fin q × Fin q => p.2 = c ∧ Fr p.1 c) := by
      ext p; simp only [Fset, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨h, rfl⟩; exact ⟨rfl, h⟩
      · rintro ⟨rfl, h⟩; exact ⟨h, rfl⟩
    have h2 : (Fset.filter (fun x => x.2 = c)).card ≤
        (Finset.univ.filter (fun t => fd t = c)).card := by rw [this, L3' c (fun i => Fr i c)]; exact hnc c
    convert h2)
  let Res := Fset.image σr
  let Rd := Fset.image τr
  let Nb : Fin d → Finset (Fin d) := fun t =>
    if t ∈ Res then (Fset.filter (fun p => σr p = t)).image τr
    else Finset.univ.filter (fun t' => t' ∉ Rd ∧ Rr (fs t) (fd t'))
  obtain ⟨g, hg, hgN⟩ := (Finset.all_card_le_biUnion_card_iff_exists_injective Nb).1 (by
    intro S
    let Q := Fset.filter (fun p => σr p ∈ S)
    let B1 := Q.image τr
    let S2 := S.filter (fun t => t ∉ Res)
    let A := S2.image fs
    let N := Finset.univ.filter (fun j => ∃ i ∈ A, Rr i j)
    let X := Finset.univ.filter (fun t' => t' ∉ Rd ∧ fd t' ∈ N)
    have hQF : Q ⊆ Fset := Finset.filter_subset _ _
    have hB1 : B1.card = Q.card := Finset.card_image_of_injOn (hτi.mono (by simpa using hQF))
    have hS1 : (S.filter (fun t => t ∈ Res)).card = Q.card := by
      have : S.filter (fun t => t ∈ Res) = Q.image σr := by
        ext t
        simp only [Finset.mem_filter, Finset.mem_image, Res, Q]
        constructor
        · rintro ⟨hS, p, hp, rfl⟩; exact ⟨p, ⟨hp, hS⟩, rfl⟩
        · rintro ⟨p, ⟨hp, hS⟩, rfl⟩; exact ⟨hS, p, hp, rfl⟩
      rw [this]; exact Finset.card_image_of_injOn (hσi.mono (by simpa using hQF))
    have hsplit := Finset.card_filter_add_card_filter_not (s := S) (fun t => t ∈ Res)
    have hB1sub : B1 ⊆ S.biUnion Nb := by
      intro y hy
      simp only [B1, Q, Finset.mem_image, Finset.mem_filter] at hy
      obtain ⟨p, ⟨hp, hpS⟩, rfl⟩ := hy
      rw [Finset.mem_biUnion]
      refine ⟨σr p, hpS, ?_⟩
      have hres : σr p ∈ Res := Finset.mem_image_of_mem _ hp
      simp only [Nb, hres, ite_true, Finset.mem_image, Finset.mem_filter]
      exact ⟨p, ⟨hp, rfl⟩, rfl⟩
    have hXsub : X ⊆ S.biUnion Nb := by
      intro y hy
      simp only [X, N, A, S2, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_image] at hy
      obtain ⟨hyR, i, ⟨t, ⟨htS, htR⟩, rfl⟩, hR⟩ := hy
      rw [Finset.mem_biUnion]
      refine ⟨t, htS, ?_⟩
      simp only [Nb, htR, ite_false, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨hyR, hR⟩
    have hdisj : Disjoint B1 X := by
      rw [Finset.disjoint_left]
      intro y hy hyX
      simp only [X, Finset.mem_filter] at hyX
      apply hyX.2.1
      simp only [B1, Finset.mem_image] at hy
      obtain ⟨p, hp, rfl⟩ := hy
      exact Finset.mem_image_of_mem _ (hQF hp)
    have hunion := Finset.card_le_card (Finset.union_subset hB1sub hXsub)
    rw [Finset.card_union_of_disjoint hdisj] at hunion

    have hS2 : S2.card ≤ (Finset.univ.filter (fun t => t ∉ Res ∧ fs t ∈ A)).card := by
      apply Finset.card_le_card
      intro t ht
      simp only [S2, Finset.mem_filter] at ht
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, A]
      exact ⟨ht.2, Finset.mem_image_of_mem _ (by simp [S2, ht.1, ht.2])⟩
    have hA1 := Finset.card_filter_add_card_filter_not
      (s := Finset.univ.filter (fun t => fs t ∈ A)) (fun t => t ∈ Res)
    have hA2 : ((Finset.univ.filter (fun t => fs t ∈ A)).filter (fun t => t ∈ Res)).card =
        (Fset.filter (fun p => p.1 ∈ A)).card := by
      have : (Finset.univ.filter (fun t => fs t ∈ A)).filter (fun t => t ∈ Res) =
          (Fset.filter (fun p => p.1 ∈ A)).image σr := by
        ext t
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, Res]
        constructor
        · rintro ⟨hA, p, hp, rfl⟩; exact ⟨p, ⟨hp, by rw [← hσr p hp]; exact hA⟩, rfl⟩
        · rintro ⟨p, ⟨hp, hA⟩, rfl⟩; exact ⟨by rw [hσr p hp]; exact hA, p, hp, rfl⟩
      rw [this]
      exact Finset.card_image_of_injOn (hσi.mono (Finset.coe_subset.2 (Finset.filter_subset _ _)))
    have hA3 : ((Finset.univ.filter (fun t => fs t ∈ A)).filter (fun t => ¬ t ∈ Res)) =
        Finset.univ.filter (fun t => t ∉ Res ∧ fs t ∈ A) := by
      ext t; simp [and_comm]
    have hN1 := Finset.card_filter_add_card_filter_not
      (s := Finset.univ.filter (fun t => fd t ∈ N)) (fun t => t ∈ Rd)
    have hN2 : ((Finset.univ.filter (fun t => fd t ∈ N)).filter (fun t => t ∈ Rd)).card =
        (Fset.filter (fun p => p.2 ∈ N)).card := by
      have : (Finset.univ.filter (fun t => fd t ∈ N)).filter (fun t => t ∈ Rd) =
          (Fset.filter (fun p => p.2 ∈ N)).image τr := by
        ext t
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, Rd]
        constructor
        · rintro ⟨hA, p, hp, rfl⟩; exact ⟨p, ⟨hp, by rw [← hτr p hp]; exact hA⟩, rfl⟩
        · rintro ⟨p, ⟨hp, hA⟩, rfl⟩; exact ⟨by rw [hτr p hp]; exact hA, p, hp, rfl⟩
      rw [this]
      exact Finset.card_image_of_injOn (hτi.mono (Finset.coe_subset.2 (Finset.filter_subset _ _)))
    have hN3 : ((Finset.univ.filter (fun t => fd t ∈ N)).filter (fun t => ¬ t ∈ Rd)) = X := by
      ext t; simp [X, and_comm]
    have hN4 := Finset.card_filter_add_card_filter_not
      (s := Fset.filter (fun p => p.2 ∈ N)) (fun p => p.1 ∈ A)
    have hN5 : (Fset.filter (fun p => p.2 ∈ N)).filter (fun p => p.1 ∈ A) =
        Fset.filter (fun p => p.1 ∈ A) := by
      ext p
      simp only [Finset.mem_filter, Fset, Finset.mem_univ, true_and, N]
      constructor
      · rintro ⟨⟨h1, _⟩, h3⟩; exact ⟨h1, h3⟩
      · rintro ⟨h1, h3⟩; exact ⟨⟨h1, p.1, h3, hFR _ _ h1⟩, h3⟩
    have hN6 : ((Fset.filter (fun p => p.2 ∈ N)).filter (fun p => ¬ p.1 ∈ A)).card =
        ∑ i ∈ Finset.univ \ A, (N.filter (fun j => Fr i j)).card := by
      rw [← L2]
      congr 1
      ext p
      simp only [Finset.mem_filter, Fset, Finset.mem_univ, true_and]
      tauto
    have hc : (∑ i ∈ A, (Finset.univ.filter (fun t => fs t = i)).card) +
        (∑ i ∈ Finset.univ \ A, (N.filter (fun j => Fr i j)).card) ≤
        ∑ j ∈ N, (Finset.univ.filter (fun t => fd t = j)).card := hcut A
    have hsplit' : Q.card + S2.card = S.card := by rw [← hS1]; exact hsplit
    rw [hN5, hN6] at hN4
    rw [hN2, hN3, L1] at hN1
    rw [hA2, hA3, L1] at hA1
    omega)
  have hbij : Function.Bijective g := Finite.injective_iff_bijective.mp hg
  refine ⟨Equiv.ofBijective g hbij, ?_, ?_⟩
  · intro t
    simp only [Equiv.ofBijective_apply]
    have h := hgN t
    by_cases ht : t ∈ Res
    · simp only [Nb, ht, ite_true, Finset.mem_image, Finset.mem_filter] at h
      obtain ⟨p, ⟨hp, rfl⟩, hpg⟩ := h
      rw [← hpg, hσr p hp, hτr p hp]
      exact hFR _ _ (by simpa [Fset] using hp)
    · simp only [Nb, ht, ite_false, Finset.mem_filter, Finset.mem_univ, true_and] at h
      exact h.2
  · intro i j hij
    have hp : (i, j) ∈ Fset := by simp [Fset, hij]
    refine ⟨σr (i, j), hσr _ hp, ?_⟩
    simp only [Equiv.ofBijective_apply]
    have h := hgN (σr (i, j))
    have hres : σr (i, j) ∈ Res := Finset.mem_image_of_mem _ hp
    simp only [Nb, hres, ite_true, Finset.mem_image, Finset.mem_filter] at h
    obtain ⟨p', ⟨hp', he⟩, hpg⟩ := h
    have : p' = (i, j) := hσi (by simpa using hp') (by simpa using hp) he
    subst this
    rw [← hpg, hτr _ hp']

end count

lemma tree_extract {V E : Type*} [Fintype V] [Fintype E] [Nonempty E] (ends : E → V × V)
    (U : E → Prop) (Pos : V → Prop) (hU : ∀ x, U x → Pos (ends x).1 ∧ Pos (ends x).2)
    (hpos0 : ∃ a, Pos a)
    (hconn : ∀ a b, Pos a → Pos b → Relation.ReflTransGen
      (fun a b => ∃ x, U x ∧ (ends x = (a, b) ∨ ends x = (b, a))) a b) :
    ∃ S : Finset E, (∀ x ∈ S, U x) ∧ S.card + 1 = (Finset.univ.filter Pos).card ∧
      ∀ a b, Pos a → Pos b → Relation.ReflTransGen
        (fun a b => ∃ x ∈ S, (ends x = (a, b) ∨ ends x = (b, a))) a b := by
  let LU : V → V → Prop := fun a b => ∃ x, U x ∧ (ends x = (a, b) ∨ ends x = (b, a))
  let G : SimpleGraph {a // Pos a} := SimpleGraph.fromRel (fun a b => LU a.1 b.1)
  have lift : ∀ a b, Relation.ReflTransGen LU a b → ∀ ha : Pos a,
      ∃ hb : Pos b, G.Reachable ⟨a, ha⟩ ⟨b, hb⟩ := by
    intro a b h ha
    induction h with
    | refl => exact ⟨ha, SimpleGraph.Reachable.refl _⟩
    | @tail b c _ hbc ih =>
      obtain ⟨hb, hr⟩ := ih
      have hc : Pos c := by
        obtain ⟨x, hx, h | h⟩ := hbc
        · have := (hU x hx).2; rw [h] at this; exact this
        · have := (hU x hx).1; rw [h] at this; exact this
      refine ⟨hc, ?_⟩
      by_cases hbc' : b = c
      · subst hbc'; exact hr
      · refine hr.trans (SimpleGraph.Adj.reachable ?_)
        refine ⟨fun h => hbc' (congrArg Subtype.val h), Or.inl hbc⟩
  have hGc : G.Connected := by
    obtain ⟨a0, ha0⟩ := hpos0
    have : Nonempty {a // Pos a} := ⟨⟨a0, ha0⟩⟩
    refine ⟨fun u v => ?_⟩
    obtain ⟨_, h⟩ := lift u.1 v.1 (hconn u.1 v.1 u.2 v.2) u.2
    exact h
  obtain ⟨T, hTG, hT⟩ := hGc.exists_isTree_le
  have hcard := hT.card_edgeFinset
  rw [Fintype.card_subtype] at hcard
  have realize : ∀ s ∈ T.edgeFinset, ∃ x, U x ∧
      s.map Subtype.val = s((ends x).1, (ends x).2) := by
    intro s hs
    induction s using Sym2.ind with
    | _ a b =>
    rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet] at hs
    have hG := hTG hs
    simp only [G, SimpleGraph.fromRel_adj] at hG
    obtain ⟨_, ⟨x, hx, h⟩ | ⟨x, hx, h⟩⟩ := hG
    · refine ⟨x, hx, ?_⟩
      rcases h with h | h <;> rw [h] <;> simp [Sym2.eq_swap]
    · refine ⟨x, hx, ?_⟩
      rcases h with h | h <;> rw [h] <;> simp [Sym2.eq_swap]
  choose! g hgU hg using realize
  refine ⟨T.edgeFinset.image g, ?_, ?_, ?_⟩
  · intro x hx
    obtain ⟨s, hs, rfl⟩ := Finset.mem_image.1 hx
    exact hgU s hs
  · rw [Finset.card_image_of_injOn]
    · exact hcard
    · intro s hs s' hs' h
      have h1 := hg s hs
      have h2 := hg s' hs'
      rw [h] at h1
      exact Sym2.map.injective Subtype.val_injective (h1.trans h2.symm)
  · intro a b ha hb
    have hr := hT.connected.preconnected ⟨a, ha⟩ ⟨b, hb⟩
    rw [SimpleGraph.reachable_iff_reflTransGen] at hr
    have : ∀ u w : {a // Pos a}, Relation.ReflTransGen T.Adj u w →
        Relation.ReflTransGen
          (fun a b => ∃ x ∈ T.edgeFinset.image g, (ends x = (a, b) ∨ ends x = (b, a)))
          u.1 w.1 := by
      intro u w h
      induction h with
      | refl => exact Relation.ReflTransGen.refl
      | @tail w z _ hwz ih =>
        refine ih.tail ?_
        have hs : s(w, z) ∈ T.edgeFinset := by
          rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet]; exact hwz
        refine ⟨g s(w, z), Finset.mem_image_of_mem _ hs, ?_⟩
        have := hg _ hs
        simp only [Sym2.map_mk] at this
        rcases Sym2.eq_iff.1 this with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · left; rw [Prod.ext_iff]; exact ⟨h1.symm, h2.symm⟩
        · right; rw [Prod.ext_iff]; exact ⟨h2.symm, h1.symm⟩
    exact this _ _ hr

lemma L4 {m q : ℕ} (S : Finset (Fin m × Fin q × Fin q)) :
    ∑ e, ∑ i, (Finset.univ.filter (fun j => (e, i, j) ∈ S)).card = S.card := by
  have : S.card = ∑ x : Fin m × Fin q × Fin q, if x ∈ S then 1 else 0 := by
    rw [← Finset.card_filter]; congr 1; ext x; simp
  rw [this, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro e _
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.card_filter]

lemma L5 {n q : ℕ} (Q : Fin n → Fin q → Prop) [∀ v c, Decidable (Q v c)] :
    ∑ v, (Finset.univ.filter (fun c => Q v c)).card =
      (Finset.univ.filter (fun s : Fin n × Fin q => Q s.1 s.2)).card := by
  rw [Finset.card_filter, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro v _
  rw [Finset.card_filter]

end PEqualNP.Outside.L_lib_2361

open PEqualNP.Outside.L_lib_2361
open Classical

theorem PEqualNP.Outside.L_lib_2361 :
letI : ∀ P : Prop, Decidable P := Classical.propDecidable
∀ (n m q d : Nat) (src dst : Fin m → Fin n), 0 < n → 0 < d → (∀ e, src e ≠ dst e) →
  let adjWithout := fun (e : Fin m) (x y : Fin n) =>
    ∃ j : Fin m, j ≠ e ∧ ((src j = x ∧ dst j = y) ∨ (src j = y ∧ dst j = x))
  (∀ v : Fin n, ∃ e, (src e = v ∨ dst e = v) ∧
    Relation.ReflTransGen (adjWithout e) (src e) (dst e)) →
  let joined := fun (s : Nat) (π : Fin m → Equiv.Perm (Fin s))
      (x y : Fin n × Fin s) =>
    ∃ e, (x.1 = src e ∧ y.1 = dst e ∧ π e x.2 = y.2) ∨
      (y.1 = src e ∧ x.1 = dst e ∧ π e y.2 = x.2)
  ∀ (R : Fin m → Fin q → Fin q → Prop) (P : Fin n → Fin q → Nat),
    (∀ v, (∑ c, P v c) = d) →
    let possible := fun (r : Nat) => ∃ (π : Fin m → Equiv.Perm (Fin (r*d)))
      (f : Fin n → Fin (r*d) → Fin q),
      (∀ x y, Relation.ReflTransGen (joined (r*d) π) x y) ∧
      (∀ e t, R e (f (src e) t) (f (dst e) (π e t))) ∧
      ∀ v c, (Finset.univ.filter (fun t => f v t = c)).card = r * P v c
    let states := ∑ v : Fin n, (Finset.univ.filter (fun c => 0 < P v c)).card
    possible 1 ↔ ∃ F : Fin m → Fin q → Fin q → Prop,
      let nr := fun (e : Fin m) (i : Fin q) => (Finset.univ.filter (fun j => F e i j)).card
      let nc := fun (e : Fin m) (j : Fin q) => (Finset.univ.filter (fun i => F e i j)).card
      let link := fun (x y : Fin n × Fin q) => ∃ e,
        (x.1 = src e ∧ y.1 = dst e ∧ F e x.2 y.2) ∨
        (y.1 = src e ∧ x.1 = dst e ∧ F e y.2 x.2)
      (∀ e i j, F e i j → R e i j) ∧ ((∑ e, ∑ i, nr e i) + 1 = states) ∧
      (∀ x y : Fin n × Fin q, 0 < P x.1 x.2 → 0 < P y.1 y.2 →
        Relation.ReflTransGen link x y) ∧
      (∀ e i, nr e i ≤ P (src e) i ∧ nc e i ≤ P (dst e) i) ∧
      ∀ (e : Fin m) (A : Finset (Fin q)),
        let N := Finset.univ.filter (fun j => ∃ i ∈ A, R e i j)
        (∑ i ∈ A, P (src e) i) + (∑ i ∈ Finset.univ \ A,
          (N.filter (fun j => F e i j)).card) ≤ ∑ j ∈ N, P (dst e) j := by
  intro n m q d src dst hn hd hloop adjWithout hcyc joined R P hP possible states
  have hD : 0 < 1 * d := by omega
  constructor
  · rintro ⟨π, f, hconn, hR, hcnt⟩
    have hcnt' : ∀ v c, (Finset.univ.filter (fun t => f v t = c)).card = P v c := by
      intro v c; have := hcnt v c; rw [Nat.one_mul (P v c)] at this; convert this
    have hc : ∀ x y, Relation.ReflTransGen (J src dst π) x y := hconn
    have posof : ∀ v t, 0 < P v (f v t) := by
      intro v t; rw [← hcnt']; exact Finset.card_pos.2 ⟨t, by simp⟩
    let ends : Fin m × Fin q × Fin q → (Fin n × Fin q) × (Fin n × Fin q) :=
      fun x => ((src x.1, x.2.1), (dst x.1, x.2.2))
    let U : Fin m × Fin q × Fin q → Prop :=
      fun x => ∃ t, f (src x.1) t = x.2.1 ∧ f (dst x.1) (π x.1 t) = x.2.2
    have hne : Nonempty (Fin m × Fin q × Fin q) := by
      obtain ⟨e, _⟩ := hcyc ⟨0, hn⟩
      exact ⟨(e, f ⟨0, hn⟩ ⟨0, hD⟩, f ⟨0, hn⟩ ⟨0, hD⟩)⟩
    have hU : ∀ x, U x → 0 < P (ends x).1.1 (ends x).1.2 ∧ 0 < P (ends x).2.1 (ends x).2.2 := by
      rintro ⟨e, i, j⟩ ⟨t, h1, h2⟩
      simp only [ends] at h1 h2 ⊢
      rw [← h1, ← h2]; exact ⟨posof _ _, posof _ _⟩
    have proj : ∀ u w, Relation.ReflTransGen (J src dst π) u w →
        Relation.ReflTransGen (fun a b => ∃ x, U x ∧ (ends x = (a, b) ∨ ends x = (b, a)))
          (u.1, f u.1 u.2) (w.1, f w.1 w.2) := by
      intro u w h
      induction h with
      | refl => exact Relation.ReflTransGen.refl
      | @tail y z _ hyz ih =>
        obtain ⟨y1, y2⟩ := y
        obtain ⟨z1, z2⟩ := z
        obtain ⟨e, ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩⟩ := hyz
        · simp only at h1 h2 h3; subst h1 h2 h3
          exact ih.tail ⟨(e, f (src e) y2, f (dst e) (π e y2)), ⟨y2, rfl, rfl⟩, Or.inl rfl⟩
        · simp only at h1 h2 h3; subst h1 h2 h3
          exact ih.tail ⟨(e, f (src e) z2, f (dst e) (π e z2)), ⟨z2, rfl, rfl⟩, Or.inr rfl⟩
    have hconnU : ∀ a b : Fin n × Fin q, 0 < P a.1 a.2 → 0 < P b.1 b.2 →
        Relation.ReflTransGen (fun a b => ∃ x, U x ∧ (ends x = (a, b) ∨ ends x = (b, a))) a b := by
      rintro ⟨v, c⟩ ⟨w, c'⟩ ha hb
      rw [← hcnt', Finset.card_pos] at ha hb
      obtain ⟨t, ht⟩ := ha
      obtain ⟨t', ht'⟩ := hb
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht ht'
      have := proj (v, t) (w, t') (hc _ _)
      simp only [ht, ht'] at this
      exact this
    obtain ⟨S, hSU, hScard, hSconn⟩ := tree_extract ends U (fun s => 0 < P s.1 s.2) hU
      ⟨(⟨0, hn⟩, f ⟨0, hn⟩ ⟨0, hD⟩), posof _ _⟩ hconnU
    refine ⟨fun e i j => (e, i, j) ∈ S, ?_, ?_, ?_, ?_, ?_⟩
    · intro e i j h
      obtain ⟨t, h1, h2⟩ := hSU _ h
      simp only at h1 h2
      rw [← h1, ← h2]; exact hR e t
    · have h2 : ∑ e, ∑ i, (Finset.univ.filter (fun j => (e, i, j) ∈ S)).card + 1 =
          ∑ v, (Finset.univ.filter (fun c => 0 < P v c)).card := by
        rw [L4, L5]; convert hScard
      convert h2
    · intro x y hx hy
      have hxy := hSconn x y hx hy
      clear hx hy
      induction hxy with
      | refl => exact Relation.ReflTransGen.refl
      | @tail b c _ hbc ih =>
        refine ih.tail ?_
        obtain ⟨⟨e, i, j⟩, hx, h⟩ := hbc
        rcases h with h | h <;> simp only [ends, Prod.mk.injEq] at h <;> obtain ⟨rfl, rfl⟩ := h
        · exact ⟨e, Or.inl ⟨rfl, rfl, hx⟩⟩
        · exact ⟨e, Or.inr ⟨rfl, rfl, hx⟩⟩
    · intro e i
      constructor
      · have : (Finset.univ.filter (fun j => (e, i, j) ∈ S)).card ≤ P (src e) i := by
          rw [← hcnt' (src e) i]
          refine le_trans (Finset.card_le_card ?_) (Finset.card_image_le
            (s := Finset.univ.filter (fun t => f (src e) t = i)) (f := fun t => f (dst e) (π e t)))
          intro j hj
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
          obtain ⟨t, h1, h2⟩ := hSU _ hj
          simp only at h1 h2
          exact Finset.mem_image.2 ⟨t, by simp [h1], h2⟩
        convert this
      · have : (Finset.univ.filter (fun k => (e, k, i) ∈ S)).card ≤ P (dst e) i := by
          rw [← hcnt' (dst e) i]
          refine le_trans (Finset.card_le_card ?_) (Finset.card_image_le
            (s := Finset.univ.filter (fun t => f (dst e) t = i))
            (f := fun t => f (src e) ((π e).symm t)))
          intro k hk
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
          obtain ⟨t, h1, h2⟩ := hSU _ hk
          simp only at h1 h2
          exact Finset.mem_image.2 ⟨π e t, by simp [h2], by simp [h1]⟩
        convert this
    · intro e A
      have : (∑ i ∈ A, P (src e) i) + (∑ i ∈ Finset.univ \ A,
          ((Finset.univ.filter (fun j => ∃ i ∈ A, R e i j)).filter
            (fun j => (e, i, j) ∈ S)).card) ≤
          ∑ j ∈ Finset.univ.filter (fun j => ∃ i ∈ A, R e i j), P (dst e) j := by
        set N := Finset.univ.filter (fun j => ∃ i ∈ A, R e i j) with hN
        rw [← L2 (fun i j => (e, i, j) ∈ S) A N]
        have e1 : ∑ i ∈ A, P (src e) i = (Finset.univ.filter (fun t => f (src e) t ∈ A)).card := by
          rw [L1]; simp only [hcnt']
        have e2 : ∑ j ∈ N, P (dst e) j = (Finset.univ.filter (fun t => f (dst e) t ∈ N)).card := by
          rw [L1]; simp only [hcnt']
        rw [e1, e2]
        let T1 := Finset.univ.filter (fun t => f (src e) t ∈ A)
        let Q2 := Finset.univ.filter (fun t => f (src e) t ∉ A ∧ f (dst e) (π e t) ∈ N ∧
          (e, f (src e) t, f (dst e) (π e t)) ∈ S)
        have k1 : (Finset.univ.filter (fun p : Fin q × Fin q =>
            p.1 ∉ A ∧ p.2 ∈ N ∧ (e, p.1, p.2) ∈ S)).card ≤ Q2.card := by
          refine le_trans (Finset.card_le_card ?_) (Finset.card_image_le
            (s := Q2) (f := fun t => (f (src e) t, f (dst e) (π e t))))
          rintro ⟨i, j⟩ hp
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
          obtain ⟨h1, h2, h3⟩ := hp
          obtain ⟨t, ht1, ht2⟩ := hSU _ h3
          simp only at ht1 ht2
          refine Finset.mem_image.2 ⟨t, ?_, by rw [ht1, ht2]⟩
          simp only [Q2, Finset.mem_filter, Finset.mem_univ, true_and]
          rw [ht1, ht2]; exact ⟨h1, h2, h3⟩
        have hdisj : Disjoint T1 Q2 := by
          rw [Finset.disjoint_left]
          intro t h1 h2
          simp only [T1, Q2, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
          exact h2.1 h1
        have k2 : (T1 ∪ Q2).card ≤ (Finset.univ.filter (fun t => f (dst e) t ∈ N)).card := by
          rw [← Finset.card_image_of_injective (T1 ∪ Q2) (π e).injective]
          apply Finset.card_le_card
          intro t' ht'
          obtain ⟨t, ht, rfl⟩ := Finset.mem_image.1 ht'
          simp only [T1, Q2, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
            true_and] at ht ⊢
          rcases ht with h | h
          · rw [hN]; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            exact ⟨_, h, hR e t⟩
          · exact h.2.1
        rw [Finset.card_union_of_disjoint hdisj] at k2
        have k3 : T1.card = (Finset.univ.filter (fun t => f (src e) t ∈ A)).card := rfl
        omega
      convert this
  · rintro ⟨F, hFR, hcount, hlink, hnrc, hcut⟩
    choose f hf using fun v => exists_coloring (d := 1 * d) (P v) (by rw [Nat.one_mul]; exact hP v)
    have hedge : ∀ e, ∃ σ : Equiv.Perm (Fin (1 * d)), (∀ t, R e (f (src e) t) (f (dst e) (σ t))) ∧
        ∀ i j, F e i j → ∃ t, f (src e) t = i ∧ f (dst e) (σ t) = j := by
      intro e
      apply edge_perm hD (f (src e)) (f (dst e)) (R e) (F e) (hFR e)
      · intro i; rw [hf]; convert (hnrc e i).1
      · intro j; rw [hf]; convert (hnrc e j).2
      · intro A; simp only [hf]; convert hcut e A
    choose π hπR hπF using hedge
    obtain ⟨π', hv', hconn'⟩ := exists_conn src dst R F f hcyc (fun s => 0 < P s.1 s.2) hlink
      (by intro v t; rw [← hf]; exact Finset.card_pos.2 ⟨t, by simp⟩) ⟨π, hπR, hπF⟩
      (⟨0, hn⟩, ⟨0, hD⟩)
    refine ⟨π', f, ?_, hv'.1, ?_⟩
    · intro x y; exact (RJ_symm src dst π' (hconn' x)).trans (hconn' y)
    · intro v c; rw [Nat.one_mul (P v c), ← hf v c]; convert rfl
