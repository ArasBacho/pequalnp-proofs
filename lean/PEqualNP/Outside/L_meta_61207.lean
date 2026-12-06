import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_61207

open Finset

theorem no_tri {W : Type*} {H : SimpleGraph W} (h : H.Colorable 2) {x y z : W}
    (hxy : H.Adj x y) (hyz : H.Adj y z) (hxz : H.Adj x z) : False := by
  obtain ⟨c⟩ := h
  have h1 := c.valid hxy
  have h2 := c.valid hyz
  have h3 := c.valid hxz
  revert h1 h2 h3
  generalize c x = a
  generalize c y = b
  generalize c z = d
  revert a b d
  decide

def mkG {n : ℕ} (f : Fin n → Fin 3) : SimpleGraph (Fin n) where
  Adj i j := f i ≠ f j
  symm := ⟨fun _ _ h => Ne.symm h⟩
  loopless := ⟨fun _ h => h rfl⟩

theorem card_ne (a : Fin 3) : Fintype.card {b : Fin 3 // b ≠ a} = 2 := by
  fin_cases a <;> rfl

theorem hits_of_works {n : ℕ} (F : Finset (Finset (Fin n)))
    (hw : ∀ G : SimpleGraph (Fin n), G.Colorable 3 → G.Colorable 2 ∨ ∃ A ∈ F,
      (∀ i ∈ A, ∀ j ∈ A, ¬ G.Adj i j) ∧ (G.induce ((↑A : Set (Fin n))ᶜ)).Colorable 2)
    (f : Fin n → Fin 3) (hf : Function.Surjective f) :
    ∃ a : Fin 3, ∃ A ∈ F, ∀ v, v ∈ A ↔ f v = a := by
  obtain ⟨x, hx⟩ := hf 0
  obtain ⟨y, hy⟩ := hf 1
  obtain ⟨z, hz⟩ := hf 2
  have col3 : (mkG f).Colorable 3 := ⟨SimpleGraph.Coloring.mk f (fun h => h)⟩
  rcases hw _ col3 with h2 | ⟨A, hA, hind, hcol⟩
  · exact (no_tri h2 (x := x) (y := y) (z := z) (by simp [mkG, hx, hy])
      (by simp [mkG, hy, hz]) (by simp [mkG, hx, hz])).elim
  · have key : ∀ v, v ∉ A → ∀ w, w ∉ A → ∀ u, u ∉ A → f v ≠ f w → f w ≠ f u → f v ≠ f u →
        False := by
      intro v hv w hw u hu h1 h2 h3
      exact no_tri hcol (x := ⟨v, by simpa using hv⟩) (y := ⟨w, by simpa using hw⟩)
        (z := ⟨u, by simpa using hu⟩) h1 h2 h3
    have hne : A.Nonempty := by
      by_contra h
      rw [Finset.not_nonempty_iff_eq_empty] at h
      subst h
      exact key x (by simp) y (by simp) z (by simp) (by simp [hx, hy]) (by simp [hy, hz])
        (by simp [hx, hz])
    obtain ⟨a, ha⟩ := hne
    obtain ⟨b, hb⟩ : ∃ b, f a = b := ⟨_, rfl⟩
    have hAb : ∀ w ∈ A, f w = b := by
      intro w hw
      by_cases e : w = a
      · rw [e, hb]
      · have := hind w hw a ha
        simp only [mkG, ne_eq, not_not] at this
        rw [this, hb]
    refine ⟨b, A, hA, fun v => ⟨hAb v, fun hv => ?_⟩⟩
    by_contra hvA
    have out : ∀ w, f w ≠ b → w ∉ A := fun w hw hm => hw (hAb w hm)
    fin_cases b
    · exact key v hvA y (out y (by simp [hy])) z (out z (by simp [hz]))
        (by simp [hv, hy]) (by simp [hy, hz]) (by simp [hv, hz])
    · exact key v hvA x (out x (by simp [hx])) z (out z (by simp [hz]))
        (by simp [hv, hx]) (by simp [hx, hz]) (by simp [hv, hz])
    · exact key v hvA x (out x (by simp [hx])) y (out y (by simp [hy]))
        (by simp [hv, hx]) (by simp [hx, hy]) (by simp [hv, hy])

theorem works_of_hits {n : ℕ} (F : Finset (Finset (Fin n)))
    (hh : ∀ f : Fin n → Fin 3, Function.Surjective f → ∃ a : Fin 3, ∃ A ∈ F, ∀ v, v ∈ A ↔ f v = a)
    (G : SimpleGraph (Fin n)) :
    G.Colorable 3 ↔ G.Colorable 2 ∨ ∃ A ∈ F,
      (∀ i ∈ A, ∀ j ∈ A, ¬ G.Adj i j) ∧ (G.induce ((↑A : Set (Fin n))ᶜ)).Colorable 2 := by
  constructor
  · rintro ⟨c⟩
    by_cases hs : Function.Surjective c
    · obtain ⟨a, A, hA, hAa⟩ := hh c hs
      right
      refine ⟨A, hA, ?_, ?_⟩
      · intro i hi j hj hadj
        exact c.valid hadj (by rw [(hAa i).1 hi, (hAa j).1 hj])
      · have := (SimpleGraph.Coloring.mk (G := G.induce ((↑A : Set (Fin n))ᶜ))
          (fun v => (⟨c v.1, fun h => v.2 (by simpa using (hAa _).2 h)⟩ : {b : Fin 3 // b ≠ a}))
          (fun {v w} h e => c.valid h (congrArg Subtype.val e))).colorable
        rwa [card_ne] at this
    · left
      simp only [Function.Surjective, not_forall, not_exists] at hs
      obtain ⟨a, ha⟩ := hs
      have := (SimpleGraph.Coloring.mk (G := G)
          (fun v => (⟨c v, ha v⟩ : {b : Fin 3 // b ≠ a}))
          (fun {v w} h e => c.valid h (congrArg Subtype.val e))).colorable
      rwa [card_ne] at this
  · rintro (h | ⟨A, hA, hind, ⟨c⟩⟩)
    · exact h.mono (by norm_num)
    · refine ⟨SimpleGraph.Coloring.mk
        (fun v => if h : v ∈ A then (2 : Fin 3) else (c ⟨v, by simpa using h⟩).castSucc) ?_⟩
      intro v w hvw
      by_cases hv : v ∈ A <;> by_cases hw : w ∈ A <;> simp only [hv, hw, dite_true, dite_false]
      · exact (hind v hv w hw hvw).elim
      · intro e
        have := (c ⟨w, by simpa using hw⟩).isLt
        rw [Fin.ext_iff] at e
        simp at e
        omega
      · intro e
        have := (c ⟨v, by simpa using hv⟩).isLt
        rw [Fin.ext_iff] at e
        simp at e
        omega
      · intro e
        exact c.valid (v := ⟨v, by simpa using hv⟩) (w := ⟨w, by simpa using hw⟩) hvw
          (Fin.castSucc_injective _ e)


def bankP (n : ℕ) (A : Finset (Fin n)) : Prop :=
  A.Nonempty ∧ (A.card < n/3 ∨ (A.card = n/3 ∧
      (n%3 = 2 ∨ (n%3 = 0 ∧ ∃ v ∈ A, v.val = 0) ∨ (n%3 = 1 ∧ ∀ v ∈ A, v.val ≠ 0))))

def Hits {n : ℕ} (F : Finset (Finset (Fin n))) : Prop :=
  ∀ f : Fin n → Fin 3, Function.Surjective f → ∃ a : Fin 3, ∃ A ∈ F, ∀ v, v ∈ A ↔ f v = a

theorem arith3 (c : Fin 3 → ℕ) (a0 : Fin 3) (t r : ℕ) (h : c 0 + c 1 + c 2 = 3 * t + r)
    (hr : r < 3) (hp : ∀ a, 0 < c a) :
    ∃ a, 0 < c a ∧ (c a < t ∨ (c a = t ∧ (r = 2 ∨ (r = 0 ∧ a0 = a) ∨ (r = 1 ∧ a0 ≠ a)))) := by
  by_cases h0 : c 0 < t
  · exact ⟨0, hp 0, Or.inl h0⟩
  by_cases h1 : c 1 < t
  · exact ⟨1, hp 1, Or.inl h1⟩
  by_cases h2 : c 2 < t
  · exact ⟨2, hp 2, Or.inl h2⟩
  interval_cases r
  · exact ⟨a0, hp a0, Or.inr ⟨by fin_cases a0 <;> simp <;> omega, Or.inr (Or.inl ⟨rfl, rfl⟩)⟩⟩
  · fin_cases a0
    · by_cases e : c 1 = t
      · exact ⟨1, hp 1, Or.inr ⟨e, Or.inr (Or.inr ⟨rfl, by decide⟩)⟩⟩
      · exact ⟨2, hp 2, Or.inr ⟨by omega, Or.inr (Or.inr ⟨rfl, by decide⟩)⟩⟩
    · by_cases e : c 0 = t
      · exact ⟨0, hp 0, Or.inr ⟨e, Or.inr (Or.inr ⟨rfl, by decide⟩)⟩⟩
      · exact ⟨2, hp 2, Or.inr ⟨by omega, Or.inr (Or.inr ⟨rfl, by decide⟩)⟩⟩
    · by_cases e : c 0 = t
      · exact ⟨0, hp 0, Or.inr ⟨e, Or.inr (Or.inr ⟨rfl, by decide⟩)⟩⟩
      · exact ⟨1, hp 1, Or.inr ⟨by omega, Or.inr (Or.inr ⟨rfl, by decide⟩)⟩⟩
  · by_cases e : c 0 = t
    · exact ⟨0, hp 0, Or.inr ⟨e, Or.inl rfl⟩⟩
    by_cases e1 : c 1 = t
    · exact ⟨1, hp 1, Or.inr ⟨e1, Or.inl rfl⟩⟩
    · exact ⟨2, hp 2, Or.inr ⟨by omega, Or.inl rfl⟩⟩

theorem bank_hits {n : ℕ} (hn : 3 ≤ n) (B : Finset (Finset (Fin n)))
    (hB : ∀ A, A ∈ B ↔ bankP n A) : Hits B := by
  intro f hf
  let C : Fin 3 → Finset (Fin n) := fun a => univ.filter (fun v => f v = a)
  have hC : ∀ a v, v ∈ C a ↔ f v = a := by simp [C]
  suffices ∃ a, bankP n (C a) by
    obtain ⟨a, ha⟩ := this
    exact ⟨a, C a, (hB _).2 ha, hC a⟩
  have hsum : (C 0).card + (C 1).card + (C 2).card = n := by
    have := card_eq_sum_card_fiberwise (f := f) (s := (univ : Finset (Fin n))) (t := univ)
      (fun x _ => mem_univ _)
    simp only [card_univ, Fintype.card_fin, Fin.sum_univ_three] at this
    exact this.symm
  have hpos : ∀ a, 0 < (C a).card := fun a => by
    obtain ⟨v, hv⟩ := hf a
    exact card_pos.2 ⟨v, (hC a v).2 hv⟩
  obtain ⟨a0, ha0⟩ : ∃ a0, f ⟨0, by omega⟩ = a0 := ⟨_, rfl⟩
  have hv0 : ∀ a, (∃ v ∈ C a, v.val = 0) ↔ a0 = a := by
    intro a
    constructor
    · rintro ⟨v, hv, h0⟩
      have : v = ⟨0, by omega⟩ := Fin.ext h0
      rw [← ha0, ← this]
      exact (hC a v).1 hv
    · intro h
      exact ⟨⟨0, by omega⟩, (hC a _).2 (by rw [ha0, h]), rfl⟩
  have hv0' : ∀ a, (∀ v ∈ C a, v.val ≠ 0) ↔ a0 ≠ a := by
    intro a
    rw [ne_eq, ← hv0]
    simp only [not_exists, not_and]
  have hmod := Nat.div_add_mod n 3
  have hlt := Nat.mod_lt n (by norm_num : 3 > 0)
  obtain ⟨a, h1, h2⟩ := arith3 (fun a => (C a).card) a0 (n/3) (n%3) (by show (C 0).card + (C 1).card + (C 2).card = 3 * (n/3) + n%3; omega) hlt hpos
  refine ⟨a, card_pos.1 h1, ?_⟩
  rw [hv0, hv0']
  exact h2

theorem hit3 {n : ℕ} {F : Finset (Finset (Fin n))} (hF : Hits F) {A B : Finset (Fin n)}
    (hAB : Disjoint A B) (hA : A.Nonempty) (hB : B.Nonempty) (hR : (univ \ (A ∪ B)).Nonempty) :
    A ∈ F ∨ B ∈ F ∨ univ \ (A ∪ B) ∈ F := by
  classical
  have hAB' : ∀ v, v ∈ A → v ∉ B := fun v hv hw => disjoint_left.1 hAB hv hw
  let f : Fin n → Fin 3 := fun v => if v ∈ A then 0 else if v ∈ B then 1 else 2
  have hsurj : Function.Surjective f := by
    intro a
    fin_cases a
    · obtain ⟨v, hv⟩ := hA
      exact ⟨v, by simp [f, hv]⟩
    · obtain ⟨v, hv⟩ := hB
      exact ⟨v, by simp [f, hv, disjoint_right.1 hAB hv]⟩
    · obtain ⟨v, hv⟩ := hR
      simp only [mem_sdiff, mem_univ, mem_union, true_and, not_or] at hv
      exact ⟨v, by simp [f, hv]⟩
  obtain ⟨a, X, hX, hXa⟩ := hF f hsurj
  have hXe : ∀ Y : Finset (Fin n), (∀ v, v ∈ Y ↔ f v = a) → X = Y := fun Y hY => by
    ext v
    rw [hXa, hY]
  fin_cases a
  · left
    rwa [← hXe A (fun v => by by_cases hv : v ∈ A <;> by_cases hw : v ∈ B <;> simp [f, hv, hw])]
  · right; left
    rwa [← hXe B (fun v => by
      by_cases hv : v ∈ A <;> by_cases hw : v ∈ B <;> simp [f, hv, hw]
      exact hAB' v hv hw)]
  · right; right
    rwa [← hXe (univ \ (A ∪ B)) (fun v => by
      by_cases hv : v ∈ A <;> by_cases hw : v ∈ B <;> simp [f, hv, hw])]

theorem card_compl {n : ℕ} {A B : Finset (Fin n)} (hAB : Disjoint A B) :
    (univ \ (A ∪ B)).card = n - A.card - B.card := by
  rw [card_sdiff_of_subset (subset_univ _), card_union_of_disjoint hAB, card_univ,
    Fintype.card_fin]
  omega

theorem force {n : ℕ} {F : Finset (Finset (Fin n))} (hF : Hits F) (t : ℕ)
    (hsz : ∀ A ∈ F, A.card ≤ t) {A : Finset (Fin n)} (hA : A.Nonempty)
    (hc : A.card + 2 * t + 2 ≤ n) : A ∈ F := by
  obtain ⟨B, hBs, hBc⟩ := exists_subset_card_eq (s := univ \ A) (n := t + 1)
    (by rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin]; omega)
  have hAB : Disjoint A B := by
    rw [subset_sdiff] at hBs
    exact hBs.2.symm
  have hcard := card_compl hAB
  rcases hit3 hF hAB hA (card_pos.1 (by omega)) (card_pos.1 (by omega)) with h | h | h
  · exact h
  · have := hsz _ h; omega
  · have := hsz _ h; omega

theorem no_two {n : ℕ} {F : Finset (Finset (Fin n))} (hF : Hits F) (t : ℕ)
    (hsz : ∀ A ∈ F, A.card ≤ t) {A B : Finset (Fin n)} (hAB : Disjoint A B)
    (hA : A.Nonempty) (hB : B.Nonempty) (hAF : A ∉ F) (hBF : B ∉ F)
    (hc : A.card + B.card + t + 1 ≤ n) : False := by
  have hcard := card_compl hAB
  rcases hit3 hF hAB hA hB (card_pos.1 (by omega)) with h | h | h
  · exact hAF h
  · exact hBF h
  · have := hsz _ h; omega


theorem pascal (n t : ℕ) (hn : 1 ≤ n) (ht : 1 ≤ t) :
    n.choose t = (n-1).choose (t-1) + (n-1).choose t := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  obtain ⟨k, rfl⟩ : ∃ k, t = k + 1 := ⟨t - 1, by omega⟩
  simp [Nat.choose_succ_succ]

theorem card_layers {n : ℕ} (F : Finset (Finset (Fin n))) (t : ℕ) (h : ∀ A ∈ F, A.card ≤ t) :
    F.card = ∑ s ∈ range (t+1), (F.filter (fun A => A.card = s)).card :=
  card_eq_sum_card_fiberwise (fun A hA => by
    have := h A (mem_coe.1 hA)
    simp only [coe_range, Set.mem_Iio]
    omega)

theorem bank_le {n : ℕ} (B : Finset (Finset (Fin n))) (hB : ∀ A, A ∈ B ↔ bankP n A) :
    ∀ A ∈ B, A.card ≤ n/3 := by
  intro A hA
  rcases ((hB A).1 hA).2 with h | h <;> omega

theorem layer_lt {n : ℕ} (B : Finset (Finset (Fin n))) (hB : ∀ A, A ∈ B ↔ bankP n A)
    (s : ℕ) (hs : s < n/3) :
    (B.filter (fun A => A.card = s)).card = if s = 0 then 0 else n.choose s := by
  split_ifs with h0
  · rw [card_eq_zero, filter_eq_empty_iff]
    intro A hA
    have := ((hB A).1 hA).1.card_pos
    omega
  · have : B.filter (fun A => A.card = s) = powersetCard s univ := by
      ext A
      simp only [mem_filter, hB, mem_powersetCard, subset_univ, true_and, bankP]
      constructor
      · exact fun h => h.2
      · intro h
        exact ⟨⟨card_pos.1 (by omega), Or.inl (by omega)⟩, h⟩
    rw [this, card_powersetCard, card_univ, Fintype.card_fin]

theorem avoid_card {n : ℕ} (hn : 1 ≤ n) (t : ℕ) :
    ((powersetCard t (univ : Finset (Fin n))).filter (fun A => ∀ v ∈ A, v.val ≠ 0)).card
      = (n-1).choose t := by
  have : (powersetCard t (univ : Finset (Fin n))).filter (fun A => ∀ v ∈ A, v.val ≠ 0)
      = powersetCard t (univ.erase ⟨0, by omega⟩) := by
    ext A
    simp only [mem_filter, mem_powersetCard, subset_univ, true_and]
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨fun v hv => mem_erase.2 ⟨fun e => h2 v hv (by rw [e]), mem_univ _⟩, h1⟩
    · rintro ⟨h1, h2⟩
      refine ⟨h2, fun v hv e => ?_⟩
      have := (mem_erase.1 (h1 hv)).1
      exact this (Fin.ext e)
  rw [this, card_powersetCard, card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin]

theorem contain_card {n : ℕ} (hn : 1 ≤ n) (t : ℕ) (ht : 1 ≤ t) :
    ((powersetCard t (univ : Finset (Fin n))).filter (fun A => ∃ v ∈ A, v.val = 0)).card
      = (n-1).choose (t-1) := by
  have h1 := card_filter_add_card_filter_not (s := powersetCard t (univ : Finset (Fin n)))
    (fun A => ∃ v ∈ A, v.val = 0)
  have h2 := avoid_card hn t
  have h3 : (powersetCard t (univ : Finset (Fin n))).filter (fun A => ¬ ∃ v ∈ A, v.val = 0)
      = (powersetCard t (univ : Finset (Fin n))).filter (fun A => ∀ v ∈ A, v.val ≠ 0) := by
    apply filter_congr
    intro A _
    simp
  rw [h3, h2, card_powersetCard, card_univ, Fintype.card_fin, pascal n t hn ht] at h1
  omega

theorem layer_top {n : ℕ} (hn : 3 ≤ n) (B : Finset (Finset (Fin n)))
    (hB : ∀ A, A ∈ B ↔ bankP n A) :
    (B.filter (fun A => A.card = n/3)).card = if n%3 = 0 then (n-1).choose (n/3-1) else
      if n%3 = 1 then (n-1).choose (n/3) else n.choose (n/3) := by
  have ht : 1 ≤ n/3 := by omega
  have hlt := Nat.mod_lt n (by norm_num : 3 > 0)
  split_ifs with r0 r1
  · rw [← contain_card (by omega) _ ht]
    congr 1
    ext A
    simp only [mem_filter, hB, mem_powersetCard, subset_univ, true_and, bankP]
    constructor
    · rintro ⟨⟨_, h⟩, h2⟩
      refine ⟨h2, ?_⟩
      rcases h with h | ⟨_, h | ⟨_, h⟩ | ⟨h, _⟩⟩ <;> first | omega | exact h
    · rintro ⟨h2, h⟩
      exact ⟨⟨card_pos.1 (by omega), Or.inr ⟨h2, Or.inr (Or.inl ⟨r0, h⟩)⟩⟩, h2⟩
  · rw [← avoid_card (by omega) _]
    congr 1
    ext A
    simp only [mem_filter, hB, mem_powersetCard, subset_univ, true_and, bankP]
    constructor
    · rintro ⟨⟨_, h⟩, h2⟩
      refine ⟨h2, ?_⟩
      rcases h with h | ⟨_, h | ⟨h, _⟩ | ⟨_, h⟩⟩ <;> first | omega | exact h
    · rintro ⟨h2, h⟩
      exact ⟨⟨card_pos.1 (by omega), Or.inr ⟨h2, Or.inr (Or.inr ⟨r1, h⟩)⟩⟩, h2⟩
  · have r2 : n % 3 = 2 := by omega
    have : B.filter (fun A => A.card = n/3) = powersetCard (n/3) univ := by
      ext A
      simp only [mem_filter, hB, mem_powersetCard, subset_univ, true_and, bankP]
      constructor
      · exact fun h => h.2
      · intro h2
        exact ⟨⟨card_pos.1 (by omega), Or.inr ⟨h2, Or.inl r2⟩⟩, h2⟩
    rw [this, card_powersetCard, card_univ, Fintype.card_fin]

theorem bank_card {n : ℕ} (hn : 3 ≤ n) (B : Finset (Finset (Fin n)))
    (hB : ∀ A, A ∈ B ↔ bankP n A) :
    B.card = (∑ s ∈ Finset.range (n/3), if s = 0 then 0 else n.choose s) +
      (if n%3 = 0 then (n-1).choose (n/3-1) else
        if n%3 = 1 then (n-1).choose (n/3) else n.choose (n/3)) := by
  rw [card_layers B (n/3) (bank_le B hB), sum_range_succ, layer_top hn B hB]
  congr 1
  exact sum_congr rfl (fun s hs => layer_lt B hB s (mem_range.1 hs))


def Om {n : ℕ} (S : Finset (Fin n)) (t : ℕ) : Finset (Finset (Fin n) × Finset (Fin n)) :=
  ((S.powersetCard t) ×ˢ (S.powersetCard t)).filter (fun p => Disjoint p.1 p.2)

theorem mem_Om {n : ℕ} {S : Finset (Fin n)} {t : ℕ} {p : Finset (Fin n) × Finset (Fin n)} :
    p ∈ Om S t ↔ (p.1 ⊆ S ∧ p.1.card = t) ∧ (p.2 ⊆ S ∧ p.2.card = t) ∧ Disjoint p.1 p.2 := by
  simp [Om, mem_powersetCard, and_assoc]

theorem fiber_card {n : ℕ} {S : Finset (Fin n)} {t : ℕ} (hS : S.card = 3 * t) {X : Finset (Fin n)}
    (hX : X ∈ S.powersetCard t) :
    ((S.powersetCard t).filter (fun Y => Disjoint X Y)).card = (2 * t).choose t := by
  rw [mem_powersetCard] at hX
  have : (S.powersetCard t).filter (fun Y => Disjoint X Y) = (S \ X).powersetCard t := by
    ext Y
    simp only [mem_filter, mem_powersetCard, subset_sdiff]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩
      exact ⟨⟨h1, h3.symm⟩, h2⟩
    · rintro ⟨⟨h1, h3⟩, h2⟩
      exact ⟨⟨h1, h2⟩, h3.symm⟩
  rw [this, card_powersetCard, card_sdiff_of_subset hX.1, hS, hX.2]
  congr 1
  omega

theorem sum_fst {n : ℕ} {S : Finset (Fin n)} {t : ℕ} (hS : S.card = 3 * t)
    (g : Finset (Fin n) → ℕ) :
    ∑ p ∈ Om S t, g p.1 = (2 * t).choose t * ∑ X ∈ S.powersetCard t, g X := by
  rw [Om, sum_filter, sum_product, mul_sum]
  refine sum_congr rfl (fun X hX => ?_)
  rw [← sum_filter]
  show ∑ a ∈ (S.powersetCard t).filter (fun Y => Disjoint X Y), g X = _
  rw [sum_const, fiber_card hS hX, smul_eq_mul, mul_comm]

theorem sum_snd {n : ℕ} {S : Finset (Fin n)} {t : ℕ} (g : Finset (Fin n) → ℕ) :
    ∑ p ∈ Om S t, g p.2 = ∑ p ∈ Om S t, g p.1 := by
  refine sum_nbij' Prod.swap Prod.swap ?_ ?_ (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)
  · intro p hp
    rw [mem_Om] at hp ⊢
    exact ⟨hp.2.1, hp.1, hp.2.2.symm⟩
  · intro p hp
    rw [mem_Om] at hp ⊢
    exact ⟨hp.2.1, hp.1, hp.2.2.symm⟩

theorem third_props {n : ℕ} {S : Finset (Fin n)} {t : ℕ} (hS : S.card = 3 * t)
    {p : Finset (Fin n) × Finset (Fin n)} (hp : p ∈ Om S t) :
    (p.1, S \ (p.1 ∪ p.2)) ∈ Om S t ∧ S \ (p.1 ∪ (S \ (p.1 ∪ p.2))) = p.2 := by
  rw [mem_Om] at hp
  obtain ⟨⟨h1, c1⟩, ⟨h2, c2⟩, hd⟩ := hp
  refine ⟨?_, ?_⟩
  · rw [mem_Om]
    refine ⟨⟨h1, c1⟩, ⟨sdiff_subset, ?_⟩, ?_⟩
    · rw [card_sdiff_of_subset (union_subset h1 h2), card_union_of_disjoint hd]
      omega
    · rw [disjoint_left]
      intro v hv hv2
      simp only [mem_sdiff, mem_union, not_or] at hv2
      exact hv2.2.1 hv
  · ext v
    simp only [mem_sdiff, mem_union, not_or, not_and, not_not]
    constructor
    · rintro ⟨hS', hX, h⟩
      exact h hS' hX
    · intro hv
      exact ⟨h2 hv, fun hX => disjoint_left.1 hd hX hv, fun _ _ => hv⟩

theorem sum_third {n : ℕ} {S : Finset (Fin n)} {t : ℕ} (hS : S.card = 3 * t)
    (g : Finset (Fin n) → ℕ) :
    ∑ p ∈ Om S t, g (S \ (p.1 ∪ p.2)) = ∑ p ∈ Om S t, g p.2 := by
  refine sum_nbij' (fun p => (p.1, S \ (p.1 ∪ p.2))) (fun p => (p.1, S \ (p.1 ∪ p.2)))
    ?_ ?_ ?_ ?_ (fun _ _ => rfl)
  · intro p hp
    exact (third_props hS (mem_coe.1 hp)).1
  · intro p hp
    exact (third_props hS (mem_coe.1 hp)).1
  · intro p hp
    simp only
    rw [(third_props hS hp).2]
  · intro p hp
    simp only
    rw [(third_props hS hp).2]

theorem card_Om {n : ℕ} {S : Finset (Fin n)} {t : ℕ} (hS : S.card = 3 * t) :
    (Om S t).card = (2 * t).choose t * (3 * t).choose t := by
  rw [card_eq_sum_ones, sum_fst hS (fun _ => 1), ← card_eq_sum_ones, card_powersetCard, hS]

theorem part_e {n : ℕ} (hn : 3 ≤ n) (F : Finset (Finset (Fin n))) (hF : Hits F) :
    (3 * (n/3)).choose (n/3) ≤ 3 * F.card := by
  set t := n / 3 with ht
  have ht1 : 1 ≤ t := by omega
  set S : Finset (Fin n) := univ.filter (fun v : Fin n => v.val < 3 * t) with hSdef
  have hS : S.card = 3 * t := by
    rw [hSdef, Fin.card_filter_val_lt]
    omega
  set R : Finset (Fin n) := univ \ S with hR
  set K := (2 * t).choose t with hK
  have hKpos : 0 < K := Nat.choose_pos (by omega)
  have key : ∀ p ∈ Om S t, 1 ≤ (if p.1 ∈ F then 1 else 0) + (if p.2 ∈ F then 1 else 0) +
      (if (S \ (p.1 ∪ p.2)) ∪ R ∈ F then 1 else 0) := by
    intro p hp
    obtain ⟨_, ⟨_, c3⟩, _⟩ := mem_Om.1 (third_props hS hp).1
    rw [mem_Om] at hp
    obtain ⟨⟨h1, c1⟩, ⟨h2, c2⟩, hd⟩ := hp
    have he : univ \ (p.1 ∪ p.2) = (S \ (p.1 ∪ p.2)) ∪ R := by
      ext v
      by_cases hv : v ∈ S
      · simp [hR, hv]
      · have n1 : v ∉ p.1 := fun h => hv (h1 h)
        have n2 : v ∉ p.2 := fun h => hv (h2 h)
        simp [hR, hv, n1, n2]
    have hne : (S \ (p.1 ∪ p.2)).Nonempty := card_pos.1 (by simp only at c3; omega)
    rcases hit3 hF hd (card_pos.1 (by omega)) (card_pos.1 (by omega))
      (by rw [he]; exact hne.mono subset_union_left) with h | h | h
    · rw [if_pos h]; omega
    · rw [if_pos h]; omega
    · rw [he] at h
      rw [if_pos h]; omega
  have hsum := sum_le_sum key
  have e1 : ∑ p ∈ Om S t, (if p.1 ∈ F then 1 else 0) =
      K * ∑ X ∈ S.powersetCard t, (if X ∈ F then 1 else 0) :=
    sum_fst hS (fun X => if X ∈ F then 1 else 0)
  have e2 : ∑ p ∈ Om S t, (if p.2 ∈ F then 1 else 0) =
      K * ∑ X ∈ S.powersetCard t, (if X ∈ F then 1 else 0) :=
    (sum_snd (fun X => if X ∈ F then 1 else 0)).trans e1
  have e3 : ∑ p ∈ Om S t, (if (S \ (p.1 ∪ p.2)) ∪ R ∈ F then 1 else 0) =
      K * ∑ X ∈ S.powersetCard t, (if X ∪ R ∈ F then 1 else 0) :=
    (sum_third hS (fun Z => if Z ∪ R ∈ F then 1 else 0)).trans
      ((sum_snd (fun Z => if Z ∪ R ∈ F then 1 else 0)).trans
        (sum_fst hS (fun Z => if Z ∪ R ∈ F then 1 else 0)))
  rw [sum_const, smul_eq_mul, mul_one, card_Om hS, sum_add_distrib, sum_add_distrib,
    e1, e2, e3] at hsum
  have ha : ∑ X ∈ S.powersetCard t, (if X ∈ F then 1 else 0) ≤ F.card := by
    rw [sum_boole]
    exact card_le_card (fun X hX => (mem_filter.1 hX).2)
  have hb : ∑ X ∈ S.powersetCard t, (if X ∪ R ∈ F then 1 else 0) ≤ F.card := by
    rw [sum_boole]
    refine card_le_card_of_injOn (fun X => X ∪ R) (fun X hX => (mem_filter.1 hX).2) ?_
    intro X1 hX1 X2 hX2 he
    have s1 := (mem_powersetCard.1 (mem_filter.1 hX1).1).1
    have s2 := (mem_powersetCard.1 (mem_filter.1 hX2).1).1
    ext v
    have := Finset.ext_iff.1 he v
    by_cases hv : v ∈ S
    · simpa [hR, hv] using this
    · have : v ∉ X1 := fun h => hv (s1 h)
      have : v ∉ X2 := fun h => hv (s2 h)
      simp [*]
  have : K * (3 * t).choose t ≤ K * (3 * F.card) := by
    calc K * (3 * t).choose t ≤ K * (∑ X ∈ S.powersetCard t, (if X ∈ F then 1 else 0)) +
        K * (∑ X ∈ S.powersetCard t, (if X ∈ F then 1 else 0)) +
        K * (∑ X ∈ S.powersetCard t, (if X ∪ R ∈ F then 1 else 0)) := hsum
      _ ≤ K * F.card + K * F.card + K * F.card := by gcongr
      _ = K * (3 * F.card) := by ring
  exact Nat.le_of_mul_le_mul_left this hKpos


theorem kleitman {n : ℕ} {F : Finset (Finset (Fin n))} (hF : Hits F) (t : ℕ) (hn : n = 3 * t)
    (ht : 1 ≤ t) (hsz : ∀ A ∈ F, A.card ≤ t) :
    3 * (((powersetCard (t-1) univ).filter (fun A : Finset (Fin n) => A.Nonempty ∧ A ∉ F)).card +
      ((powersetCard t univ).filter (fun A : Finset (Fin n) => A ∉ F)).card)
      ≤ 2 * (3 * t).choose t := by
  set M1 := (powersetCard (t-1) univ).filter (fun A : Finset (Fin n) => A.Nonempty ∧ A ∉ F)
    with hM1
  set P := powersetCard t (univ : Finset (Fin n)) with hP
  set M2 := P.filter (fun A => A ∉ F) with hM2
  have hS : (univ : Finset (Fin n)).card = 3 * t := by rw [card_univ, Fintype.card_fin, hn]
  set K := (2 * t).choose t with hK
  have hKpos : 0 < K := Nat.choose_pos (by omega)
  let bW : Finset (Fin n) → ℕ := fun W => (M1.filter (fun A => A ⊆ W)).card
  let cW : Finset (Fin n) → ℕ := fun W => if W ∉ F then 1 else 0
  have memM1 : ∀ A, A ∈ M1 → A.card = t - 1 ∧ A.Nonempty ∧ A ∉ F := by
    intro A hA
    rw [hM1, mem_filter, mem_powersetCard] at hA
    exact ⟨hA.1.2, hA.2⟩
  have cross : ∀ W W', W ∈ P → W' ∈ P → Disjoint W W' → 0 < bW W → W' ∈ F ∧ bW W' = 0 := by
    intro W W' hW hW' hd hb
    obtain ⟨A, hA⟩ := card_pos.1 hb
    rw [mem_filter] at hA
    obtain ⟨c1, ne1, nf1⟩ := memM1 A hA.1
    have cW' := (mem_powersetCard.1 hW').2
    refine ⟨?_, ?_⟩
    · by_contra hW'F
      exact no_two hF t hsz (hd.mono_left hA.2) ne1 (card_pos.1 (by omega)) nf1 hW'F (by omega)
    · rw [card_eq_zero, filter_eq_empty_iff]
      intro A' hA' hsub
      obtain ⟨c2, ne2, nf2⟩ := memM1 A' hA'
      exact no_two hF t hsz ((hd.mono_left hA.2).mono_right hsub) ne1 ne2 nf1 nf2 (by omega)
  have bbound : ∀ W ∈ P, bW W ≤ t := by
    intro W hW
    have hc := (mem_powersetCard.1 hW).2
    calc bW W ≤ (W.powersetCard (t-1)).card := by
          apply card_le_card
          intro A hA
          rw [mem_filter] at hA
          exact mem_powersetCard.2 ⟨hA.2, (memM1 A hA.1).1⟩
      _ = t := by
          rw [card_powersetCard, hc, Nat.choose_symm ht, Nat.choose_one_right]
  have cval : ∀ W, (W ∈ F ∧ cW W = 0) ∨ (W ∉ F ∧ cW W = 1) := by
    intro W
    by_cases h : W ∈ F
    · left; exact ⟨h, by simp [cW, h]⟩
    · right; exact ⟨h, by simp [cW, h]⟩
  have per : ∀ p ∈ Om univ t, t * (cW p.1 + cW p.2 + cW (univ \ (p.1 ∪ p.2))) +
      (bW p.1 + bW p.2 + bW (univ \ (p.1 ∪ p.2))) ≤ 2 * t := by
    intro p hp
    obtain ⟨_, ⟨_, c3⟩, hdXZ⟩ := mem_Om.1 (third_props hS hp).1
    have hp' := mem_Om.1 hp
    obtain ⟨⟨_, c1⟩, ⟨_, c2⟩, hd⟩ := hp'
    simp only at c3 hdXZ
    set X := p.1
    set Y := p.2
    set Z := univ \ (X ∪ Y) with hZ
    have hX : X ∈ P := mem_powersetCard.2 ⟨subset_univ _, c1⟩
    have hY : Y ∈ P := mem_powersetCard.2 ⟨subset_univ _, c2⟩
    have hZP : Z ∈ P := mem_powersetCard.2 ⟨subset_univ _, c3⟩
    have hdYZ : Disjoint Y Z := by
      rw [disjoint_left]
      intro v hv hv2
      rw [hZ, mem_sdiff, mem_union] at hv2
      exact hv2.2 (Or.inr hv)
    have hit : X ∈ F ∨ Y ∈ F ∨ Z ∈ F :=
      hit3 hF hd (card_pos.1 (by rw [c1]; omega)) (card_pos.1 (by rw [c2]; omega))
        (card_pos.1 (by rw [c3]; omega))
    have f1 : bW X = 0 ∨ (cW Y = 0 ∧ bW Y = 0) := by
      rcases Nat.eq_zero_or_pos (bW X) with h | h
      · exact Or.inl h
      · obtain ⟨h1, h2⟩ := cross X Y hX hY hd h
        exact Or.inr ⟨by simp [cW, h1], h2⟩
    have f2 : bW X = 0 ∨ (cW Z = 0 ∧ bW Z = 0) := by
      rcases Nat.eq_zero_or_pos (bW X) with h | h
      · exact Or.inl h
      · obtain ⟨h1, h2⟩ := cross X Z hX hZP hdXZ h
        exact Or.inr ⟨by simp [cW, h1], h2⟩
    have f3 : bW Y = 0 ∨ (cW X = 0 ∧ bW X = 0) := by
      rcases Nat.eq_zero_or_pos (bW Y) with h | h
      · exact Or.inl h
      · obtain ⟨h1, h2⟩ := cross Y X hY hX hd.symm h
        exact Or.inr ⟨by simp [cW, h1], h2⟩
    have f4 : bW Y = 0 ∨ (cW Z = 0 ∧ bW Z = 0) := by
      rcases Nat.eq_zero_or_pos (bW Y) with h | h
      · exact Or.inl h
      · obtain ⟨h1, h2⟩ := cross Y Z hY hZP hdYZ h
        exact Or.inr ⟨by simp [cW, h1], h2⟩
    have f5 : bW Z = 0 ∨ (cW X = 0 ∧ bW X = 0) := by
      rcases Nat.eq_zero_or_pos (bW Z) with h | h
      · exact Or.inl h
      · obtain ⟨h1, h2⟩ := cross Z X hZP hX hdXZ.symm h
        exact Or.inr ⟨by simp [cW, h1], h2⟩
    have f6 : bW Z = 0 ∨ (cW Y = 0 ∧ bW Y = 0) := by
      rcases Nat.eq_zero_or_pos (bW Z) with h | h
      · exact Or.inl h
      · obtain ⟨h1, h2⟩ := cross Z Y hZP hY hdYZ.symm h
        exact Or.inr ⟨by simp [cW, h1], h2⟩
    have g1 := bbound X hX
    have g2 := bbound Y hY
    have g3 := bbound Z hZP
    have v1 := cval X
    have v2 := cval Y
    have v3 := cval Z
    generalize cW X = a at *
    generalize cW Y = b at *
    generalize cW Z = c at *
    generalize bW X = d at *
    generalize bW Y = e at *
    generalize bW Z = g at *
    rcases v1 with ⟨i1, rfl⟩ | ⟨i1, rfl⟩ <;> rcases v2 with ⟨i2, rfl⟩ | ⟨i2, rfl⟩ <;>
      rcases v3 with ⟨i3, rfl⟩ | ⟨i3, rfl⟩ <;>
      first
      | omega
      | (rcases hit with h | h | h <;> contradiction)
  have hsum := sum_le_sum per
  have ec : ∑ X ∈ P, cW X = M2.card := by
    rw [hM2, card_filter]
  have e1 : ∑ p ∈ Om univ t, cW p.1 = K * M2.card := by rw [sum_fst hS, ec]
  have e2 : ∑ p ∈ Om univ t, cW p.2 = K * M2.card := by rw [sum_snd, e1]
  have e3 : ∑ p ∈ Om univ t, cW (univ \ (p.1 ∪ p.2)) = K * M2.card := by
    rw [sum_third hS, e2]
  set T := ∑ X ∈ P, bW X with hT
  have b1 : ∑ p ∈ Om univ t, bW p.1 = K * T := by rw [sum_fst hS]
  have b2 : ∑ p ∈ Om univ t, bW p.2 = K * T := by rw [sum_snd, b1]
  have b3 : ∑ p ∈ Om univ t, bW (univ \ (p.1 ∪ p.2)) = K * T := by rw [sum_third hS, b2]
  have hsplit : ∑ p ∈ Om univ t, (t * (cW p.1 + cW p.2 + cW (univ \ (p.1 ∪ p.2))) +
      (bW p.1 + bW p.2 + bW (univ \ (p.1 ∪ p.2)))) =
      t * (K * M2.card + K * M2.card + K * M2.card) + (K * T + K * T + K * T) := by
    simp only [sum_add_distrib, ← mul_sum]
    rw [e1, e2, e3, b1, b2, b3]
  rw [hsplit, sum_const, smul_eq_mul, card_Om hS] at hsum
  have hTlow : t * M1.card ≤ T := by
    have : T = ∑ A ∈ M1, (P.filter (fun X => A ⊆ X)).card := by
      rw [hT]
      simp only [bW, card_filter]
      exact sum_comm
    rw [this, mul_comm, ← smul_eq_mul, ← sum_const]
    apply sum_le_sum
    intro A hA
    obtain ⟨cA, _, _⟩ := memM1 A hA
    calc t ≤ (univ \ A).card := by
          rw [card_sdiff_of_subset (subset_univ _), hS]
          omega
      _ ≤ _ := by
          refine card_le_card_of_injOn (fun x => insert x A) ?_ ?_
          · intro x hx
            rw [mem_coe, mem_sdiff] at hx
            rw [mem_coe, mem_filter, mem_powersetCard]
            refine ⟨⟨subset_univ _, ?_⟩, subset_insert _ _⟩
            rw [card_insert_of_notMem hx.2]
            omega
          · intro x hx y hy hxy
            rw [mem_coe, mem_sdiff] at hx hy
            have : x ∈ insert y A := by
              have h' : x ∈ insert x A := mem_insert_self _ _
              simp only at hxy
              rwa [hxy] at h'
            rcases mem_insert.1 this with h | h
            · exact h
            · exact absurd h hx.2
  have htK : 0 < t * K := Nat.mul_pos (by omega) hKpos
  refine Nat.le_of_mul_le_mul_left ?_ htK
  calc t * K * (3 * (M1.card + M2.card))
      = t * (K * M2.card + K * M2.card + K * M2.card) + 3 * K * (t * M1.card) := by ring
    _ ≤ t * (K * M2.card + K * M2.card + K * M2.card) + 3 * K * T :=
        Nat.add_le_add_left (Nat.mul_le_mul_left _ hTlow) _
    _ = t * (K * M2.card + K * M2.card + K * M2.card) + (K * T + K * T + K * T) := by ring
    _ ≤ K * (3 * t).choose t * (2 * t) := hsum
    _ = t * K * (2 * (3 * t).choose t) := by ring


theorem top_ge {n : ℕ} {F : Finset (Finset (Fin n))} (t : ℕ) :
    (powersetCard t (univ : Finset (Fin n))).card ≤
      (F.filter (fun A => A.card = t)).card +
        ((powersetCard t (univ : Finset (Fin n))).filter (fun A => A ∉ F)).card := by
  rw [← card_filter_add_card_filter_not (s := powersetCard t (univ : Finset (Fin n)))
    (fun A => A ∈ F)]
  apply Nat.add_le_add_right
  apply card_le_card
  intro A hA
  rw [mem_filter, mem_powersetCard] at hA
  exact mem_filter.2 ⟨hA.2, hA.1.2⟩

theorem minimal {n : ℕ} (hn : 3 ≤ n) (B : Finset (Finset (Fin n)))
    (hB : ∀ A, A ∈ B ↔ bankP n A) (F : Finset (Finset (Fin n))) (hF : Hits F)
    (hsz : ∀ A ∈ F, A.card ≤ n/3) : B.card ≤ F.card := by
  have hlt := Nat.mod_lt n (by norm_num : 3 > 0)
  have hmod := Nat.div_add_mod n 3
  have htop := layer_top hn B hB
  set t := n/3 with ht
  have ht1 : 1 ≤ t := by omega
  rw [card_layers B t (bank_le B hB), card_layers F t hsz]
  have forced : ∀ s, s + 2 ≤ t + n % 3 →
      (B.filter (fun A => A.card = s)).card ≤ (F.filter (fun A => A.card = s)).card := by
    intro s hs
    apply card_le_card
    intro A hA
    rw [mem_filter] at hA ⊢
    exact ⟨force hF t hsz ((hB A).1 hA.1).1 (by omega), hA.2⟩
  have hP := top_ge (F := F) t
  rw [card_powersetCard, card_univ, Fintype.card_fin] at hP
  rcases (by omega : n%3 = 0 ∨ n%3 = 1 ∨ n%3 = 2) with r | r | r
  · rw [if_pos r] at htop
    obtain ⟨m, hm⟩ : ∃ m, t = m + 1 := ⟨t-1, by omega⟩
    rw [hm, sum_range_succ, sum_range_succ, sum_range_succ (fun s => (F.filter _).card),
      sum_range_succ (fun s => (F.filter _).card)]
    have hlow := sum_le_sum (s := range m) (fun s hs => forced s (by rw [mem_range] at hs; omega))
    have hK := kleitman hF t (by omega) ht1 hsz
    have hBm : (B.filter (fun A => A.card = m)).card ≤ (F.filter (fun A => A.card = m)).card +
        ((powersetCard (t-1) univ).filter (fun A : Finset (Fin n) => A.Nonempty ∧ A ∉ F)).card := by
      refine (card_le_card ?_).trans (card_union_le _ _)
      intro A hA
      rw [mem_filter] at hA
      rw [mem_union, mem_filter, mem_filter, mem_powersetCard]
      by_cases hAF : A ∈ F
      · exact Or.inl ⟨hAF, hA.2⟩
      · exact Or.inr ⟨⟨subset_univ _, by omega⟩, ((hB A).1 hA.1).1, hAF⟩
    have hid := Nat.choose_mul_succ_eq (3 * t - 1) t
    rw [show 3 * t - 1 + 1 = 3 * t by omega, show 3 * t - t = 2 * t by omega] at hid
    have hid2 : 3 * (3 * t - 1).choose t = 2 * (3 * t).choose t := by
      apply Nat.eq_of_mul_eq_mul_left (show 0 < t by omega)
      linarith
    have hpas := pascal n t (by omega) ht1
    rw [show n - 1 = 3 * t - 1 by omega] at hpas htop
    have hnc : n.choose t = (3 * t).choose t := congrArg (fun k : ℕ => k.choose t) (show n = 3 * t by omega)
    rw [show n = 3 * t by omega] at hpas
    rw [← hm]
    omega
  · rw [if_neg (by omega), if_pos r] at htop
    rw [sum_range_succ, sum_range_succ (fun s => (F.filter _).card)]
    have hlow := sum_le_sum (s := range t) (fun s hs => forced s (by rw [mem_range] at hs; omega))
    have hE := erdos_ko_rado (𝒜 := (powersetCard t (univ : Finset (Fin n))).filter
        (fun A => A ∉ F)) (r := t) ?_ ?_ (by omega)
    · have hpas := pascal n t (by omega) ht1
      omega
    · intro A hA A' hA' hd
      rw [mem_coe, mem_filter, mem_powersetCard] at hA hA'
      exact no_two hF t hsz hd (card_pos.1 (by omega)) (card_pos.1 (by omega)) hA.2 hA'.2
        (by omega)
    · intro A hA
      rw [mem_coe, mem_filter, mem_powersetCard] at hA
      exact hA.1.2
  · exact sum_le_sum (fun s hs => forced s (by rw [mem_range] at hs; omega))

end PEqualNP.Outside.L_meta_61207

theorem PEqualNP.Outside.L_meta_61207 :
letI : ∀ p : Prop, Decidable p := Classical.propDecidable
∀ n : Nat, 3 ≤ n →
  let V := Fin n
  let t := n / 3
  let r := n % 3
  let works := fun F : Finset (Finset V) => ∀ G : SimpleGraph V,
    G.Colorable 3 ↔ G.Colorable 2 ∨ ∃ A ∈ F,
      (∀ i ∈ A, ∀ j ∈ A, ¬ G.Adj i j) ∧ (G.induce ((↑A : Set V)ᶜ)).Colorable 2
  let hits := fun F : Finset (Finset V) => ∀ f : V → Fin 3, Function.Surjective f →
    ∃ a : Fin 3, (Finset.univ.filter (fun i : V => f i = a)) ∈ F
  let bank : Finset (Finset V) := Finset.univ.filter (fun A =>
    A.Nonempty ∧ (A.card < t ∨ (A.card = t ∧
      (r = 2 ∨ (r = 0 ∧ ∃ v ∈ A, v.val = 0) ∨ (r = 1 ∧ ∀ v ∈ A, v.val ≠ 0)))))
  let lower := ∑ s ∈ Finset.range t, if s = 0 then 0 else n.choose s
  let top := if r = 0 then (n-1).choose (t-1) else
    if r = 1 then (n-1).choose t else n.choose t
  (∀ F, works F ↔ hits F) ∧ works bank ∧ bank.card = lower + top ∧
    (∀ F, works F → (∀ A ∈ F, A.card ≤ t) → bank.card ≤ F.card) ∧
    (∀ F, works F → (3*t).choose t ≤ 3 * F.card) := by
  intro n hn V t r works hits bank lower top
  have hB : ∀ A : Finset (Fin n), A ∈ bank ↔ L_meta_61207.bankP n A := by
    intro A
    simp only [bank, Finset.mem_filter, Finset.mem_univ, true_and, L_meta_61207.bankP, t, r]
    exact Iff.rfl
  have hconv : ∀ F : Finset (Finset (Fin n)), hits F ↔ L_meta_61207.Hits F := by
    intro F
    constructor
    · intro h f hf
      obtain ⟨a, ha⟩ := h f hf
      exact ⟨a, _, ha, fun v => by simp⟩
    · intro h f hf
      obtain ⟨a, A, hA, hAa⟩ := h f hf
      refine ⟨a, ?_⟩
      convert hA using 1
      ext v
      simp [hAa]
  have hwh : ∀ F : Finset (Finset (Fin n)), works F ↔ L_meta_61207.Hits F := by
    intro F
    constructor
    · intro h
      exact L_meta_61207.hits_of_works F (fun G hG => (h G).1 hG)
    · intro h G
      exact L_meta_61207.works_of_hits F h G
  refine ⟨fun F => (hwh F).trans (hconv F).symm, ?_, ?_, ?_, ?_⟩
  · exact (hwh _).2 (L_meta_61207.bank_hits hn _ hB)
  · convert L_meta_61207.bank_card hn _ hB using 2
    · simp only [lower, t]
      apply Finset.sum_congr rfl
      intro s _
      split_ifs <;> simp_all
    · simp only [top, t, r]
  · intro F hF hsz
    exact L_meta_61207.minimal hn _ hB F ((hwh F).1 hF) hsz
  · intro F hF
    exact L_meta_61207.part_e hn F ((hwh F).1 hF)
