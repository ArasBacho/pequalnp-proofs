import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_3321

abbrev legal {n : Nat} (L : Fin n → Finset (Fin 3)) (b : Fin 3 → Nat) (f : Fin n → Fin 3) : Prop :=
  (∀ x, f x ∈ L x) ∧ ∀ i : Fin 3, ((Finset.univ : Finset (Fin n)).filter (fun x => f x = i)).card = b i

abbrev tight {n : Nat} (L : Fin n → Finset (Fin 3)) (b : Fin 3 → Nat) (D : Finset (Fin 3)) : Prop :=
  ((Finset.univ : Finset (Fin n)).filter (fun x => L x ⊆ D)).card = D.sum b

abbrev active {n : Nat} (L : Fin n → Finset (Fin 3)) (b : Fin 3 → Nat) : Finset (Fin n) :=
  (Finset.univ : Finset (Fin n)).filter (fun x => (L x).card = 2 ∧
    ∀ D ∈ (Finset.univ : Finset (Fin 3)).powerset, tight L b D → L x ⊆ D ∨ Disjoint (L x) D)

abbrev sites {n : Nat} (L : Fin n → Finset (Fin 3)) (b : Fin 3 → Nat) (i : Fin 3) : Finset (Fin n) :=
  (active L b).filter (fun x => i ∉ L x)

abbrev top {n : Nat} (L : Fin n → Finset (Fin 3)) (b : Fin 3 → Nat) (w : Fin n → Nat) (i : Fin 3) : Nat :=
  (sites L b i).sup w

abbrev sep {n : Nat} (L : Fin n → Finset (Fin 3)) (b : Fin 3 → Nat) (d : Nat) (S : Finset (Fin n)) : Prop :=
  ∀ f g : Fin n → Fin 3, legal L b f → legal L b g → f ≠ g →
      d < (S.filter (fun x => f x ≠ g x)).card

abbrev single {n : Nat} (L : Fin n → Finset (Fin 3)) (b : Fin 3 → Nat) : Finset (Fin 3) :=
  (Finset.univ : Finset (Fin 3)).filter (fun i => (sites L b i).card = 1)

abbrev triangle {n : Nat} (L : Fin n → Finset (Fin 3)) (b : Fin 3 → Nat) : Prop :=
  ∀ i : Fin 3, (sites L b i).Nonempty

theorem pairEq : ∀ T : Finset (Fin 3), T.card ≤ 2 → ∀ a c : Fin 3, a ∈ T → c ∈ T → a ≠ c → T = {a, c} := by decide
theorem third : ∀ c c' : Fin 3, c ≠ c' → ∃ e, e ≠ c ∧ e ≠ c' := by decide
theorem cover3 : ∀ c c' e : Fin 3, c ≠ c' → c ≠ e → c' ≠ e → ∀ t : Fin 3, t = c ∨ t = c' ∨ t = e := by decide
theorem typU : ∀ T : Finset (Fin 3), T.card = 2 → ∀ i j : Fin 3, i ∉ T → j ∉ T → i = j := by decide
theorem typE : ∀ T : Finset (Fin 3), T.card = 2 → ∃ i, i ∉ T := by decide
theorem typL : ∀ T T' : Finset (Fin 3), T.card = 2 → T'.card = 2 → ∀ i, i ∉ T → i ∉ T' → T = T' := by decide
theorem typF : ∀ T : Finset (Fin 3), T.card = 2 → ∀ i : Fin 3,
   ((if (0:Fin 3) ∉ T then (0:Fin 3) else if (1:Fin 3) ∉ T then 1 else 2) = i ↔ i ∉ T) := by decide
theorem t0 : ∀ T : Finset (Fin 3), T.card = 2 → (0:Fin 3) ∉ T → T = {1,2} := by decide
theorem t1 : ∀ T : Finset (Fin 3), T.card = 2 → (1:Fin 3) ∉ T → T = {0,2} := by decide
theorem t2 : ∀ T : Finset (Fin 3), T.card = 2 → (2:Fin 3) ∉ T → T = {0,1} := by decide

variable {n : Nat} {L : Fin n → Finset (Fin 3)} {b : Fin 3 → Nat}

theorem card_mem (f : Fin n → Fin 3) (hf : legal L b f) (D : Finset (Fin 3)) :
    ((Finset.univ : Finset (Fin n)).filter (fun x => f x ∈ D)).card = D.sum b := by
  rw [Finset.card_eq_sum_card_fiberwise (f := f) (t := D)]
  · apply Finset.sum_congr rfl
    intro i hi
    rw [← hf.2 i]
    congr 1
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · exact fun h => h.2
    · intro h; exact ⟨h ▸ hi, h⟩
  · intro x hx
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq] at hx
    exact hx

theorem tight_of (f : Fin n → Fin 3) (hf : legal L b f) (D : Finset (Fin 3))
    (h : ∀ y, f y ∈ D → L y ⊆ D) : tight L b D := by
  show (Finset.univ.filter (fun x => L x ⊆ D)).card = D.sum b
  rw [← card_mem f hf D]
  congr 1
  ext y
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨fun hy => hy (hf.1 y), h y⟩

theorem sub_of_tight (f : Fin n → Fin 3) (hf : legal L b f) (D : Finset (Fin 3))
    (hD : tight L b D) (x : Fin n) (hx : f x ∈ D) : L x ⊆ D := by
  have hsub : (Finset.univ.filter (fun y => L y ⊆ D)) ⊆ (Finset.univ.filter (fun y => f y ∈ D)) := by
    intro y hy
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
    exact hy (hf.1 y)
  have heq := Finset.eq_of_subset_of_card_le hsub (by
    rw [card_mem f hf D]; exact le_of_eq hD.symm)
  have : x ∈ Finset.univ.filter (fun y => L y ⊆ D) := by
    rw [heq]; simp [hx]
  simpa using this

theorem forced (hL : ∀ x, (L x).card ≤ 2) (f g : Fin n → Fin 3) (hf : legal L b f) (hg : legal L b g)
    (x : Fin n) (hne : f x ≠ g x) : x ∈ active L b := by
  by_contra hx
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_and, not_forall] at hx
  by_cases h2 : (L x).card = 2
  · obtain ⟨D, -, hD, hD2⟩ := hx h2
    push_neg at hD2
    obtain ⟨hns, hnd⟩ := hD2
    have hf' : f x ∉ D := fun h => hns (sub_of_tight f hf D hD x h)
    have hg' : g x ∉ D := fun h => hns (sub_of_tight g hg D hD x h)
    obtain ⟨c, hcL, hcD⟩ := Finset.not_disjoint_iff.1 hnd
    have hT := pairEq (L x) (hL x) (f x) (g x) (hf.1 x) (hg.1 x) hne
    rw [hT] at hcL
    simp only [Finset.mem_insert, Finset.mem_singleton] at hcL
    rcases hcL with h | h
    · exact hf' (h ▸ hcD)
    · exact hg' (h ▸ hcD)
  · have h1 : (L x).card ≤ 1 := by have := hL x; omega
    exact hne (Finset.card_le_one.1 h1 _ (hf.1 x) _ (hg.1 x))

theorem legal_comp (f : Fin n → Fin 3) (hf : legal L b f) (σ : Equiv.Perm (Fin n))
    (hm : ∀ y, f (σ y) ∈ L y) : legal L b (fun y => f (σ y)) := by
  refine ⟨hm, fun i => ?_⟩
  rw [← hf.2 i]
  exact Finset.card_equiv σ (by intro x; simp)

theorem swp2 (f : Fin n → Fin 3) (hf : legal L b f) (p q : Fin n) (hpq : p ≠ q)
    (h1 : f q ∈ L p) (h2 : f p ∈ L q) :
    ∃ g, legal L b g ∧ g p = f q ∧ g q = f p ∧ ∀ a, a ≠ p → a ≠ q → g a = f a := by
  refine ⟨fun y => f (Equiv.swap p q y), legal_comp f hf _ ?_, by simp, by simp, ?_⟩
  · intro y
    by_cases hy : y = p
    · subst hy; simpa using h1
    by_cases hy' : y = q
    · subst hy'; simpa using h2
    rw [Equiv.swap_apply_of_ne_of_ne hy hy']; exact hf.1 y
  · intro a ha hb
    simp only
    rw [Equiv.swap_apply_of_ne_of_ne ha hb]

theorem cyc3 (f : Fin n → Fin 3) (hf : legal L b f) (p q r : Fin n) (hpq : p ≠ q) (hpr : p ≠ r)
    (hqr : q ≠ r) (h1 : f q ∈ L p) (h2 : f r ∈ L q) (h3 : f p ∈ L r) :
    ∃ g, legal L b g ∧ g p = f q ∧ g q = f r ∧ g r = f p ∧
      ∀ a, a ≠ p → a ≠ q → a ≠ r → g a = f a := by
  have ep : ((Equiv.swap p q).trans (Equiv.swap p r)) p = q := by
    rw [Equiv.trans_apply, Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne (Ne.symm hpq) hqr]
  have eq : ((Equiv.swap p q).trans (Equiv.swap p r)) q = r := by
    rw [Equiv.trans_apply, Equiv.swap_apply_right, Equiv.swap_apply_left]
  have er : ((Equiv.swap p q).trans (Equiv.swap p r)) r = p := by
    rw [Equiv.trans_apply, Equiv.swap_apply_of_ne_of_ne (Ne.symm hpr) (Ne.symm hqr),
      Equiv.swap_apply_right]
  have ea : ∀ a, a ≠ p → a ≠ q → a ≠ r → ((Equiv.swap p q).trans (Equiv.swap p r)) a = a := by
    intro a h1 h2 h3
    rw [Equiv.trans_apply, Equiv.swap_apply_of_ne_of_ne h1 h2, Equiv.swap_apply_of_ne_of_ne h1 h3]
  refine ⟨fun y => f (((Equiv.swap p q).trans (Equiv.swap p r)) y), legal_comp f hf _ ?_,
    by simp only [ep], by simp only [eq], by simp only [er], ?_⟩
  · intro y
    by_cases hy : y = p
    · subst hy; rw [ep]; exact h1
    by_cases hy' : y = q
    · subst hy'; rw [eq]; exact h2
    by_cases hy'' : y = r
    · subst hy''; rw [er]; exact h3
    rw [ea y hy hy' hy'']; exact hf.1 y
  · intro a ha hb hc
    simp only
    rw [ea a ha hb hc]

theorem flip (hL : ∀ x, (L x).card ≤ 2) (f : Fin n → Fin 3) (hf : legal L b f) (x : Fin n)
    (hx : x ∈ active L b) (c c' e : Fin 3) (hcc : c ≠ c') (hce : c ≠ e) (hc'e : c' ≠ e)
    (hLx : L x = {c, c'}) (hfx : f x = c) :
    (∃ z, z ≠ x ∧ L z = {c, c'} ∧ f z = c') ∨
      (∃ u v, L u = {c', e} ∧ f u = c' ∧ L v = {c, e} ∧ f v = e) := by
  have hthird := cover3 c c' e hcc hce hc'e
  have hxa := (Finset.mem_filter.1 hx).2.2
  have hcx : c ∈ L x := by rw [hLx]; simp
  have hc'x : c' ∈ L x := by rw [hLx]; simp
  by_contra hcon
  push_neg at hcon
  obtain ⟨hz, huv⟩ := hcon
  by_cases hu : ∃ u, L u = {c', e} ∧ f u = c'
  · obtain ⟨u, hLu, hfu⟩ := hu
    have ht : tight L b {c', e} := by
      apply tight_of f hf
      intro y hy t ht
      by_contra htn
      have htc : t = c := by
        rcases hthird t with h | h | h
        · exact h
        · exact absurd (by simp [h]) htn
        · exact absurd (by simp [h]) htn
      rw [htc] at ht
      have hy' : f y = c' ∨ f y = e := by simpa using hy
      rcases hy' with h | h
      · have hLy : L y = {c, c'} := pairEq (L y) (hL y) c c' ht (h ▸ hf.1 y) hcc
        have hyx : y ≠ x := by rintro rfl; rw [hfx] at h; exact hcc h
        exact hz y hyx hLy h
      · have hLy : L y = {c, e} := pairEq _ (hL y) c e ht (h ▸ hf.1 y) hce
        exact huv u y hLu hfu hLy h
    rcases hxa {c', e} (Finset.mem_powerset.2 (Finset.subset_univ _)) ht with h | h
    · have := h hcx
      simp only [Finset.mem_insert, Finset.mem_singleton] at this
      rcases this with h1 | h1
      · exact hcc h1
      · exact hce h1
    · exact Finset.disjoint_left.1 h hc'x (by simp)
  · push_neg at hu
    have ht : tight L b {c'} := by
      apply tight_of f hf
      intro y hy t ht
      have hy' : f y = c' := by simpa using hy
      by_contra htn
      have htn' : t ≠ c' := by simpa using htn
      rcases hthird t with h | h | h
      · rw [h] at ht
        have hLy : L y = {c, c'} := pairEq _ (hL y) c c' ht (hy' ▸ hf.1 y) hcc
        have hyx : y ≠ x := by rintro rfl; rw [hfx] at hy'; exact hcc hy'
        exact hz y hyx hLy hy'
      · exact htn' h
      · rw [h] at ht
        have hLy : L y = {c', e} := pairEq _ (hL y) c' e (hy' ▸ hf.1 y) ht hc'e
        exact hu y hLy hy'
    rcases hxa {c'} (Finset.mem_powerset.2 (Finset.subset_univ _)) ht with h | h
    · have := h hcx
      simp only [Finset.mem_singleton] at this
      exact hcc this
    · exact Finset.disjoint_left.1 h hc'x (by simp)

theorem flipKeep (hL : ∀ x, (L x).card ≤ 2) (f : Fin n → Fin 3) (hf : legal L b f) (x : Fin n)
    (hx : x ∈ active L b) (c c' e : Fin 3) (hcc : c ≠ c') (hce : c ≠ e) (hc'e : c' ≠ e)
    (hLx : L x = {c, c'}) (hfx : f x = c) (p q : Fin n) (hpx : p ≠ x) (hqx : q ≠ x)
    (hp1 : L p = {c, c'} → f p ≠ c') (hp2 : L p = {c', e} → f p ≠ c') (hp3 : L p = {c, e} → f p ≠ e)
    (hq1 : L q = {c, c'} → f q ≠ c') (hq2 : L q = {c', e} → f q ≠ c') (hq3 : L q = {c, e} → f q ≠ e) :
    ∃ g, legal L b g ∧ g x = c' ∧ g p = f p ∧ g q = f q := by
  have hcx : c ∈ L x := by rw [hLx]; simp
  have hc'x : c' ∈ L x := by rw [hLx]; simp
  rcases flip hL f hf x hx c c' e hcc hce hc'e hLx hfx with ⟨z, hzx, hLz, hfz⟩ |
    ⟨u, v, hLu, hfu, hLv, hfv⟩
  · obtain ⟨g, hg, hgx, -, hga⟩ := swp2 f hf x z (Ne.symm hzx) (by rw [hfz]; exact hc'x)
      (by rw [hfx, hLz]; simp)
    refine ⟨g, hg, hgx.trans hfz, hga p hpx ?_, hga q hqx ?_⟩
    · rintro rfl; exact hp1 hLz hfz
    · rintro rfl; exact hq1 hLz hfz
  · have hxu : x ≠ u := by
      rintro rfl
      rw [hLu] at hcx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hcx
      rcases hcx with h | h
      · exact hcc h
      · exact hce h
    have hxv : x ≠ v := by
      rintro rfl
      rw [hLv] at hc'x
      simp only [Finset.mem_insert, Finset.mem_singleton] at hc'x
      rcases hc'x with h | h
      · exact hcc h.symm
      · exact hc'e h
    have huv : u ≠ v := by
      rintro rfl; rw [hfu] at hfv; exact hc'e hfv
    obtain ⟨g, hg, hgx, -, -, hga⟩ := cyc3 f hf x u v hxu hxv huv (by rw [hfu]; exact hc'x)
      (by rw [hfv, hLu]; simp) (by rw [hfx, hLv]; simp)
    refine ⟨g, hg, hgx.trans hfu, hga p hpx ?_ ?_, hga q hqx ?_ ?_⟩
    · rintro rfl; exact hp2 hLu hfu
    · rintro rfl; exact hp3 hLv hfv
    · rintro rfl; exact hq2 hLu hfu
    · rintro rfl; exact hq3 hLv hfv

theorem pair_ex (hL : ∀ x, (L x).card ≤ 2) (hex : ∃ f, legal L b f) (x y : Fin n) (hxy : x ≠ y)
    (hx : x ∈ active L b) (hLxy : L x = L y) :
    ∃ f g, legal L b f ∧ legal L b g ∧ f ≠ g ∧ ∀ z, f z ≠ g z → z = x ∨ z = y := by
  obtain ⟨f0, hf0⟩ := hex
  have step : ∃ f, legal L b f ∧ f x ≠ f y := by
    by_cases h : f0 x = f0 y
    · have hc2 : (L x).card = 2 := (Finset.mem_filter.1 hx).2.1
      obtain ⟨c', hc'L, hc'ne⟩ := Finset.exists_mem_ne (by omega : 1 < (L x).card) (f0 x)
      have hLx : L x = {f0 x, c'} := pairEq _ (hL x) _ _ (hf0.1 x) hc'L (Ne.symm hc'ne)
      obtain ⟨e, he1, he2⟩ := third (f0 x) c' (Ne.symm hc'ne)
      have hyc : f0 y ≠ c' := by rw [← h]; exact Ne.symm hc'ne
      have hye : f0 y ≠ e := by rw [← h]; exact Ne.symm he1
      obtain ⟨g, hg, hgx, hgy, -⟩ := flipKeep hL f0 hf0 x hx (f0 x) c' e (Ne.symm hc'ne)
        (Ne.symm he1) (Ne.symm he2) hLx rfl y y (Ne.symm hxy) (Ne.symm hxy)
        (fun _ => hyc) (fun _ => hyc) (fun _ => hye) (fun _ => hyc) (fun _ => hyc) (fun _ => hye)
      refine ⟨g, hg, ?_⟩
      rw [hgx, hgy, ← h]; exact hc'ne
    · exact ⟨f0, hf0, h⟩
  obtain ⟨f, hf, hne⟩ := step
  obtain ⟨g, hg, hgx, -, hga⟩ := swp2 f hf x y hxy (by rw [hLxy]; exact hf.1 y)
    (by rw [← hLxy]; exact hf.1 x)
  refine ⟨f, g, hf, hg, ?_, ?_⟩
  · intro hfg; rw [← hfg] at hgx; exact hne hgx
  · intro z hz
    by_contra hc
    push_neg at hc
    exact hz (hga z hc.1 hc.2).symm

theorem cyc_pair (f : Fin n → Fin 3) (hf : legal L b f) (p q r : Fin n) (hpq : p ≠ q) (hpr : p ≠ r)
    (hqr : q ≠ r) (h1 : f q ∈ L p) (h2 : f r ∈ L q) (h3 : f p ∈ L r) (hne : f q ≠ f p) :
    ∃ f g, legal L b f ∧ legal L b g ∧ f ≠ g ∧ ∀ z, f z ≠ g z → z = p ∨ z = q ∨ z = r := by
  obtain ⟨g, hg, hgp, -, -, hga⟩ := cyc3 f hf p q r hpq hpr hqr h1 h2 h3
  refine ⟨f, g, hf, hg, ?_, ?_⟩
  · intro hfg; rw [← hfg] at hgp; exact hne hgp.symm
  · intro z hz
    by_contra hc
    push_neg at hc
    exact hz (hga z hc.1 hc.2.1 hc.2.2).symm

theorem tri_ex (hL : ∀ x, (L x).card ≤ 2) (hex : ∃ f, legal L b f) (x0 x1 x2 : Fin n)
    (h0 : x0 ∈ active L b) (h1 : x1 ∈ active L b) (h2 : x2 ∈ active L b)
    (hL0 : L x0 = {1, 2}) (hL1 : L x1 = {0, 2}) (hL2 : L x2 = {0, 1}) :
    ∃ f g, legal L b f ∧ legal L b g ∧ f ≠ g ∧ ∀ z, f z ≠ g z → z = x0 ∨ z = x1 ∨ z = x2 := by
  have d01 : x0 ≠ x1 := by intro h; rw [h, hL1] at hL0; exact absurd hL0 (by decide)
  have d02 : x0 ≠ x2 := by intro h; rw [h, hL2] at hL0; exact absurd hL0 (by decide)
  have d12 : x1 ≠ x2 := by intro h; rw [h, hL2] at hL1; exact absurd hL1 (by decide)
  have good : ∃ f, legal L b f ∧ ((f x0 = 1 ∧ f x1 = 2 ∧ f x2 = 0) ∨ (f x0 = 2 ∧ f x1 = 0 ∧ f x2 = 1)) := by
    obtain ⟨f0, hf0⟩ := hex
    have a0 : f0 x0 = 1 ∨ f0 x0 = 2 := by have := hf0.1 x0; rw [hL0] at this; simpa using this
    have a1 : f0 x1 = 0 ∨ f0 x1 = 2 := by have := hf0.1 x1; rw [hL1] at this; simpa using this
    have a2 : f0 x2 = 0 ∨ f0 x2 = 1 := by have := hf0.1 x2; rw [hL2] at this; simpa using this
    rcases a0 with a0 | a0 <;> rcases a1 with a1 | a1 <;> rcases a2 with a2 | a2
    ·
      obtain ⟨g, hg, hgx, hgp, hgq⟩ := flipKeep hL f0 hf0 x1 h1 0 2 1 (by decide) (by decide)
        (by decide) hL1 a1 x0 x2 d01 (Ne.symm d12)
        (by rw [hL0, a0]; decide) (by rw [hL0, a0]; decide) (by rw [hL0, a0]; decide)
        (by rw [hL2, a2]; decide) (by rw [hL2, a2]; decide) (by rw [hL2, a2]; decide)
      exact ⟨g, hg, Or.inl ⟨hgp.trans a0, hgx, hgq.trans a2⟩⟩
    ·
      obtain ⟨g, hg, hgx, hgp, hgq⟩ := flipKeep hL f0 hf0 x0 h0 1 2 0 (by decide) (by decide)
        (by decide) hL0 a0 x1 x2 (Ne.symm d01) (Ne.symm d02)
        (by rw [hL1, a1]; decide) (by rw [hL1, a1]; decide) (by rw [hL1, a1]; decide)
        (by rw [hL2, a2]; decide) (by rw [hL2, a2]; decide) (by rw [hL2, a2]; decide)
      exact ⟨g, hg, Or.inr ⟨hgx, hgp.trans a1, hgq.trans a2⟩⟩
    · exact ⟨f0, hf0, Or.inl ⟨a0, a1, a2⟩⟩
    ·
      obtain ⟨g, hg, hgx, hgp, hgq⟩ := flipKeep hL f0 hf0 x2 h2 1 0 2 (by decide) (by decide)
        (by decide) (by rw [hL2]; decide) a2 x0 x1 d02 d12
        (by rw [hL0, a0]; decide) (by rw [hL0, a0]; decide) (by rw [hL0, a0]; decide)
        (by rw [hL1, a1]; decide) (by rw [hL1, a1]; decide) (by rw [hL1, a1]; decide)
      exact ⟨g, hg, Or.inl ⟨hgp.trans a0, hgq.trans a1, hgx⟩⟩
    ·
      obtain ⟨g, hg, hgx, hgp, hgq⟩ := flipKeep hL f0 hf0 x2 h2 0 1 2 (by decide) (by decide)
        (by decide) hL2 a2 x0 x1 d02 d12
        (by rw [hL0, a0]; decide) (by rw [hL0, a0]; decide) (by rw [hL0, a0]; decide)
        (by rw [hL1, a1]; decide) (by rw [hL1, a1]; decide) (by rw [hL1, a1]; decide)
      exact ⟨g, hg, Or.inr ⟨hgp.trans a0, hgq.trans a1, hgx⟩⟩
    · exact ⟨f0, hf0, Or.inr ⟨a0, a1, a2⟩⟩
    ·
      obtain ⟨g, hg, hgx, hgp, hgq⟩ := flipKeep hL f0 hf0 x0 h0 2 1 0 (by decide) (by decide)
        (by decide) (by rw [hL0]; decide) a0 x1 x2 (Ne.symm d01) (Ne.symm d02)
        (by rw [hL1, a1]; decide) (by rw [hL1, a1]; decide) (by rw [hL1, a1]; decide)
        (by rw [hL2, a2]; decide) (by rw [hL2, a2]; decide) (by rw [hL2, a2]; decide)
      exact ⟨g, hg, Or.inl ⟨hgx, hgp.trans a1, hgq.trans a2⟩⟩
    ·
      obtain ⟨g, hg, hgx, hgp, hgq⟩ := flipKeep hL f0 hf0 x1 h1 2 0 1 (by decide) (by decide)
        (by decide) (by rw [hL1]; decide) a1 x0 x2 d01 (Ne.symm d12)
        (by rw [hL0, a0]; decide) (by rw [hL0, a0]; decide) (by rw [hL0, a0]; decide)
        (by rw [hL2, a2]; decide) (by rw [hL2, a2]; decide) (by rw [hL2, a2]; decide)
      exact ⟨g, hg, Or.inr ⟨hgp.trans a0, hgx, hgq.trans a2⟩⟩
  obtain ⟨f, hf, hgood⟩ := good
  rcases hgood with ⟨a0, a1, a2⟩ | ⟨a0, a1, a2⟩
  · exact cyc_pair f hf x0 x1 x2 d01 d02 d12 (by rw [a1, hL0]; decide) (by rw [a2, hL1]; decide)
      (by rw [a0, hL2]; decide) (by rw [a0, a1]; decide)
  · obtain ⟨f', g', hf', hg', hne', hd'⟩ := cyc_pair f hf x0 x2 x1 d02 d01 (Ne.symm d12)
      (by rw [a2, hL0]; decide) (by rw [a1, hL2]; decide) (by rw [a0, hL1]; decide)
      (by rw [a0, a2]; decide)
    refine ⟨f', g', hf', hg', hne', fun z hz => ?_⟩
    rcases hd' z hz with h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inr h)
    · exact Or.inr (Or.inl h)

theorem bal (hL : ∀ x, (L x).card ≤ 2) (f g : Fin n → Fin 3) (hf : legal L b f) (hg : legal L b g)
    (T : Finset (Fin n)) (hT : T.card ≤ 2) (hinj : ∀ x ∈ T, ∀ y ∈ T, L x = L y → x = y)
    (hE : ∀ z, f z ≠ g z → z ∈ T) : f = g := by
  have hcount : ∀ c, (T.filter (fun z => f z = c)).card = (T.filter (fun z => g z = c)).card := by
    intro c
    have e1 := Finset.card_filter_add_card_filter_not
      (s := Finset.univ.filter (fun z => f z = c)) (fun z => z ∈ T)
    have e2 := Finset.card_filter_add_card_filter_not
      (s := Finset.univ.filter (fun z => g z = c)) (fun z => z ∈ T)
    rw [hf.2 c] at e1
    rw [hg.2 c] at e2
    have a1 : (Finset.univ.filter (fun z => f z = c)).filter (fun z => z ∈ T) =
        T.filter (fun z => f z = c) := by
      ext z; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; tauto
    have a2 : (Finset.univ.filter (fun z => g z = c)).filter (fun z => z ∈ T) =
        T.filter (fun z => g z = c) := by
      ext z; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; tauto
    have a3 : (Finset.univ.filter (fun z => f z = c)).filter (fun z => ¬ z ∈ T) =
        (Finset.univ.filter (fun z => g z = c)).filter (fun z => ¬ z ∈ T) := by
      ext z
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨h1, h2⟩
        have : f z = g z := by by_contra h; exact h2 (hE z h)
        exact ⟨this ▸ h1, h2⟩
      · rintro ⟨h1, h2⟩
        have : f z = g z := by by_contra h; exact h2 (hE z h)
        exact ⟨this ▸ h1, h2⟩
    rw [a1, a3] at e1
    rw [a2] at e2
    omega
  by_contra hfg
  obtain ⟨x, hx⟩ := Function.ne_iff.1 hfg
  have hxT := hE x hx
  have hpos : 0 < (T.filter (fun z => g z = f x)).card := by
    rw [← hcount]
    exact Finset.card_pos.2 ⟨x, by simp [hxT]⟩
  obtain ⟨y, hy⟩ := Finset.card_pos.1 hpos
  simp only [Finset.mem_filter] at hy
  have hyx : y ≠ x := by rintro rfl; exact hx hy.2.symm
  have hTe : T = {x, y} := by
    have hsub : ({x, y} : Finset (Fin n)) ⊆ T := by
      intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl
      · exact hxT
      · exact hy.1
    exact (Finset.eq_of_subset_of_card_le hsub (by rw [Finset.card_pair (Ne.symm hyx)]; exact hT)).symm
  have hpos2 : 0 < (T.filter (fun z => f z = g x)).card := by
    rw [hcount]
    exact Finset.card_pos.2 ⟨x, by simp [hxT]⟩
  obtain ⟨z, hz⟩ := Finset.card_pos.1 hpos2
  simp only [Finset.mem_filter] at hz
  have hzT := hz.1
  rw [hTe] at hzT
  simp only [Finset.mem_insert, Finset.mem_singleton] at hzT
  have hfy : f y = g x := by
    rcases hzT with rfl | rfl
    · exact absurd hz.2 hx
    · exact hz.2
  have hLx : L x = {f x, g x} := pairEq _ (hL x) _ _ (hf.1 x) (hg.1 x) hx
  have hLy : L y = {f x, g x} := pairEq _ (hL y) _ _ (hy.2 ▸ hg.1 y) (hfy ▸ hf.1 y) hx
  exact hyx (hinj y hy.1 x hxT (hLy.trans hLx.symm))

theorem sum_types (R : Finset (Fin n)) (hR : R ⊆ active L b) (w : Fin n → Nat) :
    R.sum w = ∑ i : Fin 3, (R.filter (fun x => i ∉ L x)).sum w := by
  rw [← Finset.sum_fiberwise R
    (fun x => if (0:Fin 3) ∉ L x then (0:Fin 3) else if (1:Fin 3) ∉ L x then 1 else 2) w]
  apply Finset.sum_congr rfl
  intro i _
  congr 1
  apply Finset.filter_congr
  intro x hx
  exact typF (L x) ((Finset.mem_filter.1 (hR hx)).2.1) i

theorem card_types (R : Finset (Fin n)) (hR : R ⊆ active L b) :
    R.card = ∑ i : Fin 3, (R.filter (fun x => i ∉ L x)).card := by
  have := sum_types R hR (fun _ => 1)
  simpa using this

theorem sum_le_sup (A B : Finset (Fin n)) (w : Fin n → Nat) (hAB : A ⊆ B) (hA : A.card ≤ 1) :
    A.sum w ≤ B.sup w := by
  rcases Finset.eq_empty_or_nonempty A with h | ⟨a, ha⟩
  · simp [h]
  · have : A = {a} := Finset.eq_singleton_iff_unique_mem.2
      ⟨ha, fun y hy => Finset.card_le_one.1 hA y hy a ha⟩
    rw [this, Finset.sum_singleton]
    exact Finset.le_sup (hAB ha)

theorem inj_of (R : Finset (Fin n)) (hR : R ⊆ active L b)
    (hper : ∀ i : Fin 3, (R.filter (fun x => i ∉ L x)).card ≤ 1) :
    ∀ x ∈ R, ∀ y ∈ R, L x = L y → x = y := by
  intro x hx y hy hxy
  obtain ⟨i, hi⟩ := typE (L x) ((Finset.mem_filter.1 (hR hx)).2.1)
  have hi' : i ∉ L y := by rw [← hxy]; exact hi
  exact Finset.card_le_one.1 (hper i) x (Finset.mem_filter.2 ⟨hx, hi⟩) y (Finset.mem_filter.2 ⟨hy, hi'⟩)

theorem card_le_two_of (T : Finset (Fin n)) (hTA : T ⊆ active L b)
    (hper : ∀ i : Fin 3, (T.filter (fun x => i ∉ L x)).card ≤ 1) (k : Fin 3)
    (hk : ¬ (sites L b k).Nonempty) : T.card ≤ 2 := by
  have hTk : (T.filter (fun x => k ∉ L x)).card = 0 := by
    rw [Finset.card_eq_zero]
    apply Finset.eq_empty_of_forall_notMem
    intro x hx
    simp only [Finset.mem_filter] at hx
    exact hk ⟨x, Finset.mem_filter.2 ⟨hTA hx.1, hx.2⟩⟩
  have hTc := card_types T hTA
  rw [Fin.sum_univ_three] at hTc
  have h0 := hper 0
  have h1 := hper 1
  have h2 := hper 2
  rcases (by decide : ∀ k : Fin 3, k = 0 ∨ k = 1 ∨ k = 2) k with rfl | rfl | rfl <;> omega

theorem sepLB (d : Nat) (S : Finset (Fin n)) (hS : sep L b d S) (P : Fin n → Prop) [DecidablePred P]
    (h : ∃ f g, legal L b f ∧ legal L b g ∧ f ≠ g ∧ ∀ z, f z ≠ g z → P z) :
    d < (S.filter P).card := by
  obtain ⟨f, g, hf, hg, hne, hd⟩ := h
  exact lt_of_lt_of_le (hS f g hf hg hne) (Finset.card_le_card (fun z hz => by
    simp only [Finset.mem_filter] at hz ⊢; exact ⟨hz.1, hd z hz.2⟩))

theorem mono3 {x0 x1 x2 x y z : Fin n}
    (h : ∃ f g, legal L b f ∧ legal L b g ∧ f ≠ g ∧ ∀ t, f t ≠ g t → t = x0 ∨ t = x1 ∨ t = x2)
    (hp : ∀ t, t = x0 ∨ t = x1 ∨ t = x2 → t = x ∨ t = y ∨ t = z) :
    ∃ f g, legal L b f ∧ legal L b g ∧ f ≠ g ∧ ∀ t, f t ≠ g t → t = x ∨ t = y ∨ t = z := by
  obtain ⟨f, g, hf, hg, hne, hd⟩ := h
  exact ⟨f, g, hf, hg, hne, fun t ht => hp t (hd t ht)⟩

theorem tri_ex' (hL : ∀ x, (L x).card ≤ 2) (hex : ∃ f, legal L b f) (x y z : Fin n)
    (hx : x ∈ active L b) (hy : y ∈ active L b) (hz : z ∈ active L b) (i j k : Fin 3)
    (hi : i ∉ L x) (hj : j ∉ L y) (hk : k ∉ L z) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    ∃ f g, legal L b f ∧ legal L b g ∧ f ≠ g ∧ ∀ t, f t ≠ g t → t = x ∨ t = y ∨ t = z := by
  have c2 : ∀ u ∈ active L b, (L u).card = 2 := fun u hu => (Finset.mem_filter.1 hu).2.1
  rcases (by decide : ∀ k : Fin 3, k = 0 ∨ k = 1 ∨ k = 2) i with rfl | rfl | rfl <;>
  rcases (by decide : ∀ k : Fin 3, k = 0 ∨ k = 1 ∨ k = 2) j with rfl | rfl | rfl <;>
  rcases (by decide : ∀ k : Fin 3, k = 0 ∨ k = 1 ∨ k = 2) k with rfl | rfl | rfl <;>
  simp only [ne_eq, not_true_eq_false] at hij hik hjk
  · exact mono3 (tri_ex hL hex x y z hx hy hz (t0 _ (c2 x hx) hi) (t1 _ (c2 y hy) hj)
      (t2 _ (c2 z hz) hk)) (by intro t h; rcases h with h | h | h <;> simp [h])
  · exact mono3 (tri_ex hL hex x z y hx hz hy (t0 _ (c2 x hx) hi) (t1 _ (c2 z hz) hk)
      (t2 _ (c2 y hy) hj)) (by intro t h; rcases h with h | h | h <;> simp [h])
  · exact mono3 (tri_ex hL hex y x z hy hx hz (t0 _ (c2 y hy) hj) (t1 _ (c2 x hx) hi)
      (t2 _ (c2 z hz) hk)) (by intro t h; rcases h with h | h | h <;> simp [h])
  · exact mono3 (tri_ex hL hex z x y hz hx hy (t0 _ (c2 z hz) hk) (t1 _ (c2 x hx) hi)
      (t2 _ (c2 y hy) hj)) (by intro t h; rcases h with h | h | h <;> simp [h])
  · exact mono3 (tri_ex hL hex y z x hy hz hx (t0 _ (c2 y hy) hj) (t1 _ (c2 z hz) hk)
      (t2 _ (c2 x hx) hi)) (by intro t h; rcases h with h | h | h <;> simp [h])
  · exact mono3 (tri_ex hL hex z y x hz hy hx (t0 _ (c2 z hz) hk) (t1 _ (c2 y hy) hj)
      (t2 _ (c2 x hx) hi)) (by intro t h; rcases h with h | h | h <;> simp [h])

theorem main (n d s : Nat) (w : Fin n → Nat) (L : Fin n → Finset (Fin 3))
    (hL : ∀ x, (L x).card ≤ 2) (b : Fin 3 → Nat) (hex : ∃ f, legal L b f) :
    (∃ S : Finset (Fin n), S.sum w ≤ s ∧ sep L b d S) ↔
      (if d = 0 then (active L b).sum w - ((Finset.univ : Finset (Fin 3)).sum (top L b w) -
          min (top L b w 0) (min (top L b w 1) (top L b w 2))) ≤ s
       else if d = 1 then (active L b).sum w -
          (if triangle L b then (single L b).sup (top L b w) else (single L b).sum (top L b w)) ≤ s
       else (∀ i : Fin 3, (sites L b i).card ≤ 1) ∧
         (¬ triangle L b ∨ (d = 2 ∧ (active L b).sum w ≤ s))) := by
  have c2 : ∀ u ∈ active L b, (L u).card = 2 := fun u hu => (Finset.mem_filter.1 hu).2.1
  have hdiffA : ∀ f g, legal L b f → legal L b g → ∀ z, f z ≠ g z → z ∈ active L b :=
    fun f g hf hg z hz => forced hL f g hf hg z hz
  have LBp : ∀ S, sep L b d S → ∀ x ∈ active L b, ∀ y ∈ active L b, x ≠ y → ∀ i : Fin 3,
      i ∉ L x → i ∉ L y → d < (S.filter (fun z => z = x ∨ z = y)).card := by
    intro S hS x hx y hy hxy i hix hiy
    exact sepLB d S hS _ (pair_ex hL hex x y hxy hx (typL _ _ (c2 x hx) (c2 y hy) i hix hiy))
  have LBt : ∀ S, sep L b d S → ∀ x ∈ active L b, ∀ y ∈ active L b, ∀ z ∈ active L b,
      ∀ i j k : Fin 3, i ∉ L x → j ∉ L y → k ∉ L z → i ≠ j → i ≠ k → j ≠ k →
      d < (S.filter (fun t => t = x ∨ t = y ∨ t = z)).card := by
    intro S hS x hx y hy z hz i j k hi hj hk hij hik hjk
    exact sepLB d S hS _ (tri_ex' hL hex x y z hx hy hz i j k hi hj hk hij hik hjk)
  have htot : ∀ S : Finset (Fin n), (active L b).sum w ≤
      S.sum w + ((active L b).filter (fun x => x ∉ S)).sum w := by
    intro S
    have e : ((active L b).filter (fun x => x ∈ S)).sum w +
        ((active L b).filter (fun x => x ∉ S)).sum w = (active L b).sum w :=
      Finset.sum_filter_add_sum_filter_not (active L b) (fun x => x ∈ S) w
    have : ((active L b).filter (fun x => x ∈ S)).sum w ≤ S.sum w :=
      Finset.sum_le_sum_of_subset (fun x hx => (Finset.mem_filter.1 hx).2)
    omega
  by_cases hd0 : d = 0
  · subst hd0
    rw [if_pos rfl]
    constructor
    · rintro ⟨S, hSs, hS⟩
      have hRA : (active L b).filter (fun x => x ∉ S) ⊆ active L b := Finset.filter_subset _ _
      have hper : ∀ i : Fin 3,
          (((active L b).filter (fun x => x ∉ S)).filter (fun x => i ∉ L x)).card ≤ 1 := by
        intro i
        by_contra hc
        push_neg at hc
        obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.1 hc
        rw [Finset.mem_filter, Finset.mem_filter] at hx hy
        have := LBp S hS x hx.1.1 y hy.1.1 hxy i hx.2 hy.2
        obtain ⟨t, ht⟩ := Finset.card_pos.1 this
        simp only [Finset.mem_filter] at ht
        rcases ht.2 with rfl | rfl
        · exact hx.1.2 ht.1
        · exact hy.1.2 ht.1
      have hmiss : ∃ k : Fin 3,
          (((active L b).filter (fun x => x ∉ S)).filter (fun x => k ∉ L x)) = ∅ := by
        by_contra hc
        push_neg at hc
        obtain ⟨x, hx⟩ := hc 0
        obtain ⟨y, hy⟩ := hc 1
        obtain ⟨z, hz⟩ := hc 2
        rw [Finset.mem_filter, Finset.mem_filter] at hx hy hz
        have := LBt S hS x hx.1.1 y hy.1.1 z hz.1.1 0 1 2 hx.2 hy.2 hz.2 (by decide) (by decide)
          (by decide)
        obtain ⟨t, ht⟩ := Finset.card_pos.1 this
        simp only [Finset.mem_filter] at ht
        rcases ht.2 with rfl | rfl | rfl
        · exact hx.1.2 ht.1
        · exact hy.1.2 ht.1
        · exact hz.1.2 ht.1
      have hr : ∀ i, (((active L b).filter (fun x => x ∉ S)).filter (fun x => i ∉ L x)).sum w ≤
          top L b w i := by
        intro i
        apply sum_le_sup _ _ w _ (hper i)
        intro x hx
        rw [Finset.mem_filter, Finset.mem_filter] at hx
        exact Finset.mem_filter.2 ⟨hx.1.1, hx.2⟩
      have hRs := sum_types _ hRA w
      rw [Fin.sum_univ_three] at hRs
      have h0 := hr 0
      have h1 := hr 1
      have h2 := hr 2
      have ht := htot S
      obtain ⟨k, hk⟩ := hmiss
      have hk0 : (((active L b).filter (fun x => x ∉ S)).filter (fun x => k ∉ L x)).sum w = 0 := by
        rw [hk]; rfl
      rw [Fin.sum_univ_three]
      rcases (by decide : ∀ k : Fin 3, k = 0 ∨ k = 1 ∨ k = 2) k with rfl | rfl | rfl <;> omega
    · intro h
      have hAi : ∀ i, ∃ Ai ⊆ sites L b i, Ai.card ≤ 1 ∧ Ai.sum w = top L b w i := by
        intro i
        rcases Finset.eq_empty_or_nonempty (sites L b i) with he | hne
        · refine ⟨∅, Finset.empty_subset _, by simp, ?_⟩
          show (∅ : Finset (Fin n)).sum w = (sites L b i).sup w
          rw [he]; simp
        · obtain ⟨a, ha, hmax⟩ := Finset.exists_max_image _ w hne
          refine ⟨{a}, Finset.singleton_subset_iff.2 ha, by simp, ?_⟩
          rw [Finset.sum_singleton]
          exact le_antisymm (Finset.le_sup ha) (Finset.sup_le hmax)
      have key : ∀ i j : Fin 3, i ≠ j → ∃ S : Finset (Fin n),
          S.sum w + top L b w i + top L b w j = (active L b).sum w ∧ sep L b 0 S := by
        intro i j hij
        obtain ⟨Ai, hAiS, hAic, hAis⟩ := hAi i
        obtain ⟨Aj, hAjS, hAjc, hAjs⟩ := hAi j
        have hdisj : Disjoint Ai Aj := by
          rw [Finset.disjoint_left]
          intro x hx hx'
          have h1 := Finset.mem_filter.1 (hAiS hx)
          have h2 := Finset.mem_filter.1 (hAjS hx')
          exact hij (typU _ (c2 x h1.1) i j h1.2 h2.2)
        have hRA : Ai ∪ Aj ⊆ active L b := Finset.union_subset
          (fun x hx => (Finset.mem_filter.1 (hAiS hx)).1) (fun x hx => (Finset.mem_filter.1 (hAjS hx)).1)
        refine ⟨active L b \ (Ai ∪ Aj), ?_, ?_⟩
        · have : (active L b \ (Ai ∪ Aj)).sum w + (Ai ∪ Aj).sum w = (active L b).sum w :=
            Finset.sum_sdiff hRA
          rw [Finset.sum_union hdisj, hAis, hAjs] at this
          omega
        · intro f g hf hg hne
          by_contra hc
          push_neg at hc
          apply hne
          apply bal hL f g hf hg (Ai ∪ Aj)
          · exact le_trans (Finset.card_union_le _ _) (by omega)
          · intro x hx y hy hxy
            rcases Finset.mem_union.1 hx with hx | hx <;> rcases Finset.mem_union.1 hy with hy | hy
            · exact Finset.card_le_one.1 hAic x hx y hy
            · exfalso
              have h1 := Finset.mem_filter.1 (hAiS hx)
              have h2 := Finset.mem_filter.1 (hAjS hy)
              have h1' : i ∉ L y := by rw [← hxy]; exact h1.2
              exact hij (typU _ (c2 y h2.1) i j h1' h2.2)
            · exfalso
              have h1 := Finset.mem_filter.1 (hAjS hx)
              have h2 := Finset.mem_filter.1 (hAiS hy)
              have h1' : j ∉ L y := by rw [← hxy]; exact h1.2
              exact hij (typU _ (c2 y h2.1) i j h2.2 h1')
            · exact Finset.card_le_one.1 hAjc x hx y hy
          · intro z hz
            by_contra hzR
            have hzA := hdiffA f g hf hg z hz
            have hmem : z ∈ (active L b \ (Ai ∪ Aj)).filter (fun x => f x ≠ g x) :=
              Finset.mem_filter.2 ⟨Finset.mem_sdiff.2 ⟨hzA, hzR⟩, hz⟩
            have := Finset.card_pos.2 ⟨z, hmem⟩
            omega
      rw [Fin.sum_univ_three] at h
      by_cases m0 : top L b w 0 ≤ top L b w 1 ∧ top L b w 0 ≤ top L b w 2
      · obtain ⟨S, hS1, hS2⟩ := key 1 2 (by decide)
        exact ⟨S, by omega, hS2⟩
      · by_cases m1 : top L b w 1 ≤ top L b w 2
        · obtain ⟨S, hS1, hS2⟩ := key 0 2 (by decide)
          exact ⟨S, by omega, hS2⟩
        · obtain ⟨S, hS1, hS2⟩ := key 0 1 (by decide)
          exact ⟨S, by omega, hS2⟩
  by_cases hd1 : d = 1
  · subst hd1
    rw [if_neg (by decide), if_pos rfl]
    constructor
    · rintro ⟨S, hSs, hS⟩
      have hRA : (active L b).filter (fun x => x ∉ S) ⊆ active L b := Finset.filter_subset _ _
      have hsole : ∀ x ∈ (active L b).filter (fun x => x ∉ S), ∀ i : Fin 3, i ∉ L x →
          (sites L b i).card = 1 := by
        intro x hx i hi
        rw [Finset.mem_filter] at hx
        have hxs : x ∈ sites L b i := Finset.mem_filter.2 ⟨hx.1, hi⟩
        by_contra hc
        have h2 : 1 < (sites L b i).card := by
          have := Finset.card_pos.2 ⟨x, hxs⟩
          omega
        obtain ⟨y, hy, hyx⟩ := Finset.exists_mem_ne h2 x
        have hy' := Finset.mem_filter.1 hy
        have := LBp S hS x hx.1 y hy'.1 (Ne.symm hyx) i hi hy'.2
        have hle : (S.filter (fun z => z = x ∨ z = y)).card ≤ 1 := by
          apply Finset.card_le_one.2
          intro a ha a' ha'
          simp only [Finset.mem_filter] at ha ha'
          rcases ha.2 with rfl | rfl
          · exact absurd ha.1 hx.2
          rcases ha'.2 with rfl | rfl
          · exact absurd ha'.1 hx.2
          rfl
        omega
      have ht := htot S
      have hRs := sum_types _ hRA w
      rw [Fin.sum_univ_three] at hRs
      have hr : ∀ i, (((active L b).filter (fun x => x ∉ S)).filter (fun x => i ∉ L x)).sum w ≤
          if (sites L b i).card = 1 then top L b w i else 0 := by
        intro i
        split_ifs with hc
        · have hsub : ((active L b).filter (fun x => x ∉ S)).filter (fun x => i ∉ L x) ⊆
              sites L b i := by
            intro x hx
            rw [Finset.mem_filter, Finset.mem_filter] at hx
            exact Finset.mem_filter.2 ⟨hx.1.1, hx.2⟩
          exact sum_le_sup _ _ w hsub (le_trans (Finset.card_le_card hsub) (le_of_eq hc))
        · have : ((active L b).filter (fun x => x ∉ S)).filter (fun x => i ∉ L x) = ∅ := by
            apply Finset.eq_empty_of_forall_notMem
            intro x hx
            rw [Finset.mem_filter] at hx
            exact hc (hsole x hx.1 i hx.2)
          rw [this]; simp
      split_ifs with htri
      · have hR1 : ((active L b).filter (fun x => x ∉ S)).card ≤ 1 := by
          apply Finset.card_le_one.2
          intro x hx y hy
          by_contra hxy
          have hxA := hRA hx
          have hyA := hRA hy
          have hxS : x ∉ S := (Finset.mem_filter.1 hx).2
          have hyS : y ∉ S := (Finset.mem_filter.1 hy).2
          obtain ⟨i, hi⟩ := typE _ (c2 x hxA)
          obtain ⟨j, hj⟩ := typE _ (c2 y hyA)
          by_cases hij : i = j
          · subst hij
            have := hsole x hx i hi
            exact hxy (Finset.card_le_one.1 (le_of_eq this) x (Finset.mem_filter.2 ⟨hxA, hi⟩) y
              (Finset.mem_filter.2 ⟨hyA, hj⟩))
          · obtain ⟨k, hki, hkj⟩ := third i j hij
            obtain ⟨z, hz⟩ := htri k
            have hz' := Finset.mem_filter.1 hz
            have := LBt S hS x hxA y hyA z hz'.1 i j k hi hj hz'.2 hij (Ne.symm hki) (Ne.symm hkj)
            have hle : (S.filter (fun t => t = x ∨ t = y ∨ t = z)).card ≤ 1 := by
              apply Finset.card_le_one.2
              intro a ha a' ha'
              simp only [Finset.mem_filter] at ha ha'
              rcases ha.2 with rfl | rfl | rfl
              · exact absurd ha.1 hxS
              · exact absurd ha.1 hyS
              rcases ha'.2 with rfl | rfl | rfl
              · exact absurd ha'.1 hxS
              · exact absurd ha'.1 hyS
              rfl
            omega
        have hRsup : ((active L b).filter (fun x => x ∉ S)).sum w ≤ (single L b).sup (top L b w) := by
          rcases Finset.eq_empty_or_nonempty ((active L b).filter (fun x => x ∉ S)) with he | ⟨x, hx⟩
          · rw [he]; simp
          · obtain ⟨i, hi⟩ := typE _ (c2 x (hRA hx))
            have hsub : (active L b).filter (fun x => x ∉ S) ⊆ sites L b i := by
              intro y hy
              have : y = x := Finset.card_le_one.1 hR1 y hy x hx
              rw [this]
              exact Finset.mem_filter.2 ⟨hRA hx, hi⟩
            have h1 := sum_le_sup _ (sites L b i) w hsub hR1
            have h2 : top L b w i ≤ (single L b).sup (top L b w) :=
              Finset.le_sup (f := top L b w) (Finset.mem_filter.2 ⟨Finset.mem_univ _, hsole x hx i hi⟩)
            exact le_trans h1 h2
        omega
      · have hsing : (single L b).sum (top L b w) =
            ∑ i : Fin 3, (if (sites L b i).card = 1 then top L b w i else 0) := by
          rw [Finset.sum_filter]
        rw [hsing, Fin.sum_univ_three]
        have h0 := hr 0
        have h1 := hr 1
        have h2 := hr 2
        split_ifs at h0 h1 h2 ⊢ <;> omega
    · intro h
      split_ifs at h with htri
      · have hRex : ∃ R ⊆ active L b, R.card ≤ 1 ∧ R.sum w = (single L b).sup (top L b w) ∧
            ∀ x ∈ R, ∀ y ∈ active L b, L x = L y → y ∈ R := by
          rcases Finset.eq_empty_or_nonempty (single L b) with he | hne
          · exact ⟨∅, Finset.empty_subset _, by simp, by rw [he]; simp, by simp⟩
          · obtain ⟨m, hm, hmax⟩ := Finset.exists_max_image _ (top L b w) hne
            have hm1 : (sites L b m).card = 1 := (Finset.mem_filter.1 hm).2
            obtain ⟨a, ha⟩ := Finset.card_eq_one.1 hm1
            refine ⟨sites L b m, Finset.filter_subset _ _, le_of_eq hm1, ?_, ?_⟩
            · rw [le_antisymm (Finset.sup_le hmax) (Finset.le_sup hm)]
              show (sites L b m).sum w = (sites L b m).sup w
              rw [ha, Finset.sum_singleton, Finset.sup_singleton]
            · intro x hx y hy hxy
              have hx' := Finset.mem_filter.1 hx
              exact Finset.mem_filter.2 ⟨hy, by rw [← hxy]; exact hx'.2⟩
        obtain ⟨R, hRA, hRc, hRs, hRcl⟩ := hRex
        refine ⟨active L b \ R, ?_, ?_⟩
        · have : (active L b \ R).sum w + R.sum w = (active L b).sum w := Finset.sum_sdiff hRA
          omega
        · intro f g hf hg hne
          by_contra hc
          push_neg at hc
          apply hne
          apply bal hL f g hf hg (((active L b \ R).filter (fun x => f x ≠ g x)) ∪ R)
          · exact le_trans (Finset.card_union_le _ _) (by omega)
          · intro x hx y hy hxy
            rcases Finset.mem_union.1 hx with hx | hx <;> rcases Finset.mem_union.1 hy with hy | hy
            · exact Finset.card_le_one.1 hc x hx y hy
            · exfalso
              have hx2 := Finset.mem_sdiff.1 (Finset.mem_filter.1 hx).1
              exact hx2.2 (hRcl y hy x hx2.1 hxy.symm)
            · exfalso
              have hy2 := Finset.mem_sdiff.1 (Finset.mem_filter.1 hy).1
              exact hy2.2 (hRcl x hx y hy2.1 hxy)
            · exact Finset.card_le_one.1 hRc x hx y hy
          · intro z hz
            by_cases hzR : z ∈ R
            · exact Finset.mem_union_right _ hzR
            · exact Finset.mem_union_left _
                (Finset.mem_filter.2 ⟨Finset.mem_sdiff.2 ⟨hdiffA f g hf hg z hz, hzR⟩, hz⟩)
      · have hRA : (active L b).filter (fun x => ∃ i, i ∉ L x ∧ (sites L b i).card = 1) ⊆
            active L b := Finset.filter_subset _ _
        have hRf : ∀ i, (((active L b).filter (fun x => ∃ i, i ∉ L x ∧ (sites L b i).card = 1)).filter
            (fun x => i ∉ L x)).sum w = if (sites L b i).card = 1 then top L b w i else 0 := by
          intro i
          split_ifs with hc
          · have : ((active L b).filter (fun x => ∃ i, i ∉ L x ∧ (sites L b i).card = 1)).filter
                (fun x => i ∉ L x) = sites L b i := by
              ext x
              simp only [Finset.mem_filter]
              constructor
              · rintro ⟨⟨hxA, -⟩, hi⟩
                exact ⟨hxA, hi⟩
              · rintro ⟨hxA, hi⟩
                exact ⟨⟨hxA, i, hi, hc⟩, hi⟩
            rw [this]
            obtain ⟨a, ha⟩ := Finset.card_eq_one.1 hc
            show (sites L b i).sum w = (sites L b i).sup w
            rw [ha, Finset.sum_singleton, Finset.sup_singleton]
          · have : ((active L b).filter (fun x => ∃ i, i ∉ L x ∧ (sites L b i).card = 1)).filter
                (fun x => i ∉ L x) = ∅ := by
              apply Finset.eq_empty_of_forall_notMem
              intro x hx
              rw [Finset.mem_filter, Finset.mem_filter] at hx
              obtain ⟨⟨hxA, j, hj, hjc⟩, hi⟩ := hx
              have := typU _ (c2 x hxA) i j hi hj
              subst this
              exact hc hjc
            rw [this]; simp
        have hRs := sum_types _ hRA w
        rw [Fin.sum_univ_three, hRf 0, hRf 1, hRf 2] at hRs
        have hsing : (single L b).sum (top L b w) =
            ∑ i : Fin 3, (if (sites L b i).card = 1 then top L b w i else 0) := by
          rw [Finset.sum_filter]
        rw [hsing, Fin.sum_univ_three] at h
        refine ⟨active L b \ (active L b).filter (fun x => ∃ i, i ∉ L x ∧ (sites L b i).card = 1),
          ?_, ?_⟩
        · have : (active L b \ (active L b).filter (fun x => ∃ i, i ∉ L x ∧ (sites L b i).card = 1)).sum w
              + ((active L b).filter (fun x => ∃ i, i ∉ L x ∧ (sites L b i).card = 1)).sum w
              = (active L b).sum w := Finset.sum_sdiff hRA
          omega
        · intro f g hf hg hne
          by_contra hc
          push_neg at hc
          apply hne
          have hTA : Finset.univ.filter (fun z => f z ≠ g z) ⊆ active L b :=
            fun z hz => hdiffA f g hf hg z (Finset.mem_filter.1 hz).2
          have hper : ∀ i : Fin 3,
              ((Finset.univ.filter (fun z => f z ≠ g z)).filter (fun x => i ∉ L x)).card ≤ 1 := by
            intro i
            apply Finset.card_le_one.2
            intro x hx y hy
            by_contra hxy
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx hy
            have hxA := hdiffA f g hf hg x hx.1
            have hyA := hdiffA f g hf hg y hy.1
            have hnot1 : (sites L b i).card ≠ 1 := by
              intro h1
              exact hxy (Finset.card_le_one.1 (le_of_eq h1) x (Finset.mem_filter.2 ⟨hxA, hx.2⟩) y
                (Finset.mem_filter.2 ⟨hyA, hy.2⟩))
            have hnR : ∀ u, u ∈ active L b → i ∉ L u →
                u ∉ (active L b).filter (fun x => ∃ i, i ∉ L x ∧ (sites L b i).card = 1) := by
              intro u huA hui huR
              simp only [Finset.mem_filter] at huR
              obtain ⟨-, j, hj, hjc⟩ := huR
              have := typU _ (c2 u huA) i j hui hj
              subst this
              exact hnot1 hjc
            have : 1 < ((active L b \ (active L b).filter
                (fun x => ∃ i, i ∉ L x ∧ (sites L b i).card = 1)).filter (fun x => f x ≠ g x)).card :=
              Finset.one_lt_card.2 ⟨x, Finset.mem_filter.2 ⟨Finset.mem_sdiff.2 ⟨hxA, hnR x hxA hx.2⟩, hx.1⟩,
                y, Finset.mem_filter.2 ⟨Finset.mem_sdiff.2 ⟨hyA, hnR y hyA hy.2⟩, hy.1⟩, hxy⟩
            omega
          obtain ⟨k, hk⟩ : ∃ k, ¬ (sites L b k).Nonempty := by
            by_contra hcon
            push_neg at hcon
            exact htri hcon
          apply bal hL f g hf hg _ (card_le_two_of _ hTA hper k hk) (inj_of _ hTA hper)
          intro z hz
          exact Finset.mem_filter.2 ⟨Finset.mem_univ _, hz⟩
  rw [if_neg hd0, if_neg hd1]
  have hd2 : 2 ≤ d := by omega
  constructor
  · rintro ⟨S, hSs, hS⟩
    have hper : ∀ i, (sites L b i).card ≤ 1 := by
      intro i
      by_contra hc
      push_neg at hc
      obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.1 hc
      have hx' := Finset.mem_filter.1 hx
      have hy' := Finset.mem_filter.1 hy
      have := LBp S hS x hx'.1 y hy'.1 hxy i hx'.2 hy'.2
      have hle : (S.filter (fun z => z = x ∨ z = y)).card ≤ 2 := by
        calc _ ≤ ({x, y} : Finset (Fin n)).card := Finset.card_le_card (fun z hz => by
                simp only [Finset.mem_filter] at hz
                simp only [Finset.mem_insert, Finset.mem_singleton]
                exact hz.2)
          _ ≤ 2 := Finset.card_le_two
      omega
    refine ⟨hper, ?_⟩
    by_cases htri : triangle L b
    · right
      obtain ⟨x, hx⟩ := htri 0
      obtain ⟨y, hy⟩ := htri 1
      obtain ⟨z, hz⟩ := htri 2
      have hx' := Finset.mem_filter.1 hx
      have hy' := Finset.mem_filter.1 hy
      have hz' := Finset.mem_filter.1 hz
      have := LBt S hS x hx'.1 y hy'.1 z hz'.1 0 1 2 hx'.2 hy'.2 hz'.2 (by decide) (by decide)
        (by decide)
      have hsub3 : S.filter (fun t => t = x ∨ t = y ∨ t = z) ⊆ ({x, y, z} : Finset (Fin n)) := by
        intro t ht
        simp only [Finset.mem_filter] at ht
        simp only [Finset.mem_insert, Finset.mem_singleton]
        exact ht.2
      have hcard3 := le_trans (Finset.card_le_card hsub3) Finset.card_le_three
      have hd2' : d = 2 := by omega
      have hin : ∀ t, t = x ∨ t = y ∨ t = z → t ∈ S := by
        intro t ht
        by_contra htS
        have hs : S.filter (fun t => t = x ∨ t = y ∨ t = z) ⊆ ({x, y, z} : Finset (Fin n)).erase t := by
          intro a ha
          rw [Finset.mem_erase]
          refine ⟨fun h => htS (by rw [← h]; exact (Finset.mem_filter.1 ha).1), hsub3 ha⟩
        have h1 := Finset.card_le_card hs
        have hmem : t ∈ ({x, y, z} : Finset (Fin n)) := by
          simp only [Finset.mem_insert, Finset.mem_singleton]
          exact ht
        rw [Finset.card_erase_of_mem hmem] at h1
        have := (Finset.card_le_three : ({x, y, z} : Finset (Fin n)).card ≤ 3)
        omega
      refine ⟨hd2', le_trans (Finset.sum_le_sum_of_subset ?_) hSs⟩
      intro a ha
      obtain ⟨i, hi⟩ := typE _ (c2 a ha)
      have has : a ∈ sites L b i := Finset.mem_filter.2 ⟨ha, hi⟩
      rcases (by decide : ∀ k : Fin 3, k = 0 ∨ k = 1 ∨ k = 2) i with rfl | rfl | rfl
      · exact hin a (Or.inl (Finset.card_le_one.1 (hper 0) a has x hx))
      · exact hin a (Or.inr (Or.inl (Finset.card_le_one.1 (hper 1) a has y hy)))
      · exact hin a (Or.inr (Or.inr (Finset.card_le_one.1 (hper 2) a has z hz)))
    · left
      exact htri
  · rintro ⟨hper, hcase⟩
    have TA : ∀ f g, legal L b f → legal L b g →
        Finset.univ.filter (fun z => f z ≠ g z) ⊆ active L b :=
      fun f g hf hg z hz => hdiffA f g hf hg z (Finset.mem_filter.1 hz).2
    have perT : ∀ f g, legal L b f → legal L b g → ∀ i : Fin 3,
        ((Finset.univ.filter (fun z => f z ≠ g z)).filter (fun x => i ∉ L x)).card ≤ 1 := by
      intro f g hf hg i
      refine le_trans (Finset.card_le_card ?_) (hper i)
      intro x hx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
      exact Finset.mem_filter.2 ⟨hdiffA f g hf hg x hx.1, hx.2⟩
    rcases hcase with htri | ⟨hd2', htot'⟩
    · refine ⟨∅, by simp, ?_⟩
      intro f g hf hg hne
      exfalso
      apply hne
      obtain ⟨k, hk⟩ : ∃ k, ¬ (sites L b k).Nonempty := by
        by_contra hcon
        push_neg at hcon
        exact htri hcon
      apply bal hL f g hf hg _ (card_le_two_of _ (TA f g hf hg) (perT f g hf hg) k hk)
        (inj_of _ (TA f g hf hg) (perT f g hf hg))
      intro z hz
      exact Finset.mem_filter.2 ⟨Finset.mem_univ _, hz⟩
    · refine ⟨active L b, htot', ?_⟩
      intro f g hf hg hne
      by_contra hc
      push_neg at hc
      apply hne
      apply bal hL f g hf hg (Finset.univ.filter (fun z => f z ≠ g z))
      · calc _ ≤ ((active L b).filter (fun x => f x ≠ g x)).card :=
              Finset.card_le_card (fun z hz =>
                Finset.mem_filter.2 ⟨TA f g hf hg hz, (Finset.mem_filter.1 hz).2⟩)
          _ ≤ 2 := by omega
      · exact inj_of _ (TA f g hf hg) (perT f g hf hg)
      · intro z hz
        exact Finset.mem_filter.2 ⟨Finset.mem_univ _, hz⟩

end PEqualNP.Outside.L_lib_3321

theorem PEqualNP.Outside.L_lib_3321 :
letI : ∀ P : Prop, Decidable P := Classical.propDecidable
∀ n d s : Nat, ∀ w : Fin n → Nat, ∀ L : Fin n → Finset (Fin 3),
  (∀ x, (L x).card ≤ 2) → ∀ b : Fin 3 → Nat,
  let U := (Finset.univ : Finset (Fin n))
  let Q := (Finset.univ : Finset (Fin 3))
  let legal := fun (f : Fin n → Fin 3) =>
    (∀ x, f x ∈ L x) ∧ ∀ i : Fin 3, (U.filter (fun x => f x = i)).card = b i
  let separates := fun (S : Finset (Fin n)) =>
    ∀ f g : Fin n → Fin 3, legal f → legal g → f ≠ g →
      d < (S.filter (fun x => f x ≠ g x)).card
  let inside := fun (D : Finset (Fin 3)) => (U.filter (fun x => L x ⊆ D)).card
  let tight := fun (D : Finset (Fin 3)) => inside D = D.sum b
  let active := U.filter (fun x => (L x).card = 2 ∧
    ∀ D ∈ Q.powerset, tight D → L x ⊆ D ∨ Disjoint (L x) D)
  let sites := fun (i : Fin 3) => active.filter (fun x => i ∉ L x)
  let top := fun (i : Fin 3) => (sites i).sup w
  let single := Q.filter (fun i => (sites i).card = 1)
  let triangle := ∀ i : Fin 3, (sites i).Nonempty
  let total := active.sum w
  let forestSave := Q.sum top - min (top 0) (min (top 1) (top 2))
  let oneSave := if triangle then single.sup top else single.sum top
  (∃ f, legal f) →
    ((∃ S : Finset (Fin n), S.sum w ≤ s ∧ separates S) ↔
      (if d = 0 then total - forestSave ≤ s
       else if d = 1 then total - oneSave ≤ s
       else (∀ i : Fin 3, (sites i).card ≤ 1) ∧
         (¬ triangle ∨ (d = 2 ∧ total ≤ s)))) := by
  intro n d s w L hL b U Q legal separates inside tight active sites top single triangle total
    forestSave oneSave hex
  simp only [U, Q, legal, separates, inside, tight, active, sites, top, single, triangle, total,
    forestSave, oneSave] at hex ⊢
  have hex' : ∃ f, PEqualNP.Outside.L_lib_3321.legal L b f := by
    obtain ⟨f, hf⟩ := hex
    exact ⟨f, by convert hf⟩
  convert PEqualNP.Outside.L_lib_3321.main n d s w L hL b hex'
