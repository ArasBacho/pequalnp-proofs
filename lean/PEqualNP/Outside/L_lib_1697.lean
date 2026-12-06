import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_1697

def Hits {n : Nat} (G : Finset (Fin n × Fin n)) (C : Finset (Fin n)) : Prop :=
  ∀ edge ∈ G, edge.1 ∈ C ∨ edge.2 ∈ C

def Bip {n : Nat} (G : Finset (Fin n × Fin n)) (U S : Finset (Fin n)) : Prop :=
  ∀ edge ∈ G, edge.1 ∈ U → edge.2 ∈ U → (edge.1 ∈ S ↔ edge.2 ∉ S)

def Indep {p : Nat} (H : Finset (Fin p × Fin p)) (I : Finset (Fin p)) : Prop :=
  ∀ edge ∈ H, edge.1 ∉ I ∨ edge.2 ∉ I

def Banks (p d : Nat) (H : Finset (Fin p × Fin p)) : Prop :=
  ∃ (S : Finset (Fin p)) (U : Fin (2^d) → Finset (Fin p)),
    (∀ j, Bip H (U j) S) ∧ ∀ I : Finset (Fin p), Indep H I → ∃ j, I ⊆ U j

theorem enc_exists {α : Type} (D : Finset α) (d : Nat) (h : D.card ≤ d) :
    ∃ f : Finset α → Fin (2^d), ∀ T T', T ⊆ D → T' ⊆ D → f T = f T' → T = T' := by
  classical
  have hc : D.powerset.card ≤ 2^d := by
    rw [Finset.card_powerset]; exact Nat.pow_le_pow_right (by norm_num) h
  let e := D.powerset.equivFin
  refine ⟨fun T => if hT : T ∈ D.powerset then Fin.castLE hc (e ⟨T, hT⟩)
    else ⟨0, by positivity⟩, ?_⟩
  intro T T' hT hT' hf
  have h1 : T ∈ D.powerset := Finset.mem_powerset.mpr hT
  have h2 : T' ∈ D.powerset := Finset.mem_powerset.mpr hT'
  simp only [h1, h2, dif_pos] at hf
  have := e.injective (Fin.castLE_injective hc hf)
  exact congrArg Subtype.val this

theorem oct_banks {p d : Nat} (H : Finset (Fin p × Fin p))
    (D S : Finset (Fin p)) (hD : D.card ≤ d)
    (hb : ∀ e ∈ H, e.1 ∉ D → e.2 ∉ D → (e.1 ∈ S ↔ e.2 ∉ S)) : Banks p d H := by
  classical
  obtain ⟨f, hf⟩ := enc_exists D d hD
  refine ⟨S, fun j => Finset.univ.filter (fun v => ∃ T, T ⊆ D ∧ f T = j ∧ Indep H T ∧
      (v ∈ T ∨ (v ∉ D ∧ ∀ e ∈ H, (e.1 = v → e.2 ∉ T) ∧ (e.2 = v → e.1 ∉ T)))), ?_, ?_⟩
  · intro j e he h1 h2
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
    obtain ⟨T, hTD, hfT, hTi, hv1⟩ := h1
    obtain ⟨T', hTD', hfT', hTi', hv2⟩ := h2
    have hTT : T = T' := hf T T' hTD hTD' (hfT.trans hfT'.symm)
    subst hTT
    rcases hv1 with hv1 | ⟨hv1D, hv1n⟩ <;> rcases hv2 with hv2 | ⟨hv2D, hv2n⟩
    · rcases hTi e he with h | h <;> contradiction
    · exact absurd hv1 ((hv2n e he).2 rfl)
    · exact absurd hv2 ((hv1n e he).1 rfl)
    · exact hb e he hv1D hv2D
  · intro I hI
    refine ⟨f (I ∩ D), fun v hv => ?_⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨I ∩ D, Finset.inter_subset_right, rfl, ?_, ?_⟩
    · intro e he
      rcases hI e he with h | h
      · left; intro h'; exact h (Finset.mem_inter.mp h').1
      · right; intro h'; exact h (Finset.mem_inter.mp h').1
    · by_cases hvD : v ∈ D
      · left; exact Finset.mem_inter.mpr ⟨hv, hvD⟩
      · right; refine ⟨hvD, fun e he => ⟨?_, ?_⟩⟩
        · rintro rfl h'
          rcases hI e he with h | h
          · exact h hv
          · exact h (Finset.mem_inter.mp h').1
        · rintro rfl h'
          rcases hI e he with h | h
          · exact h (Finset.mem_inter.mp h').1
          · exact h hv

theorem parts_le {p d k : Nat} (H : Finset (Fin p × Fin p)) (hH : ∀ e ∈ H, e.1 < e.2)
    (parts : Fin k → Finset (Fin p))
    (hanti : ∀ i j, i ≠ j → ∀ edge ∈ H, edge.1 ∈ parts i → edge.2 ∉ parts j)
    (hnb : ∀ i, ¬ ∃ S : Finset (Fin p), Bip H (parts i) S) (hB : Banks p d H) : k ≤ d := by
  classical
  obtain ⟨S, U, hU, hcov⟩ := hB
  have hbad : ∀ i, ∃ e, e ∈ H ∧ e.1 ∈ parts i ∧ e.2 ∈ parts i ∧ ¬ (e.1 ∈ S ↔ e.2 ∉ S) := by
    intro i
    by_contra hc
    apply hnb i ⟨S, ?_⟩
    intro e he h1 h2
    by_contra h3
    exact hc ⟨e, he, h1, h2, h3⟩
  choose u hu using hbad
  let I : (Fin k → Bool) → Finset (Fin p) := fun B =>
    Finset.univ.filter (fun v => ∃ i, (B i = true ∧ v = (u i).1) ∨ (B i = false ∧ v = (u i).2))
  have hmem : ∀ B v, v ∈ I B → ∃ i, v ∈ parts i ∧
      ((B i = true ∧ v = (u i).1) ∨ (B i = false ∧ v = (u i).2)) := by
    intro B v hv
    simp only [I, Finset.mem_filter, Finset.mem_univ, true_and] at hv
    obtain ⟨i, hi⟩ := hv
    refine ⟨i, ?_, hi⟩
    rcases hi with ⟨_, rfl⟩ | ⟨_, rfl⟩
    · exact (hu i).2.1
    · exact (hu i).2.2.1
  have hI : ∀ B, Indep H (I B) := by
    intro B e he
    by_contra hc
    push_neg at hc
    obtain ⟨i, hi1, hb1⟩ := hmem B _ hc.1
    obtain ⟨i', hi2, hb2⟩ := hmem B _ hc.2
    by_cases hii : i = i'
    · subst hii
      have hlt := hH e he
      have : e.1 = e.2 := by
        rcases hb1 with ⟨h1, h1'⟩ | ⟨h1, h1'⟩ <;> rcases hb2 with ⟨h2, h2'⟩ | ⟨h2, h2'⟩
        · rw [h1', h2']
        · rw [h1] at h2; cases h2
        · rw [h1] at h2; cases h2
        · rw [h1', h2']
      rw [this] at hlt; exact lt_irrefl _ hlt
    · exact hanti i i' hii e he hi1 hi2
  choose J hJ using fun B => hcov (I B) (hI B)
  have hinj : Function.Injective J := by
    intro B B' hBB
    by_contra hne
    obtain ⟨i, hi⟩ : ∃ i, B i ≠ B' i := by
      by_contra hc; push_neg at hc; exact hne (funext hc)
    have m1 : ∀ B'', B'' i = true → (u i).1 ∈ I B'' := by
      intro B'' h
      simp only [I, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨i, Or.inl ⟨h, rfl⟩⟩
    have m2 : ∀ B'', B'' i = false → (u i).2 ∈ I B'' := by
      intro B'' h
      simp only [I, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨i, Or.inr ⟨h, rfl⟩⟩
    apply (hu i).2.2.2
    cases hb : B i <;> cases hb' : B' i
    · rw [hb, hb'] at hi; exact absurd rfl hi
    · have h1 := hJ B' (m1 B' hb')
      have h2 := hJ B (m2 B hb)
      rw [hBB] at h2
      exact hU _ _ (hu i).1 h1 h2
    · have h1 := hJ B (m1 B hb)
      have h2 := hJ B' (m2 B' hb')
      rw [← hBB] at h2
      exact hU _ _ (hu i).1 h1 h2
    · rw [hb, hb'] at hi; exact absurd rfl hi
  have := Fintype.card_le_of_injective J hinj
  simp only [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] at this
  exact (Nat.pow_le_pow_iff_right (by norm_num)).mp this

theorem color_of_banks {p d : Nat} (H : Finset (Fin p × Fin p)) (hH : ∀ e ∈ H, e.1 < e.2)
    (hB : Banks p d H) :
    ∃ color : Fin p → Fin (2^(d+1)), ∀ edge ∈ H, color edge.1 ≠ color edge.2 := by
  classical
  obtain ⟨S, U, hU, hcov⟩ := hB
  have hs : ∀ v : Fin p, ∃ j, v ∈ U j := fun v => by
    obtain ⟨j, hj⟩ := hcov {v} (by
      intro e he
      by_contra hc
      push_neg at hc
      have h1 := Finset.mem_singleton.mp hc.1
      have h2 := Finset.mem_singleton.mp hc.2
      have := hH e he
      rw [h1, h2] at this; exact lt_irrefl _ this)
    exact ⟨j, hj (Finset.mem_singleton_self v)⟩
  choose J hJ using hs
  refine ⟨fun v => ⟨2 * (J v).val + (if v ∈ S then 1 else 0), ?_⟩, ?_⟩
  · have := (J v).isLt; rw [pow_succ]; split_ifs <;> omega
  · intro e he heq
    have hv : 2 * (J e.1).val + (if e.1 ∈ S then 1 else 0)
        = 2 * (J e.2).val + (if e.2 ∈ S then 1 else 0) := congrArg Fin.val heq
    have key : J e.1 = J e.2 ∧ (e.1 ∈ S ↔ e.2 ∈ S) := by
      by_cases h1 : e.1 ∈ S <;> by_cases h2 : e.2 ∈ S <;> simp only [h1, h2, if_true, if_false] at hv
      · exact ⟨Fin.ext (by omega), by simp [h1, h2]⟩
      · omega
      · omega
      · exact ⟨Fin.ext (by omega), by simp [h1, h2]⟩
    have h2 : e.2 ∈ U (J e.1) := key.1 ▸ hJ e.2
    have := hU (J e.1) e he (hJ e.1) h2
    rw [key.2] at this
    tauto

theorem multi {p d r : Nat} (H : Finset (Fin p × Fin p)) (hH : ∀ e ∈ H, e.1 < e.2)
    (part : Fin p → Fin r) (hs : Function.Surjective part)
    (hp : ∀ i k : Fin p, i < k → ((i, k) ∈ H ↔ part i ≠ part k)) :
    Banks p d H ↔ r ≤ 2^(d+1) := by
  classical
  constructor
  · intro hB
    obtain ⟨color, hc⟩ := color_of_banks H hH hB
    choose rep hrep using hs
    have hinj : Function.Injective (fun c => color (rep c)) := by
      intro c c' hcc
      by_contra hne
      have hne' : part (rep c) ≠ part (rep c') := by rw [hrep, hrep]; exact hne
      have hrr : rep c ≠ rep c' := fun h => hne' (by rw [h])
      rcases lt_or_gt_of_ne hrr with h | h
      · exact hc _ ((hp _ _ h).mpr hne') hcc
      · exact hc _ ((hp _ _ h).mpr (Ne.symm hne')) hcc.symm
    have := Fintype.card_le_of_injective _ hinj
    simpa using this
  · intro hr
    refine ⟨Finset.univ.filter (fun v => (part v).val % 2 = 0),
      fun j => Finset.univ.filter (fun v => (part v).val / 2 = j.val), ?_, ?_⟩
    · intro j e he h1 h2
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2 ⊢
      have hne := (hp _ _ (hH e he)).mp he
      have : (part e.1).val ≠ (part e.2).val := fun h => hne (Fin.ext h)
      omega
    · intro I hI
      by_cases hne : I.Nonempty
      · obtain ⟨v0, hv0⟩ := hne
        have hlt : (part v0).val / 2 < 2^d := by
          have := (part v0).isLt; rw [pow_succ] at hr; omega
        refine ⟨⟨(part v0).val / 2, hlt⟩, fun v hv => ?_⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        have : part v = part v0 := by
          by_contra hc
          rcases lt_trichotomy v v0 with h | h | h
          · have := (hp _ _ h).mpr hc
            rcases hI _ this with h' | h' <;> simp_all
          · exact hc (by rw [h])
          · have := (hp _ _ h).mpr (Ne.symm hc)
            rcases hI _ this with h' | h' <;> simp_all
        rw [this]
      · refine ⟨⟨0, by positivity⟩, fun v hv => absurd ⟨v, hv⟩ hne⟩

theorem sum_ind {n : Nat} (C : Finset (Fin n)) (w : Fin n → Nat) :
    C.sum w = ∑ x, if x ∈ C then w x else 0 := by
  rw [Finset.sum_ite_mem, Finset.univ_inter]

theorem merge_prop (d1 d2 s1 s2 a1 a2 b1 b2 : Prop) (h1 : a1 ∨ a2) (h2 : b1 ∨ b2)
    (b : ¬d1 → ¬d2 → (s1 ↔ ¬s2)) (t1 : d1 → (a1 ↔ b1)) (t2 : d2 → (a2 ↔ b2)) :
    ((d1 ∧ a1) ∨ (¬d1 ∧ s1 ∧ (a1 ∨ b1)) ∨ (¬d1 ∧ ¬s1 ∧ a1 ∧ b1)) ∨
    ((d2 ∧ a2) ∨ (¬d2 ∧ s2 ∧ (a2 ∨ b2)) ∨ (¬d2 ∧ ¬s2 ∧ a2 ∧ b2)) := by
  by_cases hd1 : d1 <;> by_cases hd2 : d2 <;> by_cases hs1 : s1 <;> by_cases hs2 : s2 <;>
    simp only [hd1, hd2, hs1, hs2, true_and, false_and, not_true_eq_false, not_false_eq_true,
      false_or, or_false, true_implies, forall_const, iff_true, iff_false, true_iff,
      false_iff] at b t1 t2 ⊢ <;> tauto

def mergeSet {n : Nat} (D S C1 C2 : Finset (Fin n)) : Finset (Fin n) :=
  Finset.univ.filter (fun x => (x ∈ D ∧ x ∈ C1) ∨ (x ∉ D ∧ x ∈ S ∧ (x ∈ C1 ∨ x ∈ C2)) ∨
    (x ∉ D ∧ x ∉ S ∧ x ∈ C1 ∧ x ∈ C2))

theorem merge_hits {n : Nat} (G : Finset (Fin n × Fin n)) (D S C1 C2 : Finset (Fin n))
    (hbip : ∀ e ∈ G, e.1 ∉ D → e.2 ∉ D → (e.1 ∈ S ↔ e.2 ∉ S))
    (hC1 : Hits G C1) (hC2 : Hits G C2) (hT' : ∀ x, x ∈ D → (x ∈ C1 ↔ x ∈ C2)) :
    Hits G (mergeSet D S C1 C2) := by
  intro g hg
  simp only [mergeSet, Finset.mem_filter, Finset.mem_univ, true_and]
  exact merge_prop _ _ _ _ _ _ _ _ (hC1 g hg) (hC2 g hg) (hbip g hg) (hT' g.1) (hT' g.2)

theorem merge_sum {n : Nat} (D S C1 C2 : Finset (Fin n)) (w : Fin n → Nat)
    (hT' : ∀ x, x ∈ D → (x ∈ C1 ↔ x ∈ C2)) :
    (mergeSet D S C1 C2).sum w + (mergeSet D (Finset.univ \ S) C1 C2).sum w
      = C1.sum w + C2.sum w := by
  rw [sum_ind (mergeSet D S C1 C2), sum_ind (mergeSet D _ C1 C2), sum_ind C1, sum_ind C2,
    ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun x _ => ?_)
  have t := hT' x
  simp only [mergeSet, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff]
  by_cases hD : x ∈ D <;> by_cases hS : x ∈ S <;> by_cases h1 : x ∈ C1 <;>
    by_cases h2 : x ∈ C2 <;> simp [hD, hS, h1, h2] at t ⊢

theorem banks_of_gadget {p d n K : Nat} (H : Finset (Fin p × Fin p))
    (G : Finset (Fin n × Fin n)) (port : Fin p → Fin n) (w : Fin n → Nat)
    (D S : Finset (Fin n)) (hDc : D.card ≤ d)
    (hbip : ∀ e ∈ G, e.1 ∉ D → e.2 ∉ D → (e.1 ∈ S ↔ e.2 ∉ S))
    (hK : ∀ C, Hits G C → K ≤ C.sum w)
    (hZ : ∀ Z : Finset (Fin p), (∃ C, Hits G C ∧ C.sum w ≤ K ∧ ∀ i ∈ Z, port i ∈ C) ↔ Indep H Z) :
    Banks p d H := by
  classical
  obtain ⟨f, hf⟩ := enc_exists D d hDc
  refine ⟨Finset.univ.filter (fun i => port i ∈ S),
    fun j => Finset.univ.filter
      (fun i => ∃ C, Hits G C ∧ C.sum w ≤ K ∧ f (C ∩ D) = j ∧ port i ∈ C), ?_, ?_⟩
  · intro j e he h1 h2
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2 ⊢
    obtain ⟨C1, hC1, hw1, hf1, hp1⟩ := h1
    obtain ⟨C2, hC2, hw2, hf2, hp2⟩ := h2
    have hT : C1 ∩ D = C2 ∩ D :=
      hf _ _ Finset.inter_subset_right Finset.inter_subset_right (hf1.trans hf2.symm)
    have hT' : ∀ x, x ∈ D → (x ∈ C1 ↔ x ∈ C2) := by
      intro x hx
      have h := congrArg (x ∈ ·) hT
      simp only [Finset.mem_inter, hx, and_true, eq_iff_iff] at h
      exact h
    have hb2 : ∀ e ∈ G, e.1 ∉ D → e.2 ∉ D → (e.1 ∈ Finset.univ \ S ↔ e.2 ∉ Finset.univ \ S) := by
      intro g hg h1 h2
      have := hbip g hg h1 h2
      simp only [Finset.mem_sdiff, Finset.mem_univ, true_and]
      tauto
    let M1 := mergeSet D S C1 C2
    let M2 := mergeSet D (Finset.univ \ S) C1 C2
    have hM1 : Hits G M1 := merge_hits G D S C1 C2 hbip hC1 hC2 hT'
    have hM2 : Hits G M2 := merge_hits G D _ C1 C2 hb2 hC1 hC2 hT'
    have hsum : M1.sum w + M2.sum w = C1.sum w + C2.sum w := by
      exact merge_sum D S C1 C2 w hT'
    have k1 := hK M1 hM1
    have k2 := hK M2 hM2
    have hbad : ∀ M, Hits G M → M.sum w ≤ K → port e.1 ∈ M → port e.2 ∈ M → False := by
      intro M hM hMw h1 h2
      have := (hZ {e.1, e.2}).mp ⟨M, hM, hMw, by
        intro i hi
        simp only [Finset.mem_insert, Finset.mem_singleton] at hi
        rcases hi with rfl | rfl <;> assumption⟩
      rcases this e he with h | h <;> simp at h
    have m1 : ∀ x, (x ∈ C1 ∨ x ∈ C2) → x ∈ S → x ∈ M1 := by
      intro x hx hs
      have t := hT' x
      simp only [M1, mergeSet, Finset.mem_filter, Finset.mem_univ, true_and]
      by_cases hD : x ∈ D
      · left; exact ⟨hD, by tauto⟩
      · right; left; exact ⟨hD, hs, hx⟩
    have m2 : ∀ x, (x ∈ C1 ∨ x ∈ C2) → x ∉ S → x ∈ M2 := by
      intro x hx hs
      have t := hT' x
      simp only [M2, mergeSet, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff]
      by_cases hD : x ∈ D
      · left; exact ⟨hD, by tauto⟩
      · right; left; exact ⟨hD, hs, hx⟩
    by_cases s1 : port e.1 ∈ S <;> by_cases s2 : port e.2 ∈ S
    · exact (hbad M1 hM1 (by omega) (m1 _ (Or.inl hp1) s1) (m1 _ (Or.inr hp2) s2)).elim
    · simp [s1, s2]
    · simp [s1, s2]
    · exact (hbad M2 hM2 (by omega) (m2 _ (Or.inl hp1) s1) (m2 _ (Or.inr hp2) s2)).elim
  · intro I hI
    obtain ⟨C, hC, hCw, hCI⟩ := (hZ I).mpr hI
    refine ⟨f (C ∩ D), fun i hi => ?_⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨C, hC, hCw, rfl, hCI i hi⟩

theorem hZ_of_probe {p n K : Nat} (a : Fin p → Nat) (ha : ∀ i, 0 < a i)
    (H : Finset (Fin p × Fin p)) (fam : Finset (Finset (Fin p)))
    (hfam1 : ∀ Q ∈ fam, Hits H Q) (hfam2 : ∀ J, Indep H J → ∃ Q ∈ fam, ∀ i ∈ Q, i ∉ J)
    (G : Finset (Fin n × Fin n)) (port : Fin p → Fin n) (w : Fin n → Nat)
    (hK : ∀ C, Hits G C → K ≤ C.sum w)
    (hpr : ∀ (t : Nat) (A : Finset (Fin p × Fin t)) (F : Finset (Fin t × Fin t)),
      (∀ edge ∈ F, edge.1 < edge.2) → ∀ b : Nat,
        ((∃ C I, Hits G C ∧ Hits F I ∧ (∀ edge ∈ A, port edge.1 ∈ C ∨ edge.2 ∈ I) ∧
          C.sum w + I.card ≤ K+b) ↔
         ∃ Q ∈ fam, ∃ (L : Finset (Fin p)) (I : Finset (Fin t)), L ⊆ Q ∧ Hits F I ∧
           (∀ edge ∈ A, edge.1 ∈ Q → edge.1 ∈ L ∨ edge.2 ∈ I) ∧ L.sum a + I.card ≤ b)) :
    ∀ Z : Finset (Fin p), (∃ C, Hits G C ∧ C.sum w ≤ K ∧ ∀ i ∈ Z, port i ∈ C) ↔ Indep H Z := by
  classical
  intro Z
  have hpz := hpr 1 (Z ×ˢ Finset.univ) ∅ (by simp) 0
  constructor
  · rintro ⟨C, hC, hCw, hCZ⟩
    obtain ⟨Q, hQ, L, I, -, -, hA, hc⟩ := hpz.mp ⟨C, ∅, hC, by simp [Hits],
      fun e he => Or.inl (hCZ e.1 (Finset.mem_product.mp he).1), by simpa using hCw⟩
    have hL : L = ∅ := by
      by_contra hne
      obtain ⟨i, hi⟩ := Finset.nonempty_iff_ne_empty.mpr hne
      have h0 : L.sum a = 0 := by omega
      rw [Finset.sum_eq_zero_iff] at h0
      exact absurd (h0 i hi) (ha i).ne'
    have hI : I = ∅ := Finset.card_eq_zero.mp (by omega)
    subst hL hI
    intro e he
    have notQ : ∀ i ∈ Z, i ∉ Q := by
      intro i hi hiQ
      rcases hA (i, 0) (by simp [hi]) hiQ with h' | h' <;> simp at h'
    rcases hfam1 Q hQ e he with h | h
    · left; intro hz; exact notQ _ hz h
    · right; intro hz; exact notQ _ hz h
  · intro hI
    obtain ⟨Q, hQ, hQZ⟩ := hfam2 Z hI
    obtain ⟨C, I, hC, -, hA, hc⟩ := hpz.mpr ⟨Q, hQ, ∅, ∅, by simp, by simp [Hits],
      fun e he h => absurd (Finset.mem_product.mp he).1 (hQZ _ h), by simp⟩
    have := hK C hC
    have hI : I = ∅ := Finset.card_eq_zero.mp (by omega)
    subst hI
    refine ⟨C, hC, by simpa using hc, fun i hi => ?_⟩
    rcases hA (i, 0) (by simp [hi]) with h | h
    · exact h
    · simp at h

theorem min_cover_exists {p : Nat} {inst : DecidableEq (Fin p)} (H : Finset (Fin p × Fin p)) :
    ∀ (m : Nat) (X : Finset (Fin p)), X.card = m → Hits H X →
      ∃ Q ⊆ X, Hits H Q ∧ ∀ i ∈ Q, ¬ Hits H (Q.erase i) := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro X hX hH
    by_cases h : ∀ i ∈ X, ¬ Hits H (X.erase i)
    · exact ⟨X, le_refl _, hH, h⟩
    · push_neg at h
      obtain ⟨i, hi, hi'⟩ := h
      have hc : (X.erase i).card < m := by
        have := Finset.card_pos.mpr ⟨i, hi⟩
        rw [Finset.card_erase_of_mem hi]; omega
      obtain ⟨Q, hQ, h1, h2⟩ := ih _ hc (X.erase i) rfl hi'
      exact ⟨Q, hQ.trans (Finset.erase_subset _ _), h1, h2⟩

theorem fam2_lemma {p : Nat} {inst : DecidableEq (Fin p)} (H : Finset (Fin p × Fin p))
    {dp : DecidablePred (fun C : Finset (Fin p) => Hits H C ∧ ∀ i ∈ C, ¬ Hits H (C.erase i))}
    (J : Finset (Fin p)) (hJ : Indep H J) :
    ∃ Q ∈ (Finset.univ.filter (fun C : Finset (Fin p) => Hits H C ∧ ∀ i ∈ C, ¬ Hits H (C.erase i))),
      ∀ i ∈ Q, i ∉ J := by
  obtain ⟨Q, hQX, h1, h2⟩ := min_cover_exists H _ (Finset.univ.filter (fun i => i ∉ J)) rfl (by
    intro e he
    rcases hJ e he with h | h
    · left; simp [h]
    · right; simp [h])
  refine ⟨Q, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1, h2⟩, fun i hi => ?_⟩
  have := hQX hi
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at this
  exact this

abbrev Vt (p d : Nat) := Fin p ⊕ ((Fin (2^d) × Fin p) ⊕ (Fin d ⊕ (Fin d × Bool)))

def Adj {p d : Nat} (H : Finset (Fin p × Fin p)) (U : Fin (2^d) → Finset (Fin p))
    (S : Finset (Fin p)) : Vt p d → Vt p d → Prop
  | Sum.inl i, Sum.inr (Sum.inl (_, k)) => k = i
  | Sum.inr (Sum.inl (j, i)), Sum.inr (Sum.inl (j', k)) =>
      j = j' ∧ (i, k) ∈ H ∧ i ∈ U j ∧ k ∈ U j
  | Sum.inr (Sum.inr (Sum.inl b)), Sum.inr (Sum.inl (j, _)) => j.val.testBit b.val = true
  | Sum.inr (Sum.inr (Sum.inr (b, s))), Sum.inr (Sum.inl (j, i)) =>
      j.val.testBit b.val = false ∧ (i ∈ S ↔ s = false)
  | Sum.inr (Sum.inr (Sum.inl b)), Sum.inr (Sum.inr (Sum.inr (b', _))) => b = b'
  | _, _ => False

theorem adj_cases {p d : Nat} (H : Finset (Fin p × Fin p)) (U : Fin (2^d) → Finset (Fin p))
    (S : Finset (Fin p)) (c : Vt p d → Prop) :
    (∀ u v, Adj H U S u v → c u ∨ c v) ↔
    ((∀ j i, c (Sum.inl i) ∨ c (Sum.inr (Sum.inl (j, i)))) ∧
     (∀ j i k, (i, k) ∈ H → i ∈ U j → k ∈ U j →
        c (Sum.inr (Sum.inl (j, i))) ∨ c (Sum.inr (Sum.inl (j, k)))) ∧
     (∀ (b : Fin d) j i, j.val.testBit b.val = true →
        c (Sum.inr (Sum.inr (Sum.inl b))) ∨ c (Sum.inr (Sum.inl (j, i)))) ∧
     (∀ (b : Fin d) s j i, j.val.testBit b.val = false → (i ∈ S ↔ s = false) →
        c (Sum.inr (Sum.inr (Sum.inr (b, s)))) ∨ c (Sum.inr (Sum.inl (j, i)))) ∧
     (∀ (b : Fin d) s, c (Sum.inr (Sum.inr (Sum.inl b))) ∨ c (Sum.inr (Sum.inr (Sum.inr (b, s)))))) := by
  constructor
  · intro h
    refine ⟨fun j i => h _ _ (by simp [Adj]), fun j i k h1 h2 h3 => h _ _ (by simp [Adj, h1, h2, h3]),
      fun b j i h1 => h _ _ (by simp [Adj, h1]), fun b s j i h1 h2 => h _ _ (by simp [Adj, h1, h2]),
      fun b s => h _ _ (by simp [Adj])⟩
  · rintro ⟨h1, h2, h3, h4, h5⟩ u v huv
    rcases u with i | ⟨j, i⟩ | b | ⟨b, s⟩ <;> rcases v with i' | ⟨j', i'⟩ | b' | ⟨b', s'⟩ <;>
      simp only [Adj] at huv
    · subst huv; exact h1 j' _
    · obtain ⟨rfl, hk, hi, hk'⟩ := huv; exact h2 j i i' hk hi hk'
    · exact h3 b j' i' huv
    · subst huv; exact h5 _ s'
    · exact h4 b s j' i' huv.1 huv.2

def Wt (p d : Nat) (a : Fin p → Nat) : Nat := 2^d * (∑ i, a i) + 1

def wV {p d : Nat} (a : Fin p → Nat) (U : Fin (2^d) → Finset (Fin p)) : Vt p d → Nat
  | Sum.inl i => a i
  | Sum.inr (Sum.inl (j, i)) => if i ∈ U j then a i else 0
  | Sum.inr (Sum.inr (Sum.inl _)) => 2 * Wt p d a
  | Sum.inr (Sum.inr (Sum.inr _)) => Wt p d a

def vfull {p d : Nat} (a : Fin p → Nat) (U : Fin (2^d) → Finset (Fin p)) : Nat :=
  ∑ j, ∑ i, if i ∈ U j then a i else 0

def Kc {p d : Nat} (a : Fin p → Nat) (U : Fin (2^d) → Finset (Fin p)) : Nat :=
  2 * Wt p d a * d + vfull a U

noncomputable def cost {p d : Nat} (a : Fin p → Nat) (U : Fin (2^d) → Finset (Fin p))
    (c : Vt p d → Prop) : Nat := by
  classical
  exact ∑ v, if c v then wV a U v else 0

theorem cost_split {p d : Nat} (a : Fin p → Nat) (U : Fin (2^d) → Finset (Fin p))
    (c : Vt p d → Prop) : by
    classical
    exact cost a U c = (∑ i, if c (Sum.inl i) then a i else 0) +
      (∑ j, ∑ i, if c (Sum.inr (Sum.inl (j, i))) then (if i ∈ U j then a i else 0) else 0) +
      ∑ b, ((if c (Sum.inr (Sum.inr (Sum.inl b))) then 2 * Wt p d a else 0) +
        ∑ s, if c (Sum.inr (Sum.inr (Sum.inr (b, s)))) then Wt p d a else 0) := by
  classical
  simp only [cost, Fintype.sum_sum_type, Fintype.sum_prod_type, Finset.sum_add_distrib, wV]
  ring

theorem vfull_lt {p d : Nat} (a : Fin p → Nat) (U : Fin (2^d) → Finset (Fin p)) :
    vfull a U < Wt p d a := by
  unfold vfull Wt
  have : (∑ j : Fin (2^d), ∑ i, if i ∈ U j then a i else 0) ≤ ∑ j : Fin (2^d), ∑ i, a i := by
    apply Finset.sum_le_sum; intro j _
    apply Finset.sum_le_sum; intro i _
    split_ifs <;> omega
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at this
  omega

theorem sum_swap_single {p d : Nat} (j0 : Fin (2^d)) (g : Fin p → Nat) :
    (∑ j : Fin (2^d), ∑ i : Fin p, if j = j0 then g i else 0) = ∑ i, g i := by
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [Finset.sum_ite_eq']
  simp

theorem lower {p d : Nat} (a : Fin p → Nat) (H : Finset (Fin p × Fin p))
    (U : Fin (2^d) → Finset (Fin p)) (S : Finset (Fin p)) (c : Vt p d → Prop)
    (hc : ∀ u v, Adj H U S u v → c u ∨ c v) :
    ∃ J : Finset (Fin p), Indep H J ∧ ∀ L : Finset (Fin p), (∀ i ∈ L, c (Sum.inl i)) →
      (∀ i ∈ L, i ∉ J) → Kc a U + L.sum a ≤ cost a U c := by
  classical
  obtain ⟨P1, P2, P3, P4, P5⟩ := (adj_cases H U S c).mp hc
  set W := Wt p d a with hW
  let sel : Fin d → Nat := fun b => (if c (Sum.inr (Sum.inr (Sum.inl b))) then 2 * W else 0) +
        ∑ s, if c (Sum.inr (Sum.inr (Sum.inr (b, s)))) then W else 0
  have hsel : ∀ b, 2 * W ≤ sel b := by
    intro b
    simp only [sel, Fintype.sum_bool]
    by_cases hx : c (Sum.inr (Sum.inr (Sum.inl b)))
    · simp only [hx, if_true]; omega
    · have h1 := (P5 b true).resolve_left hx
      have h2 := (P5 b false).resolve_left hx
      simp only [hx, h1, h2, if_true, if_false]; omega
  have hcost := cost_split a U c
  set ports := ∑ i, if c (Sum.inl i) then a i else 0 with hports
  set vpart := ∑ j, ∑ i, if c (Sum.inr (Sum.inl (j, i))) then (if i ∈ U j then a i else 0) else 0
    with hvpart
  have hcost' : cost a U c = ports + vpart + ∑ b, sel b := hcost
  have hselsum : 2 * W * d ≤ ∑ b, sel b := by
    have := Finset.sum_le_sum (fun b (_ : b ∈ Finset.univ) => hsel b)
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at this
    linarith
  have hLports : ∀ L : Finset (Fin p), (∀ i ∈ L, c (Sum.inl i)) → L.sum a ≤ ports := by
    intro L hL
    rw [hports, ← Finset.sum_filter]
    apply Finset.sum_le_sum_of_subset
    intro i hi
    simp [hL i hi]
  have hvl := vfull_lt a U
  by_cases hA : ∃ b s, c (Sum.inr (Sum.inr (Sum.inl b))) ∧ c (Sum.inr (Sum.inr (Sum.inr (b, s))))
  · obtain ⟨b0, s0, hx, hy⟩ := hA
    refine ⟨∅, by simp [Indep], fun L hL _ => ?_⟩
    have h3 : 3 * W ≤ sel b0 := by
      simp only [sel, Fintype.sum_bool]
      cases s0 <;> simp only [hx, hy, if_true] <;> split_ifs <;> omega
    have hbig : 2 * W * d + W ≤ ∑ b, sel b := by
      have := Finset.sum_le_sum (fun b (_ : b ∈ Finset.univ) =>
        (show 2 * W + (if b = b0 then W else 0) ≤ sel b by
          split_ifs with hb
          · subst hb; omega
          · simpa using hsel b))
      rw [Finset.sum_add_distrib, Finset.sum_ite_eq'] at this
      simp only [Finset.mem_univ, if_true, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        smul_eq_mul] at this
      linarith
    have := hLports L hL
    rw [show Kc a U = 2 * W * d + vfull a U from rfl, hcost']
    have : 0 ≤ vpart := Nat.zero_le _
    omega
  · push_neg at hA
    have same : ∀ j i j' i', ¬ c (Sum.inr (Sum.inl (j, i))) → ¬ c (Sum.inr (Sum.inl (j', i'))) →
        j = j' := by
      intro j i j' i' h1 h2
      apply Fin.ext
      apply Nat.eq_of_testBit_eq
      intro m
      by_cases hm : m < d
      · have key : ∀ (j j' : Fin (2^d)) i i', ¬ c (Sum.inr (Sum.inl (j, i))) →
            ¬ c (Sum.inr (Sum.inl (j', i'))) → j.val.testBit m = true →
            j'.val.testBit m = false → False := by
          intro j j' i i' h1 h2 hb hb'
          have hx := (P3 ⟨m, hm⟩ j i hb).resolve_right h1
          have hy := (P4 ⟨m, hm⟩ (if i' ∈ S then false else true) j' i' hb'
            (by by_cases hi : i' ∈ S <;> simp [hi])).resolve_right h2
          exact hA ⟨m, hm⟩ _ hx hy
        cases hb : j.val.testBit m <;> cases hb' : j'.val.testBit m
        · rfl
        · exact (key j' j i' i h2 h1 hb' hb).elim
        · exact (key j j' i i' h1 h2 hb hb').elim
        · rfl
      · have hle : 2^d ≤ 2^m := Nat.pow_le_pow_right (by norm_num) (by omega)
        rw [Nat.testBit_eq_false_of_lt (lt_of_lt_of_le j.isLt hle),
          Nat.testBit_eq_false_of_lt (lt_of_lt_of_le j'.isLt hle)]
    obtain ⟨j0, hj0⟩ : ∃ j0 : Fin (2^d), ∀ j i, ¬ c (Sum.inr (Sum.inl (j, i))) → j = j0 := by
      by_cases hex : ∃ j i, ¬ c (Sum.inr (Sum.inl (j, i)))
      · obtain ⟨j1, i1, h1⟩ := hex
        exact ⟨j1, fun j i h => same j i j1 i1 h h1⟩
      · push_neg at hex
        exact ⟨⟨0, by positivity⟩, fun j i h => absurd (hex j i) h⟩
    let J := Finset.univ.filter (fun i => i ∈ U j0 ∧ ¬ c (Sum.inr (Sum.inl (j0, i))))
    have hJ : Indep H J := by
      intro e he
      by_contra hcon
      push_neg at hcon
      simp only [J, Finset.mem_filter, Finset.mem_univ, true_and] at hcon
      rcases P2 j0 e.1 e.2 he hcon.1.1 hcon.2.1 with h | h
      · exact hcon.1.2 h
      · exact hcon.2.2 h
    have hJc : ∀ i ∈ J, c (Sum.inl i) := by
      intro i hi
      simp only [J, Finset.mem_filter, Finset.mem_univ, true_and] at hi
      exact (P1 j0 i).resolve_right hi.2
    have hvf : vfull a U ≤ vpart + J.sum a := by
      unfold vfull
      have hJs : J.sum a = ∑ j : Fin (2^d), ∑ i : Fin p,
          if j = j0 then (if i ∈ U j0 ∧ ¬ c (Sum.inr (Sum.inl (j0, i))) then a i else 0) else 0 := by
        rw [sum_swap_single, Finset.sum_filter]
      rw [hJs, hvpart, ← Finset.sum_add_distrib]
      apply Finset.sum_le_sum; intro j _
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_le_sum; intro i _
      by_cases hcv : c (Sum.inr (Sum.inl (j, i)))
      · simp only [hcv, if_true]; omega
      · have := hj0 j i hcv
        subst this
        by_cases hu : i ∈ U j <;> simp [hu, hcv]
    refine ⟨J, hJ, fun L hL hLJ => ?_⟩
    have hLJ' : L.sum a + J.sum a ≤ ports := by
      rw [← Finset.sum_union (Finset.disjoint_left.mpr (fun i hi hj => hLJ i hi hj))]
      apply hLports
      intro i hi
      rcases Finset.mem_union.mp hi with h | h
      · exact hL i h
      · exact hJc i h
    rw [show Kc a U = 2 * W * d + vfull a U from rfl, hcost']
    omega

def cUp {p d : Nat} (J L : Finset (Fin p)) (j0 : Fin (2^d)) : Vt p d → Prop
  | Sum.inl i => i ∈ J ∨ i ∈ L
  | Sum.inr (Sum.inl (j, i)) => ¬ (j = j0 ∧ i ∈ J)
  | Sum.inr (Sum.inr (Sum.inl b)) => j0.val.testBit b.val = true
  | Sum.inr (Sum.inr (Sum.inr (b, _))) => j0.val.testBit b.val = false

theorem upper {p d : Nat} (a : Fin p → Nat) (H : Finset (Fin p × Fin p))
    (U : Fin (2^d) → Finset (Fin p)) (S : Finset (Fin p)) (J L : Finset (Fin p))
    (j0 : Fin (2^d)) (hJ : Indep H J) (hJU : J ⊆ U j0) :
    (∀ u v, Adj H U S u v → cUp J L j0 u ∨ cUp J L j0 v) ∧
    (∀ i, i ∈ J ∨ i ∈ L → cUp J L j0 (Sum.inl i)) ∧
    cost a U (cUp J L j0) ≤ Kc a U + L.sum a := by
  classical
  refine ⟨(adj_cases H U S _).mpr ⟨?_, ?_, ?_, ?_, ?_⟩, fun i h => h, ?_⟩
  · intro j i
    simp only [cUp]
    by_cases h : j = j0 ∧ i ∈ J
    · left; left; exact h.2
    · right; exact h
  · intro j i k hik _ _
    simp only [cUp]
    rcases hJ _ hik with h | h
    · left; exact fun h' => h h'.2
    · right; exact fun h' => h h'.2
  · intro b j i hb
    simp only [cUp]
    by_cases h : j = j0
    · subst h; left; exact hb
    · right; exact fun h' => h h'.1
  · intro b s j i hb _
    simp only [cUp]
    by_cases h : j = j0
    · subst h; left; exact hb
    · right; exact fun h' => h h'.1
  · intro b s
    simp only [cUp]
    cases (j0.val.testBit b.val) <;> simp
  · rw [cost_split]
    set W := Wt p d a
    have h1 : (∑ i, if cUp J L j0 (Sum.inl i) then a i else 0) ≤ J.sum a + L.sum a := by
      calc (∑ i, if cUp J L j0 (Sum.inl i) then a i else 0)
          ≤ ∑ i, ((if i ∈ J then a i else 0) + (if i ∈ L then a i else 0)) := by
            apply Finset.sum_le_sum; intro i _
            simp only [cUp]
            by_cases g1 : i ∈ J <;> by_cases g2 : i ∈ L <;> simp [g1, g2]
        _ = J.sum a + L.sum a := by rw [Finset.sum_add_distrib, ← sum_ind, ← sum_ind]
    have h2 : (∑ j, ∑ i, if cUp J L j0 (Sum.inr (Sum.inl (j, i))) then
        (if i ∈ U j then a i else 0) else 0) + J.sum a ≤ vfull a U := by
      have hJs : J.sum a = ∑ j : Fin (2^d), ∑ i : Fin p,
          if j = j0 then (if i ∈ J then a i else 0) else 0 := by
        rw [sum_swap_single, ← sum_ind]
      rw [hJs, ← Finset.sum_add_distrib]
      unfold vfull
      apply Finset.sum_le_sum; intro j _
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_le_sum; intro i _
      simp only [cUp]
      by_cases hj : j = j0 <;> by_cases hi : i ∈ J
      · subst hj; simp [hi, hJU hi]
      · simp [hj, hi]
      · simp [hj]
      · simp [hj]
    have h3 : (∑ b : Fin d, ((if cUp J L j0 (Sum.inr (Sum.inr (Sum.inl b))) then 2 * W else 0) +
        ∑ s : Bool, if cUp J L j0 (Sum.inr (Sum.inr (Sum.inr (b, s)))) then W else 0))
          ≤ 2 * W * d := by
      have : ∀ b : Fin d, ((if cUp J L j0 (Sum.inr (Sum.inr (Sum.inl b))) then 2 * W else 0) +
          ∑ s : Bool, if cUp J L j0 (Sum.inr (Sum.inr (Sum.inr (b, s)))) then W else 0) ≤ 2 * W := by
        intro b
        simp only [cUp, Fintype.sum_bool]
        by_cases hb : j0.val.testBit b.val = true
        · simp [hb]
        · have hb' : j0.val.testBit b.val = false := by simpa using hb
          simp [hb']; omega
      have := Finset.sum_le_sum (fun b (_ : b ∈ Finset.univ) => this b)
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at this
      linarith
    rw [show Kc a U = 2 * W * d + vfull a U from rfl]
    omega

def side {p d : Nat} (S : Finset (Fin p)) : Vt p d → Prop
  | Sum.inl i => i ∉ S
  | Sum.inr (Sum.inl (_, i)) => i ∈ S
  | Sum.inr (Sum.inr (Sum.inl _)) => False
  | Sum.inr (Sum.inr (Sum.inr (_, s))) => s = true

theorem adj_irrefl {p d : Nat} (H : Finset (Fin p × Fin p)) (hH : ∀ e ∈ H, e.1 < e.2)
    (U : Fin (2^d) → Finset (Fin p)) (S : Finset (Fin p)) (u : Vt p d) : ¬ Adj H U S u u := by
  rcases u with i | ⟨j, i⟩ | b | ⟨b, s⟩ <;> simp only [Adj, not_false_eq_true]
  intro h
  exact lt_irrefl _ (hH _ h.2.1)

theorem adj_side {p d : Nat} (H : Finset (Fin p × Fin p))
    (U : Fin (2^d) → Finset (Fin p)) (S : Finset (Fin p)) (hU : ∀ j, Bip H (U j) S)
    (u v : Vt p d) (huv : Adj H U S u v) (hu : ∀ b, u ≠ Sum.inr (Sum.inr (Sum.inl b)))
    (hv : ∀ b, v ≠ Sum.inr (Sum.inr (Sum.inl b))) : (side S u ↔ ¬ side S v) := by
  rcases u with i | ⟨j, i⟩ | b | ⟨b, s⟩ <;> rcases v with i' | ⟨j', i'⟩ | b' | ⟨b', s'⟩ <;>
    simp only [Adj] at huv
  · subst huv; simp [side]
  · obtain ⟨rfl, hk, hi, hk'⟩ := huv
    have := hU j _ hk hi hk'
    simp only [side]
    tauto
  · exact absurd rfl (hu b)
  · exact absurd rfl (hu b)
  · simp only [side]
    cases s <;> simp_all

theorem pool_of_banks' {p d : Nat} (a : Fin p → Nat)
    (H : Finset (Fin p × Fin p)) (hH : ∀ e ∈ H, e.1 < e.2) (fam : Finset (Finset (Fin p)))
    (hfam1 : ∀ Q ∈ fam, Hits H Q) (hfam2 : ∀ J, Indep H J → ∃ Q ∈ fam, ∀ i ∈ Q, i ∉ J)
    (hB : Banks p d H) :
    ∃ (n K : Nat) (G : Finset (Fin n × Fin n)) (port : Fin p → Fin n) (w : Fin n → Nat),
    (∀ edge ∈ G, edge.1 < edge.2) ∧ Function.Injective port ∧ (∀ i, w (port i) = a i) ∧
    (∃ D S : Finset (Fin n), D.card ≤ d ∧ ∀ g ∈ G, g.1 ∉ D → g.2 ∉ D → (g.1 ∈ S ↔ g.2 ∉ S)) ∧
    (∀ b : Nat, (∃ C, Hits G C ∧ C.sum w ≤ b) ↔ K ≤ b) ∧
    ∀ (t : Nat) (A : Finset (Fin p × Fin t)) (F : Finset (Fin t × Fin t)),
      (∀ edge ∈ F, edge.1 < edge.2) → ∀ b : Nat,
        ((∃ C I, Hits G C ∧ Hits F I ∧ (∀ edge ∈ A, port edge.1 ∈ C ∨ edge.2 ∈ I) ∧
          C.sum w + I.card ≤ K+b) ↔
         ∃ Q ∈ fam, ∃ (L : Finset (Fin p)) (I : Finset (Fin t)), L ⊆ Q ∧ Hits F I ∧
           (∀ edge ∈ A, edge.1 ∈ Q → edge.1 ∈ L ∨ edge.2 ∈ I) ∧ L.sum a + I.card ≤ b) := by
  classical
  obtain ⟨S, U, hU, hcov⟩ := hB
  let e := Fintype.equivFin (Vt p d)
  let n := Fintype.card (Vt p d)
  let srt : Vt p d × Vt p d → Fin n × Fin n := fun uv =>
    if e uv.1 < e uv.2 then (e uv.1, e uv.2) else (e uv.2, e uv.1)
  let G : Finset (Fin n × Fin n) :=
    (Finset.univ.filter (fun uv : Vt p d × Vt p d => Adj H U S uv.1 uv.2)).image srt
  have hG : ∀ g, g ∈ G ↔ ∃ u v, Adj H U S u v ∧ srt (u, v) = g := by
    intro g
    simp only [G, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Prod.exists]
  let w : Fin n → Nat := fun x => wV a U (e.symm x)
  let port : Fin p → Fin n := fun i => e (Sum.inl i)
  have hits_iff : ∀ C : Finset (Fin n), Hits G C ↔ ∀ u v, Adj H U S u v → e u ∈ C ∨ e v ∈ C := by
    intro C
    constructor
    · intro hC u v huv
      have := hC (srt (u, v)) ((hG _).mpr ⟨u, v, huv, rfl⟩)
      simp only [srt] at this
      split_ifs at this <;> tauto
    · intro h g hg
      obtain ⟨u, v, huv, rfl⟩ := (hG g).mp hg
      have := h u v huv
      simp only [srt]
      split_ifs <;> tauto
  have hsum : ∀ C : Finset (Fin n), C.sum w = cost a U (fun v => e v ∈ C) := by
    intro C
    rw [sum_ind, cost, ← Equiv.sum_comp e]
    refine Finset.sum_congr rfl (fun v _ => ?_)
    by_cases h : e v ∈ C <;> simp [h, w]
  have realize : ∀ c : Vt p d → Prop, (∀ u v, Adj H U S u v → c u ∨ c v) →
      ∃ C : Finset (Fin n), Hits G C ∧ (∀ v, e v ∈ C ↔ c v) ∧ C.sum w = cost a U c := by
    intro c hc
    refine ⟨Finset.univ.filter (fun x => c (e.symm x)), ?_, ?_, ?_⟩
    · rw [hits_iff]; intro u v huv; simpa only [Finset.mem_filter, Finset.mem_univ, true_and, Equiv.symm_apply_apply] using hc u v huv
    · intro v; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Equiv.symm_apply_apply]
    · rw [hsum]
      congr 1
      funext v
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Equiv.symm_apply_apply]
  refine ⟨n, Kc a U, G, port, w, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro g hg
    obtain ⟨u, v, huv, rfl⟩ := (hG g).mp hg
    have hne : e u ≠ e v := fun h => adj_irrefl H hH U S u (by rw [e.injective h] at huv ⊢; exact huv)
    simp only [srt]
    split_ifs with h
    · exact h
    · exact lt_of_le_of_ne (not_lt.mp h) (Ne.symm hne)
  · intro i i' h
    have := e.injective h
    simpa using this
  · intro i
    simp [w, port, wV]
  · refine ⟨Finset.univ.image (fun b : Fin d => e (Sum.inr (Sum.inr (Sum.inl b)))),
      Finset.univ.filter (fun x => side S (e.symm x)), ?_, ?_⟩
    · exact Finset.card_image_le.trans (by simp)
    · intro g hg h1 h2
      obtain ⟨u, v, huv, rfl⟩ := (hG g).mp hg
      have hu : ∀ b, u ≠ Sum.inr (Sum.inr (Sum.inl b)) := by
        intro b hb
        subst hb
        simp only [srt] at h1 h2
        split_ifs at h1 h2 <;> simp at h1 h2
      have hv : ∀ b, v ≠ Sum.inr (Sum.inr (Sum.inl b)) := by
        intro b hb
        subst hb
        simp only [srt] at h1 h2
        split_ifs at h1 h2 <;> simp at h1 h2
      have := adj_side H U S hU u v huv hu hv
      simp only [srt]
      split_ifs <;> simp only [Finset.mem_filter, Finset.mem_univ, true_and, Equiv.symm_apply_apply] <;> tauto
  · intro b
    constructor
    · rintro ⟨C, hC, hCb⟩
      obtain ⟨J, -, hJ⟩ := lower a H U S _ ((hits_iff C).mp hC)
      have := hJ ∅ (by simp) (by simp)
      rw [hsum] at hCb
      simp at this
      omega
    · intro hb
      obtain ⟨hc1, -, hc3⟩ := upper a H U S ∅ ∅ ⟨0, by positivity⟩ (by simp [Indep]) (by simp)
      obtain ⟨C, hC, -, hCs⟩ := realize _ hc1
      refine ⟨C, hC, ?_⟩
      rw [hCs]; simp only [Finset.sum_empty, add_zero] at hc3; omega
  · intro t A F _ b
    constructor
    · rintro ⟨C, I, hC, hF, hA, hc⟩
      obtain ⟨J, hJi, hJ⟩ := lower a H U S _ ((hits_iff C).mp hC)
      obtain ⟨Q, hQ, hQJ⟩ := hfam2 J hJi
      refine ⟨Q, hQ, Q.filter (fun i => port i ∈ C), I, Finset.filter_subset _ _, hF, ?_, ?_⟩
      · intro ed hed hQ'
        rcases hA ed hed with h | h
        · left; exact Finset.mem_filter.mpr ⟨hQ', h⟩
        · right; exact h
      · have := hJ (Q.filter (fun i => port i ∈ C))
          (fun i hi => (Finset.mem_filter.mp hi).2)
          (fun i hi => hQJ i (Finset.mem_filter.mp hi).1)
        rw [hsum] at hc
        omega
    · rintro ⟨Q, hQ, L, I, hLQ, hF, hA, hc⟩
      let J := Finset.univ.filter (fun i => i ∉ Q)
      have hJi : Indep H J := by
        intro ed hed
        rcases hfam1 Q hQ ed hed with h | h
        · left; simp [J, h]
        · right; simp [J, h]
      obtain ⟨j0, hj0⟩ := hcov J hJi
      obtain ⟨hc1, hc2, hc3⟩ := upper a H U S J L j0 hJi hj0
      obtain ⟨C, hC, hCm, hCs⟩ := realize _ hc1
      refine ⟨C, I, hC, hF, ?_, ?_⟩
      · intro ed hed
        by_cases hq : ed.1 ∈ Q
        · rcases hA ed hed hq with h | h
          · left; exact (hCm _).mpr (hc2 _ (Or.inr h))
          · right; exact h
        · left; exact (hCm _).mpr (hc2 _ (Or.inl (by simp [J, hq])))
      · rw [hCs]; omega

theorem pool_of_banks {p d : Nat} (a : Fin p → Nat) (ha : ∀ i, 0 < a i)
    (H : Finset (Fin p × Fin p)) (hH : ∀ e ∈ H, e.1 < e.2) (fam : Finset (Finset (Fin p)))
    (hfam1 : ∀ Q ∈ fam, Hits H Q) (hfam2 : ∀ J, Indep H J → ∃ Q ∈ fam, ∀ i ∈ Q, i ∉ J)
    (hB : Banks p d H) :
    ∃ (n K : Nat) (G : Finset (Fin n × Fin n)) (port : Fin p → Fin n) (w : Fin n → Nat),
    (∀ edge ∈ G, edge.1 < edge.2) ∧ Function.Injective port ∧ (∀ i, w (port i) = a i) ∧
    (∃ D S : Finset (Fin n), D.card ≤ d ∧ ∀ g ∈ G, g.1 ∉ D → g.2 ∉ D → (g.1 ∈ S ↔ g.2 ∉ S)) ∧
    (∀ b : Nat, (∃ C, Hits G C ∧ C.sum w ≤ b) ↔ K ≤ b) ∧
    ∀ (t : Nat) (A : Finset (Fin p × Fin t)) (F : Finset (Fin t × Fin t)),
      (∀ edge ∈ F, edge.1 < edge.2) → ∀ b : Nat,
        ((∃ C I, Hits G C ∧ Hits F I ∧ (∀ edge ∈ A, port edge.1 ∈ C ∨ edge.2 ∈ I) ∧
          C.sum w + I.card ≤ K+b) ↔
         ∃ Q ∈ fam, ∃ (L : Finset (Fin p)) (I : Finset (Fin t)), L ⊆ Q ∧ Hits F I ∧
           (∀ edge ∈ A, edge.1 ∈ Q → edge.1 ∈ L ∨ edge.2 ∈ I) ∧ L.sum a + I.card ≤ b) := by
  exact pool_of_banks' a H hH fam hfam1 hfam2 hB

end PEqualNP.Outside.L_lib_1697

theorem PEqualNP.Outside.L_lib_1697 :
letI : ∀ P : Prop, Decidable P := Classical.propDecidable
∀ (p d : Nat) (a : Fin p → Nat), (∀ i, 0 < a i) →
let hits := fun {n : Nat} (G : Finset (Fin n × Fin n)) (C : Finset (Fin n)) =>
  ∀ edge ∈ G, edge.1 ∈ C ∨ edge.2 ∈ C
let bipOn := fun {n : Nat} (G : Finset (Fin n × Fin n)) (U S : Finset (Fin n)) =>
  ∀ edge ∈ G, edge.1 ∈ U → edge.2 ∈ U → (edge.1 ∈ S ↔ edge.2 ∉ S)
let pool := fun (fam : Finset (Finset (Fin p))) (bounded : Bool) =>
  ∃ (n K : Nat) (G : Finset (Fin n × Fin n)) (port : Fin p → Fin n) (w : Fin n → Nat),
    (∀ edge ∈ G, edge.1 < edge.2) ∧ Function.Injective port ∧ (∀ i, w (port i) = a i) ∧
    (bounded = true → n ≤ 5*d+4*p+2+(3*(p+(p*p)/4)+1)*2^d) ∧
    (∃ D S : Finset (Fin n), D.card ≤ d ∧ bipOn G (Finset.univ \ D) S) ∧
    (∀ b : Nat, (∃ C, hits G C ∧ C.sum w ≤ b) ↔ K ≤ b) ∧
    ∀ (t : Nat) (A : Finset (Fin p × Fin t)) (F : Finset (Fin t × Fin t)),
      (∀ edge ∈ F, edge.1 < edge.2) → ∀ b : Nat,
        ((∃ C I, hits G C ∧ hits F I ∧ (∀ edge ∈ A, port edge.1 ∈ C ∨ edge.2 ∈ I) ∧
          C.sum w + I.card ≤ K+b) ↔
         ∃ Q ∈ fam, ∃ (L : Finset (Fin p)) (I : Finset (Fin t)), L ⊆ Q ∧ hits F I ∧
           (∀ edge ∈ A, edge.1 ∈ Q → edge.1 ∈ L ∨ edge.2 ∈ I) ∧ L.sum a + I.card ≤ b)
∀ H : Finset (Fin p × Fin p), (∀ edge ∈ H, edge.1 < edge.2) →
  let allSets := (Finset.univ : Finset (Finset (Fin p)))
  let fam := allSets.filter (fun C => hits H C ∧ ∀ i ∈ C, ¬ hits H (C.erase i))
  let independent := fun (I : Finset (Fin p)) => ∀ edge ∈ H, edge.1 ∉ I ∨ edge.2 ∉ I
  let banks :=
    ∃ (S : Finset (Fin p)) (U : Fin (2^d) → Finset (Fin p)),
      (∀ j, bipOn H (U j) S) ∧ ∀ I : Finset (Fin p), independent I → ∃ j, I ⊆ U j
  (pool fam false ↔ banks) ∧
  ((∃ D S : Finset (Fin p), D.card ≤ d ∧ bipOn H (Finset.univ \ D) S) → banks) ∧
  (∀ (k : Nat) (parts : Fin k → Finset (Fin p)),
    (∀ i j, i ≠ j → Disjoint (parts i) (parts j)) →
    (∀ i j, i ≠ j → ∀ edge ∈ H, edge.1 ∈ parts i → edge.2 ∉ parts j) →
    (∀ i, ¬ ∃ S : Finset (Fin p), bipOn H (parts i) S) → banks → k ≤ d) ∧
  (banks → ∃ color : Fin p → Fin (2^(d+1)), ∀ edge ∈ H, color edge.1 ≠ color edge.2) ∧
  (∀ (r : Nat) (part : Fin p → Fin r), Function.Surjective part →
    (∀ i k : Fin p, i < k → ((i,k) ∈ H ↔ part i ≠ part k)) → (banks ↔ r ≤ 2^(d+1))) := by
  letI : ∀ P : Prop, Decidable P := Classical.propDecidable
  intro p d a ha hits bipOn pool H hH allSets fam independent banks
  have hfam1 : ∀ Q ∈ fam, PEqualNP.Outside.L_lib_1697.Hits H Q :=
    fun Q hQ => (Finset.mem_filter.mp hQ).2.1
  have hfam2 : ∀ J, PEqualNP.Outside.L_lib_1697.Indep H J → ∃ Q ∈ fam, ∀ i ∈ Q, i ∉ J :=
    fun J hJ => PEqualNP.Outside.L_lib_1697.fam2_lemma H J hJ
  refine ⟨⟨?_, ?_⟩, ?_, ?_, ?_, ?_⟩
  · rintro ⟨n, K, G, port, w, -, -, -, -, ⟨D, S, hD, hb⟩, hK, hpr⟩
    have hK' : ∀ C, PEqualNP.Outside.L_lib_1697.Hits G C → K ≤ C.sum w :=
      fun C hC => (hK (C.sum w)).mp ⟨C, hC, le_refl _⟩
    exact PEqualNP.Outside.L_lib_1697.banks_of_gadget H G port w D S hD
      (fun g hg h1 h2 => hb g hg (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, h1⟩)
        (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, h2⟩)) hK'
      (PEqualNP.Outside.L_lib_1697.hZ_of_probe a ha H fam hfam1 hfam2 G port w hK' hpr)
  · intro hB
    obtain ⟨n, K, G, port, w, h1, h2, h3, ⟨D, S, hD, hb⟩, hK, hpr⟩ :=
      PEqualNP.Outside.L_lib_1697.pool_of_banks a ha H hH fam hfam1 hfam2 hB
    exact ⟨n, K, G, port, w, h1, h2, h3, fun h => absurd h Bool.false_ne_true,
      ⟨D, S, hD, fun g hg g1 g2 => hb g hg (Finset.mem_sdiff.mp g1).2 (Finset.mem_sdiff.mp g2).2⟩,
      hK, hpr⟩
  · rintro ⟨D, S, hD, hb⟩
    exact PEqualNP.Outside.L_lib_1697.oct_banks H D S hD
      (fun e he h1 h2 => hb e he (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, h1⟩)
        (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, h2⟩))
  · intro k parts _ hanti hnb hB
    exact PEqualNP.Outside.L_lib_1697.parts_le H hH parts hanti hnb hB
  · exact PEqualNP.Outside.L_lib_1697.color_of_banks H hH
  · intro r part hs hp
    exact PEqualNP.Outside.L_lib_1697.multi H hH part hs hp
