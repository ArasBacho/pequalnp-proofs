import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_3085

open Finset

theorem perm_fix {q : ℕ} (σ : Equiv.Perm (Fin q)) (O : Finset (Fin q)) (hO : q ≤ O.card + 1)
    (h : ∀ z ∈ O, σ z = z) (z : Fin q) : σ z = z := by
  classical
  by_contra hz
  have h1 : z ∉ O := fun hm => hz (h z hm)
  have h2 : σ z ∉ O := fun hm => hz (σ.injective (h _ hm))
  have hsub : ({z, σ z} : Finset (Fin q)) ⊆ Finset.univ \ O := by
    intro x hx
    simp only [mem_insert, mem_singleton] at hx
    rcases hx with rfl | rfl <;> simp [h1, h2]
  have := Finset.card_le_card hsub
  rw [Finset.card_pair (Ne.symm hz), Finset.card_univ_sdiff, Fintype.card_fin] at this
  omega

theorem witness {q n m t : ℕ} (E : Finset (Fin n × Fin n)) (block : Fin n → Fin m)
    (c : Fin n → Fin q)
    (hE : ∀ e ∈ E, block e.1 = block e.2 ∧ c e.1 ≠ c e.2)
    (hout : ∀ i, ∃ O : Finset (Fin q), q ≤ O.card + 1 ∧ ∀ x ∈ O, ∃ v, block v ≠ i ∧ c v = x)
    (H : Finset (Fin t × Fin t)) (X : Finset (Fin n × Fin t)) (a0 : Fin t → Fin q)
    (hsound : ∀ d : Fin n → Fin q, (∀ e ∈ E, d e.1 ≠ d e.2) → (∀ e ∈ H, a0 e.1 ≠ a0 e.2) →
      (∀ e ∈ X, d e.1 ≠ a0 e.2) → ∃ s : Equiv.Perm (Fin q), ∀ v, d v = s (c v))
    (hH0 : ∀ e ∈ H, a0 e.1 ≠ a0 e.2) (hX0 : ∀ e ∈ X, c e.1 ≠ a0 e.2)
    (i : Fin m) (v0 : Fin n) (hv0 : block v0 = i) (y : Fin q) (hy : c v0 ≠ y) :
    ∃ e ∈ X, block e.1 = i ∧ ((c e.1 = c v0 ∧ a0 e.2 = y) ∨ (c e.1 = y ∧ a0 e.2 = c v0)) := by
  classical
  by_contra hno
  push_neg at hno
  let d : Fin n → Fin q := fun v => if block v = i then Equiv.swap (c v0) y (c v) else c v
  have hprop : ∀ e ∈ E, d e.1 ≠ d e.2 := by
    intro e he
    obtain ⟨hb, hc⟩ := hE e he
    simp only [d]
    by_cases h1 : block e.1 = i
    · rw [if_pos h1, if_pos (hb.symm.trans h1)]
      exact fun h => hc ((Equiv.swap (c v0) y).injective h)
    · rw [if_neg h1, if_neg (fun h2 => h1 (hb.trans h2))]
      exact hc
  have hXd : ∀ e ∈ X, d e.1 ≠ a0 e.2 := by
    intro e he
    simp only [d]
    split_ifs with h1
    · intro heq
      rcases eq_or_ne (c e.1) (c v0) with hx | hx
      · rw [hx, Equiv.swap_apply_left] at heq
        exact (hno e he h1).1 hx heq.symm
      · rcases eq_or_ne (c e.1) y with hy' | hy'
        · rw [hy', Equiv.swap_apply_right] at heq
          exact (hno e he h1).2 hy' heq.symm
        · rw [Equiv.swap_apply_of_ne_of_ne hx hy'] at heq
          exact hX0 e he heq
    · exact hX0 e he
  obtain ⟨σ, hσ⟩ := hsound d hprop hH0 hXd
  obtain ⟨O, hOc, hOm⟩ := hout i
  have hfix : ∀ z ∈ O, σ z = z := by
    intro z hz
    obtain ⟨v, hv, rfl⟩ := hOm z hz
    have := hσ v
    simp only [d, if_neg hv] at this
    exact this.symm
  have := hσ v0
  simp only [d, if_pos hv0, Equiv.swap_apply_left] at this
  rw [perm_fix σ O hOc hfix] at this
  exact hy this.symm

theorem block_lb {q n m t : ℕ} (block : Fin n → Fin m) (c : Fin n → Fin q)
    (X : Finset (Fin n × Fin t)) (a0 : Fin t → Fin q) (i : Fin m) (S : Finset (Fin q))
    (hS : ∀ x, x ∈ S ↔ ∃ v, block v = i ∧ c v = x)
    (wit : ∀ v0, block v0 = i → ∀ y, c v0 ≠ y →
      ∃ e ∈ X, block e.1 = i ∧ ((c e.1 = c v0 ∧ a0 e.2 = y) ∨ (c e.1 = y ∧ a0 e.2 = c v0))) :
    S.card * (q - S.card) + Nat.choose S.card 2 ≤ (X.filter (fun e => block e.1 = i)).card := by
  classical
  set Xi := X.filter (fun e => block e.1 = i) with hXi
  set T := Xi.image (fun e => (c e.1, a0 e.2)) with hT
  have hTc : T.card ≤ Xi.card := card_image_le
  have hA : S ×ˢ (univ \ S) ⊆ T := by
    intro p hp
    simp only [mem_product, mem_sdiff, mem_univ, true_and] at hp
    obtain ⟨v0, hv0, hcv⟩ := (hS p.1).1 hp.1
    obtain ⟨e, he, hbe, hor⟩ := wit v0 hv0 p.2 (by
      intro h; apply hp.2; rw [← h, hcv]; exact hp.1)
    rcases hor with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [hT, mem_image]
      exact ⟨e, mem_filter.2 ⟨he, hbe⟩, Prod.ext (h1.trans hcv) h2⟩
    · exfalso
      apply hp.2
      rw [← h1]
      exact (hS _).2 ⟨e.1, hbe, rfl⟩
  set B := T.filter (fun p => p.2 ∈ S) with hB
  have hdisj : Disjoint (S ×ˢ (univ \ S)) B := by
    rw [Finset.disjoint_left]
    intro p hp hpB
    simp only [mem_product, mem_sdiff, mem_univ, true_and] at hp
    exact hp.2 (mem_filter.1 hpB).2
  have hun : S ×ˢ (univ \ S) ∪ B ⊆ T := union_subset hA (filter_subset _ _)
  have h1 := card_le_card hun
  rw [card_union_of_disjoint hdisj, card_product, card_univ_sdiff, Fintype.card_fin] at h1
  have h2 : (S.powersetCard 2).card ≤ B.card := by
    apply card_le_card_of_surjOn (fun p => ({p.1, p.2} : Finset (Fin q)))
    intro U hU
    rw [mem_coe, mem_powersetCard] at hU
    obtain ⟨x, y, hxy, rfl⟩ := card_eq_two.1 hU.2
    have hx : x ∈ S := hU.1 (by simp)
    have hy : y ∈ S := hU.1 (by simp)
    obtain ⟨v0, hv0, hcv⟩ := (hS x).1 hx
    obtain ⟨e, he, hbe, hor⟩ := wit v0 hv0 y (by rw [hcv]; exact hxy)
    rcases hor with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · refine ⟨(x, y), ?_, rfl⟩
      rw [mem_coe, hB, mem_filter, hT, mem_image]
      exact ⟨⟨e, mem_filter.2 ⟨he, hbe⟩, Prod.ext (h1.trans hcv) h2⟩, hy⟩
    · refine ⟨(y, x), ?_, pair_comm _ _⟩
      rw [mem_coe, hB, mem_filter, hT, mem_image]
      exact ⟨⟨e, mem_filter.2 ⟨he, hbe⟩, Prod.ext h1 (h2.trans hcv)⟩, hx⟩
  rw [card_powersetCard] at h2
  omega

theorem lower {q n m t : ℕ} (block : Fin n → Fin m) (c : Fin n → Fin q)
    (X : Finset (Fin n × Fin t)) (a0 : Fin t → Fin q) (S : Fin m → Finset (Fin q))
    (hS : ∀ i x, x ∈ S i ↔ ∃ v, block v = i ∧ c v = x)
    (hne : ∀ i, (S i).Nonempty) (hm : 0 < m)
    (wit : ∀ i v0, block v0 = i → ∀ y, c v0 ≠ y →
      ∃ e ∈ X, block e.1 = i ∧ ((c e.1 = c v0 ∧ a0 e.2 = y) ∨ (c e.1 = y ∧ a0 e.2 = c v0))) :
    (∑ i, ((S i).card * (q - (S i).card) + Nat.choose (S i).card 2) ≤ X.card) ∧
    ((∃ a : Fin q, ∀ i, a ∈ S i) → q ≤ t + 1) ∧ ((¬ ∃ a : Fin q, ∀ i, a ∈ S i) → q ≤ t) := by
  classical
  refine ⟨?_, ?_, ?_⟩
  · rw [card_eq_sum_card_fiberwise (f := fun e : Fin n × Fin t => block e.1) (t := univ)
      (fun _ _ => mem_coe.2 (mem_univ _))]
    exact sum_le_sum (fun i _ => block_lb block c X a0 i (S i) (hS i) (wit i))
  all_goals
    have notI : ∀ y, y ∉ univ.image a0 → ∀ i, y ∈ S i := by
      intro y hy i
      by_contra hyS
      obtain ⟨x, hx⟩ := hne i
      obtain ⟨v0, hv0, hcv⟩ := (hS i x).1 hx
      obtain ⟨e, _, hbe, hor⟩ := wit i v0 hv0 y (by rw [hcv]; rintro rfl; exact hyS hx)
      rcases hor with ⟨_, h2⟩ | ⟨h1, _⟩
      · exact hy (mem_image.2 ⟨e.2, mem_univ _, h2⟩)
      · exact hyS ((hS i y).2 ⟨e.1, hbe, h1⟩)
    have hIt : (univ.image a0).card ≤ t := by
      calc (univ.image a0).card ≤ (univ : Finset (Fin t)).card := card_image_le
        _ = t := by simp
  · intro _
    have hle : (univ \ univ.image a0).card ≤ 1 := by
      rw [card_le_one]
      intro y hy y' hy'
      by_contra hne'
      rw [mem_sdiff] at hy hy'
      have h0 := notI y hy.2 ⟨0, hm⟩
      have h0' := notI y' hy'.2 ⟨0, hm⟩
      obtain ⟨v0, hv0, hcv⟩ := (hS _ y).1 h0
      obtain ⟨e, _, _, hor⟩ := wit _ v0 hv0 y' (by rw [hcv]; exact hne')
      rcases hor with ⟨_, h2⟩ | ⟨_, h2⟩
      · exact hy'.2 (mem_image.2 ⟨e.2, mem_univ _, h2⟩)
      · exact hy.2 (mem_image.2 ⟨e.2, mem_univ _, h2.trans hcv⟩)
    rw [card_univ_sdiff, Fintype.card_fin] at hle
    omega
  · intro hnc
    have hall : univ.image a0 = univ := by
      apply eq_univ_of_forall
      intro y
      by_contra hy
      exact hnc ⟨y, notI y hy⟩
    rw [hall, card_univ, Fintype.card_fin] at hIt
    exact hIt

def rho {q : ℕ} (astar x : Fin q) : ℕ := if x = astar then 0 else x.val + 1

theorem rho_inj {q : ℕ} (astar : Fin q) : Function.Injective (rho astar) := by
  intro x y h
  unfold rho at h
  split_ifs at h with h1 h2 h2
  · rw [h1, h2]
  · exact Fin.ext (by omega)

theorem perm_id_on {q : ℕ} (τ : Equiv.Perm (Fin q)) (S : Finset (Fin q)) (ρ : Fin q → ℕ)
    (hρ : Function.Injective ρ) (hdec : ∀ z ∈ S, τ z ∈ S ∧ ρ (τ z) ≤ ρ z) :
    ∀ x ∈ S, τ x = x := by
  classical
  intro x hx
  set L := S.filter (fun z => ρ z < ρ x) with hL
  have hsub : L.image τ ⊆ L := by
    intro w hw
    rw [mem_image] at hw
    obtain ⟨z, hz, rfl⟩ := hw
    rw [hL, mem_filter] at hz ⊢
    exact ⟨(hdec z hz.1).1, lt_of_le_of_lt (hdec z hz.1).2 hz.2⟩
  have heq : L.image τ = L :=
    eq_of_subset_of_card_le hsub (by rw [card_image_of_injective _ τ.injective])
  by_contra hne
  have hlt : ρ (τ x) < ρ x := lt_of_le_of_ne (hdec x hx).2 (fun h => hne (hρ h))
  have hm : τ x ∈ L.image τ := by
    rw [heq, hL, mem_filter]
    exact ⟨(hdec x hx).1, hlt⟩
  obtain ⟨z, hz, hzx⟩ := mem_image.1 hm
  have := τ.injective hzx
  subst this
  rw [hL, mem_filter] at hz
  exact lt_irrefl _ hz.2

theorem upper {q n m t : ℕ} (E : Finset (Fin n × Fin n)) (block : Fin n → Fin m)
    (c : Fin n → Fin q)
    (hE : ∀ e ∈ E, block e.1 = block e.2 ∧ c e.1 ≠ c e.2)
    (S : Fin m → Finset (Fin q)) (hS : ∀ i x, x ∈ S i ↔ ∃ v, block v = i ∧ c v = x)
    (hrig : ∀ (i : Fin m) (d : Fin n → Fin q), (∀ e ∈ E, block e.1 = i → d e.1 ≠ d e.2) →
      ∃ s : Equiv.Perm (Fin q), ∀ v, block v = i → d v = s (c v))
    (φ : Fin t → Fin q) (hφ : Function.Injective φ) (astar : Fin q)
    (hcov : ∀ y, y ≠ astar → ∃ j, φ j = y)
    (hstar : (¬ ∃ j, φ j = astar) → ∀ i, astar ∈ S i) :
    ∃ (H : Finset (Fin t × Fin t)) (X : Finset (Fin n × Fin t)),
      (∀ e ∈ H, e.1 < e.2) ∧
      X.card ≤ ∑ i, ((S i).card * (q - (S i).card) + Nat.choose (S i).card 2) ∧
      ∀ d : Fin n → Fin q, ((∀ e ∈ E, d e.1 ≠ d e.2) ∧
        ∃ a : Fin t → Fin q, (∀ e ∈ H, a e.1 ≠ a e.2) ∧ ∀ e ∈ X, d e.1 ≠ a e.2) ↔
        ∃ s : Equiv.Perm (Fin q), ∀ v, d v = s (c v) := by
  classical
  set X : Finset (Fin n × Fin t) := univ.filter (fun e =>
    (∀ w, block w = block e.1 → c w = c e.1 → e.1 ≤ w) ∧
    (φ e.2 ∉ S (block e.1) ∨ rho astar (c e.1) < rho astar (φ e.2))) with hX
  set H : Finset (Fin t × Fin t) := univ.filter (fun e => e.1 < e.2) with hH
  refine ⟨H, X, fun e he => (mem_filter.1 he).2, ?_, ?_⟩
  · rw [card_eq_sum_card_fiberwise (f := fun e : Fin n × Fin t => block e.1) (t := univ)
      (fun _ _ => mem_coe.2 (mem_univ _))]
    apply sum_le_sum
    intro i _
    set A := S i ×ˢ (univ \ S i)
    set B := (S i ×ˢ S i).filter (fun p => rho astar p.1 < rho astar p.2)
    have h1 : (X.filter (fun e => block e.1 = i)).card ≤ (A ∪ B).card := by
      apply card_le_card_of_injOn (fun e => (c e.1, φ e.2))
      · intro e he
        rw [mem_coe, mem_filter, hX, mem_filter] at he
        obtain ⟨⟨_, _, hor⟩, hb⟩ := he
        have hce : c e.1 ∈ S i := (hS _ _).2 ⟨e.1, hb, rfl⟩
        rw [mem_coe, mem_union]
        rw [hb] at hor
        by_cases hp : φ e.2 ∈ S i
        · right
          rw [mem_filter, mem_product]
          exact ⟨⟨hce, hp⟩, hor.resolve_left (not_not.2 hp)⟩
        · left
          rw [mem_product, mem_sdiff]
          exact ⟨hce, mem_univ _, hp⟩
      · intro e he e' he' heq
        rw [mem_coe, mem_filter, hX, mem_filter] at he he'
        simp only [Prod.mk.injEq] at heq
        have h1 := he.1.2.1 e'.1 (he'.2.trans he.2.symm) heq.1.symm
        have h2 := he'.1.2.1 e.1 (he.2.trans he'.2.symm) heq.1
        exact Prod.ext (le_antisymm h1 h2) (hφ heq.2)
    have h2 : B.card ≤ ((S i).powersetCard 2).card := by
      apply card_le_card_of_injOn (fun p => ({p.1, p.2} : Finset (Fin q)))
      · intro p hp
        rw [mem_coe, mem_filter, mem_product] at hp
        rw [mem_coe, mem_powersetCard]
        refine ⟨?_, card_pair ?_⟩
        · intro x hx
          simp only [mem_insert, mem_singleton] at hx
          rcases hx with rfl | rfl
          · exact hp.1.1
          · exact hp.1.2
        · intro h; rw [h] at hp; exact lt_irrefl _ hp.2
      · intro p hp p' hp' heq
        rw [mem_coe, mem_filter] at hp hp'
        have hpl := hp.2
        have hpl' := hp'.2
        have e1 : p.1 ∈ ({p'.1, p'.2} : Finset (Fin q)) := by
          rw [← show ({p.1, p.2} : Finset (Fin q)) = {p'.1, p'.2} from heq]; simp
        have e2 : p.2 ∈ ({p'.1, p'.2} : Finset (Fin q)) := by
          rw [← show ({p.1, p.2} : Finset (Fin q)) = {p'.1, p'.2} from heq]; simp
        simp only [mem_insert, mem_singleton] at e1 e2
        rcases e1 with e1 | e1 <;> rcases e2 with e2 | e2
        · rw [e1, e2] at hpl; exact absurd hpl (lt_irrefl _)
        · exact Prod.ext e1 e2
        · rw [e1, e2] at hpl; exact absurd (hpl.trans hpl') (lt_irrefl _)
        · rw [e1, e2] at hpl; exact absurd hpl (lt_irrefl _)
    have h3 := card_union_le A B
    have h4 : A.card = (S i).card * (q - (S i).card) := by
      rw [card_product, card_univ_sdiff, Fintype.card_fin]
    rw [card_powersetCard] at h2
    omega
  · intro d
    constructor
    · rintro ⟨hd, a, haH, haX⟩
      have ainj : Function.Injective a := by
        intro j j' h
        by_contra hne
        rcases lt_or_gt_of_ne hne with hl | hl
        · exact haH (j, j') (by rw [hH, mem_filter]; exact ⟨mem_univ _, hl⟩) h
        · exact haH (j', j) (by rw [hH, mem_filter]; exact ⟨mem_univ _, hl⟩) h.symm
      let z0 : Fin q := if h : ∃ z, ∀ j, a j ≠ z then h.choose else astar
      have hz0 : ∀ y', (¬ ∃ j, φ j = y') → ∀ j, a j ≠ z0 := by
        intro y' hy'
        have hex : ∃ z, ∀ j, a j ≠ z := by
          by_contra hz
          push_neg at hz
          have c1 := Fintype.card_le_of_surjective a hz
          have c2 := Fintype.card_le_of_injective φ hφ
          simp only [Fintype.card_fin] at c1 c2
          have hb : Function.Bijective φ :=
            (Fintype.bijective_iff_injective_and_card φ).2 ⟨hφ, by simp; omega⟩
          exact hy' (hb.2 y')
        simp only [z0, dif_pos hex]
        exact hex.choose_spec
      let f : Fin q → Fin q := fun y => if h : ∃ j, φ j = y then a h.choose else z0
      have finj : Function.Injective f := by
        intro y y' hyy
        by_cases h : ∃ j, φ j = y <;> by_cases h' : ∃ j, φ j = y'
        · simp only [f, dif_pos h, dif_pos h'] at hyy
          have := ainj hyy
          rw [← h.choose_spec, ← h'.choose_spec, this]
        · simp only [f, dif_pos h, dif_neg h'] at hyy
          exact absurd hyy (hz0 y' h' _)
        · simp only [f, dif_neg h, dif_pos h'] at hyy
          exact absurd hyy.symm (hz0 y h _)
        · have e1 : y = astar := by
            by_contra hn; exact h (hcov y hn)
          have e2 : y' = astar := by
            by_contra hn; exact h' (hcov y' hn)
          rw [e1, e2]
      let σ : Equiv.Perm (Fin q) := Equiv.ofBijective f (Finite.injective_iff_bijective.mp finj)
      have hσφ : ∀ j, σ (φ j) = a j := by
        intro j
        have h : ∃ j', φ j' = φ j := ⟨j, rfl⟩
        show f (φ j) = a j
        simp only [f, dif_pos h]
        rw [hφ h.choose_spec]
      refine ⟨σ, fun v => ?_⟩
      obtain ⟨π, hπ⟩ := hrig (block v) d (fun e he _ => hd e he)
      have hcons : ∀ x ∈ S (block v), ∀ j,
          (φ j ∉ S (block v) ∨ rho astar x < rho astar (φ j)) → π x ≠ σ (φ j) := by
        intro x hx j hj
        set F := univ.filter (fun w => block w = block v ∧ c w = x) with hF
        have hFne : F.Nonempty := by
          obtain ⟨w, hw, hcw⟩ := (hS _ _).1 hx
          exact ⟨w, by rw [hF, mem_filter]; exact ⟨mem_univ _, hw, hcw⟩⟩
        obtain ⟨r, hr, hrmin⟩ : ∃ r ∈ F, ∀ w ∈ F, r ≤ w :=
          ⟨F.min' hFne, F.min'_mem hFne, fun w hw => F.min'_le w hw⟩
        rw [hF, mem_filter] at hr
        have hrX : (r, j) ∈ X := by
          rw [hX, mem_filter]
          refine ⟨mem_univ _, ?_, ?_⟩
          · intro w hw hcw
            apply hrmin
            rw [hF, mem_filter]
            exact ⟨mem_univ _, hw.trans hr.2.1, hcw.trans hr.2.2⟩
          · rw [hr.2.1, hr.2.2]; exact hj
        have := haX _ hrX
        simp only at this
        rw [hπ _ hr.2.1, hr.2.2, ← hσφ] at this
        exact this
      have hrange : ∀ y, y ∉ S (block v) → ∃ j, φ j = y := by
        intro y hy
        by_cases hya : y = astar
        · by_contra hno
          rw [hya] at hy hno
          exact hy (hstar hno (block v))
        · exact hcov y hya
      have hsig : ∀ x, σ (σ.symm x) = x := fun x => σ.apply_symm_apply x
      have hdec : ∀ z ∈ S (block v), (σ.symm * π) z ∈ S (block v) ∧
          rho astar ((σ.symm * π) z) ≤ rho astar z := by
        intro z hz
        rw [Equiv.Perm.mul_apply]
        have hin : σ.symm (π z) ∈ S (block v) := by
          by_contra hn
          obtain ⟨j, hj⟩ := hrange _ hn
          apply hcons z hz j (Or.inl (by rw [hj]; exact hn))
          rw [hj, hsig]
        refine ⟨hin, ?_⟩
        by_contra hlt
        push_neg at hlt
        have hna : σ.symm (π z) ≠ astar := by
          intro h
          rw [h] at hlt
          simp [rho] at hlt
        obtain ⟨j, hj⟩ := hcov _ hna
        apply hcons z hz j (Or.inr (by rw [hj]; exact hlt))
        rw [hj, hsig]
      have hcv : c v ∈ S (block v) := (hS _ _).2 ⟨v, rfl, rfl⟩
      have hfx := perm_id_on (σ.symm * π) (S (block v)) (rho astar) (rho_inj astar) hdec (c v) hcv
      rw [Equiv.Perm.mul_apply] at hfx
      rw [hπ v rfl]
      exact (hsig _).symm.trans (congrArg σ hfx)
    · rintro ⟨σ, hσ⟩
      refine ⟨?_, fun j => σ (φ j), ?_, ?_⟩
      · intro e he h
        rw [hσ, hσ e.2] at h
        exact (hE e he).2 (σ.injective h)
      · intro e he h
        rw [hH, mem_filter] at he
        exact ne_of_lt he.2 (hφ (σ.injective h))
      · intro e he h
        rw [hσ] at h
        have := σ.injective h
        rw [hX, mem_filter] at he
        rcases he.2.2 with h1 | h1
        · apply h1
          rw [← this]
          exact (hS _ _).2 ⟨e.1, rfl, rfl⟩
        · rw [this] at h1
          exact lt_irrefl _ h1

end PEqualNP.Outside.L_lib_3085

theorem PEqualNP.Outside.L_lib_3085 :
letI : ∀ P : Prop, Decidable P := Classical.propDecidable
∀ q n m : Nat, 2 ≤ q →
  let Q := Fin q
  let V := Fin n
  let J := Fin m
  ∀ (E : Finset (V × V)) (block : V → J) (c : V → Q),
    let verts := (Finset.univ : Finset V)
    let colors := fun (i : J) => (verts.filter (fun v => block v = i)).image c
    let localOK := fun (i : J) (d : V → Q) =>
      ∀ e ∈ E, block e.1 = i → d e.1 ≠ d e.2
    let feasible := fun (h b : Nat) =>
      ∃ t : Nat, t ≤ h ∧ ∃ (H : Finset (Fin t × Fin t)) (X : Finset (V × Fin t)),
        (∀ e ∈ H, e.1 < e.2) ∧ X.card ≤ b ∧ ∀ d : V → Q,
          ((∀ e ∈ E, d e.1 ≠ d e.2) ∧
            ∃ a : Fin t → Q, (∀ e ∈ H, a e.1 ≠ a e.2) ∧
              ∀ e ∈ X, d e.1 ≠ a e.2) ↔
          ∃ s : Equiv.Perm Q, ∀ v : V, d v = s (c v)
    (∀ e ∈ E, e.1 < e.2 ∧ block e.1 = block e.2 ∧ c e.1 ≠ c e.2) →
    (∀ i : J, q ≤ ((verts.filter (fun v => block v ≠ i)).image c).card + 1) →
    0 < m → (∀ i : J, (colors i).Nonempty) →
    (∀ (i : J) (d : V → Q), localOK i d →
      ∃ s : Equiv.Perm Q, ∀ v : V, block v = i → d v = s (c v)) →
    let s := fun (i : J) => (colors i).card
    let links := (Finset.univ : Finset J).sum (fun i =>
      s i * (q - s i) + Nat.choose (s i) 2)
    let anchors := if ∃ a : Q, ∀ i : J, a ∈ colors i then q-1 else q
    ∀ h b : Nat, (feasible h b ↔ anchors ≤ h ∧ links ≤ b) := by
  intro q n m hq Q V J E block c verts colors localOK feasible hE hout hm hne hrig s links
    anchors h b
  have hS : ∀ i x, x ∈ colors i ↔ ∃ v, block v = i ∧ c v = x := by
    intro i x; simp [colors, verts]
  have hE' : ∀ e ∈ E, block e.1 = block e.2 ∧ c e.1 ≠ c e.2 := fun e he => (hE e he).2
  have hout' : ∀ i, ∃ O : Finset (Fin q), q ≤ O.card + 1 ∧ ∀ x ∈ O, ∃ v, block v ≠ i ∧ c v = x := by
    intro i
    refine ⟨_, hout i, ?_⟩
    intro x hx
    simpa [verts] using hx
  constructor
  · rintro ⟨t, ht, H, X, hH, hXb, hiff⟩
    obtain ⟨-, a0, hH0, hX0⟩ := (hiff c).2 ⟨1, fun v => rfl⟩
    have wit := fun i v0 hv0 y hy =>
      PEqualNP.Outside.L_lib_3085.witness E block c hE' hout' H X a0
        (fun d hd hH hX => (hiff d).1 ⟨hd, a0, hH, hX⟩) hH0 hX0 i v0 hv0 y hy
    obtain ⟨hl, hc1, hc2⟩ := PEqualNP.Outside.L_lib_3085.lower block c X a0 colors hS hne hm wit
    refine ⟨?_, le_trans hl hXb⟩
    simp only [anchors]
    split_ifs with hc
    · have := hc1 hc; omega
    · have := hc2 hc; omega
  · rintro ⟨ha, hl⟩
    simp only [anchors] at ha
    by_cases hc : ∃ a : Fin q, ∀ i, a ∈ colors i
    · rw [if_pos hc] at ha
      obtain ⟨a, ha'⟩ := hc
      have hcard : (Finset.univ.erase a).card = q - 1 := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
      obtain ⟨H, X, hH, hX, hiff⟩ := PEqualNP.Outside.L_lib_3085.upper E block c hE' colors hS hrig
        ((Finset.univ.erase a).orderEmbOfFin hcard) ((Finset.univ.erase a).orderEmbOfFin hcard).injective a
        (fun y hy => by
          have : y ∈ Set.range ((Finset.univ.erase a).orderEmbOfFin hcard) := by
            rw [Finset.range_orderEmbOfFin]; simp [hy]
          exact this)
        (fun _ i => ha' i)
      exact ⟨q-1, ha, H, X, hH, le_trans hX hl, hiff⟩
    · rw [if_neg hc] at ha
      have hcard : (Finset.univ : Finset (Fin q)).card = q := by
        rw [Finset.card_univ, Fintype.card_fin]
      have hall : ∀ y : Fin q, ∃ j, (Finset.univ.orderEmbOfFin hcard) j = y := by
        intro y
        have : y ∈ Set.range (Finset.univ.orderEmbOfFin hcard) := by
          rw [Finset.range_orderEmbOfFin]; simp
        exact this
      obtain ⟨H, X, hH, hX, hiff⟩ := PEqualNP.Outside.L_lib_3085.upper E block c hE' colors hS hrig
        (Finset.univ.orderEmbOfFin hcard) (Finset.univ.orderEmbOfFin hcard).injective ⟨0, by omega⟩
        (fun y _ => hall y) (fun hno => absurd (hall _) hno)
      exact ⟨q, ha, H, X, hH, le_trans hX hl, hiff⟩
