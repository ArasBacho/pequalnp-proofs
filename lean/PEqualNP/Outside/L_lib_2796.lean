import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_2796

abbrev E (n : ℕ) := (Fin n × Fin (n+1)) ⊕ (Fin (n+1) × Fin n)

noncomputable def sgn {n : ℕ} (A : Finset (E n)) (e : E n) : ℤ := @ite _ (e ∈ A) (Classical.propDecidable _) 1 (-1)

def Grad {n : ℕ} (A : Finset (E n)) : Prop :=
  ∃ h : ℕ → ℕ → ℤ,
      (∀ i : Fin n, ∀ j : Fin (n+1), h (i.val+1) j.val - h i.val j.val = sgn A (.inl (i,j))) ∧
      (∀ i : Fin (n+1), ∀ j : Fin n, h i.val (j.val+1) - h i.val j.val = sgn A (.inr (i,j)))

def Loc {n : ℕ} (A : Finset (E n)) : Prop :=
  ∀ i j : Fin n,
    sgn A (.inl (i,j.castSucc)) + sgn A (.inr (i.succ,j)) =
    sgn A (.inr (i.castSucc,j)) + sgn A (.inl (i,j.succ))

theorem grad_to_loc {n : ℕ} (A : Finset (E n)) : Grad A → Loc A := by
  rintro ⟨h, h1, h2⟩ i j
  have a := h1 i j.castSucc
  have b := h2 i.succ j
  have c := h2 i.castSucc j
  have d := h1 i j.succ
  simp only [Fin.val_castSucc, Fin.val_succ] at a b c d
  linarith

noncomputable def cS {n : ℕ} (A : Finset (E n)) (a : ℕ) : ℤ :=
  if ha : a < n then sgn A (.inl (⟨a, ha⟩, 0)) else 0

noncomputable def rS {n : ℕ} (A : Finset (E n)) (i b : ℕ) : ℤ :=
  if h : i < n + 1 ∧ b < n then sgn A (.inr (⟨i, h.1⟩, ⟨b, h.2⟩)) else 0

noncomputable def hgt {n : ℕ} (A : Finset (E n)) (i j : ℕ) : ℤ :=
  (∑ a ∈ Finset.range i, cS A a) + ∑ b ∈ Finset.range j, rS A i b

theorem loc_to_grad {n : ℕ} (A : Finset (E n)) : Loc A → Grad A := by
  intro hL
  refine ⟨hgt A, ?_, ?_⟩
  · intro i j
    obtain ⟨j, hj⟩ := j
    induction j with
    | zero =>
      simp only [hgt, Finset.sum_range_succ, Finset.sum_range_zero, cS, i.isLt, dif_pos]
      simp
    | succ k ih =>
      have ih := ih (by omega)
      have hk : k < n := by omega
      have := hL i ⟨k, hk⟩
      simp only [hgt, Finset.sum_range_succ] at ih ⊢
      have e1 : rS A (i.val + 1) k = sgn A (.inr (i.succ, ⟨k, hk⟩)) := by
        simp only [rS]; rw [dif_pos ⟨by omega, hk⟩]; rfl
      have e2 : rS A i.val k = sgn A (.inr (i.castSucc, ⟨k, hk⟩)) := by
        simp only [rS]; rw [dif_pos ⟨by omega, hk⟩]; rfl
      have e3 : (⟨k, hk⟩ : Fin n).castSucc = ⟨k, by omega⟩ := rfl
      have e4 : (⟨k, hk⟩ : Fin n).succ = ⟨k+1, hj⟩ := rfl
      rw [e3, e4] at this
      rw [e1, e2]
      linarith
  · intro i j
    simp only [hgt, Finset.sum_range_succ, rS]
    rw [dif_pos ⟨i.isLt, j.isLt⟩]
    ring

theorem grad_iff_loc {n : ℕ} (A : Finset (E n)) : Grad A ↔ Loc A :=
  ⟨grad_to_loc A, loc_to_grad A⟩

theorem sq_bal {n : ℕ} (A : Finset (E n)) (e1 e2 e3 e4 : E n) :
    sgn A e1 + sgn A e2 = sgn A e3 + sgn A e4 ↔
      ((e1 ∈ A ↔ e3 ∈ A) ∧ (e2 ∈ A ↔ e4 ∈ A)) ∨ ((e1 ∈ A ↔ e4 ∈ A) ∧ (e2 ∈ A ↔ e3 ∈ A)) := by
  unfold sgn
  by_cases h1 : e1 ∈ A <;> by_cases h2 : e2 ∈ A <;> by_cases h3 : e3 ∈ A <;> by_cases h4 : e4 ∈ A <;>
    simp [h1, h2, h3, h4]

theorem sgn_congr {n : ℕ} {A B : Finset (E n)} {e : E n} (h : e ∈ A ↔ e ∈ B) : sgn A e = sgn B e := by
  unfold sgn
  by_cases hA : e ∈ A
  · rw [if_pos hA, if_pos (h.mp hA)]
  · rw [if_neg hA, if_neg (fun hb => hA (h.mpr hb))]

theorem fin_code {α : Type} [Fintype α] [DecidableEq α] (S : Finset α) (B : ℕ) (hB : 0 < B)
    (ψ : Finset α → Bool × Finset α) (hcard : (S.powerset.image ψ).card ≤ B) :
    ∃ f : Finset α → Fin B, ∀ X X', X ⊆ S → X' ⊆ S → f X = f X' → ψ X = ψ X' := by
  classical
  let T := S.powerset.image ψ
  let eq := T.equivFin
  refine ⟨fun X => if h : ψ X ∈ T then Fin.castLE hcard (eq ⟨ψ X, h⟩) else ⟨0, hB⟩, ?_⟩
  intro X X' hX hX' hf
  have h1 : ψ X ∈ T := Finset.mem_image_of_mem _ (Finset.mem_powerset.mpr hX)
  have h2 : ψ X' ∈ T := Finset.mem_image_of_mem _ (Finset.mem_powerset.mpr hX')
  simp only [h1, h2, dite_true] at hf
  have := eq.injective (Fin.castLE_injective hcard hf)
  simpa using this

theorem codes {α : Type} [Fintype α] [DecidableEq α] (cuts : Finset (Finset α))
    (Q : Finset α → Prop) (B : ℕ) (hB : 0 < B)
    (hc : ∀ S ∈ cuts, ∃ ψ : Finset α → Bool × Finset α, (S.powerset.image ψ).card ≤ B ∧
      ∀ X X', X ⊆ S → X' ⊆ S → ψ X = ψ X' → ∀ Y, Disjoint S Y → (Q (X ∪ Y) ↔ Q (X' ∪ Y))) :
    ∃ (encode : Finset α → Finset α → Fin B) (readout : Finset α → Fin B → Finset α → Prop),
      ∀ S ∈ cuts, ∀ X Y : Finset α, X ⊆ S → Disjoint S Y →
        (Q (X ∪ Y) ↔ readout S (encode S X) Y) := by
  classical
  have hf : ∀ S, ∃ f : Finset α → Fin B, S ∈ cuts → ∀ X X', X ⊆ S → X' ⊆ S → f X = f X' →
      ∀ Y, Disjoint S Y → (Q (X ∪ Y) ↔ Q (X' ∪ Y)) := by
    intro S
    by_cases hS : S ∈ cuts
    · obtain ⟨ψ, hcard, hψ⟩ := hc S hS
      obtain ⟨f, hf⟩ := fin_code S B hB ψ hcard
      exact ⟨f, fun _ X X' hX hX' hXX => hψ X X' hX hX' (hf X X' hX hX' hXX)⟩
    · exact ⟨fun _ => ⟨0, hB⟩, fun h => absurd h hS⟩
  choose f hf using hf
  refine ⟨f, fun S b Y => ∃ X', X' ⊆ S ∧ f S X' = b ∧ Q (X' ∪ Y), ?_⟩
  intro S hS X Y hX hY
  constructor
  · intro hQ; exact ⟨X, hX, rfl, hQ⟩
  · rintro ⟨X', hX', hb, hQ⟩
    exact (hf S hS X X' hX hX' hb.symm Y hY).mpr hQ

def key (n : ℕ) : E n → ℕ
  | .inl (i, j) => i.val * (2*n+1) + n + j.val
  | .inr (i, j) => i.val * (2*n+1) + j.val

theorem divmod_uniq (m a b r s : ℕ) (hr : r < m) (hs : s < m) (h : a*m + r = b*m + s) :
    a = b ∧ r = s := by
  have hm : 0 < m := by omega
  have h1 : (r + a*m) / m = a := by rw [Nat.add_mul_div_right _ _ hm, Nat.div_eq_of_lt hr]; simp
  have h2 : (s + b*m) / m = b := by rw [Nat.add_mul_div_right _ _ hm, Nat.div_eq_of_lt hs]; simp
  have h3 : (r + a*m) % m = r := by rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hr]
  have h4 : (s + b*m) % m = s := by rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hs]
  have e : r + a*m = s + b*m := by omega
  rw [e] at h1 h3
  exact ⟨h1.symm.trans h2, h3.symm.trans h4⟩

theorem key_inj (n : ℕ) : Function.Injective (key n) := by
  intro x y h
  rcases x with ⟨i, j⟩ | ⟨i, j⟩ <;> rcases y with ⟨i', j'⟩ | ⟨i', j'⟩ <;> simp only [key] at h
  · obtain ⟨h1, h2⟩ := divmod_uniq (2*n+1) i i' (n + j) (n + j') (by omega) (by omega) (by omega)
    have : i = i' := Fin.ext h1
    have : j = j' := Fin.ext (by omega)
    subst_vars; rfl
  · have := divmod_uniq (2*n+1) i i' (n + j) j' (by omega) (by omega) (by omega)
    omega
  · have := divmod_uniq (2*n+1) i i' j (n + j') (by omega) (by omega) (by omega)
    omega
  · obtain ⟨h1, h2⟩ := divmod_uniq (2*n+1) i i' j j' (by omega) (by omega) (by omega)
    have : i = i' := Fin.ext h1
    have : j = j' := Fin.ext h2
    subst_vars; rfl

theorem key_lt (n : ℕ) (e : E n) : key n e < (n+1)*(2*n+1) := by
  rcases e with ⟨i, j⟩ | ⟨i, j⟩ <;> simp only [key]
  · have := i.isLt; have := j.isLt
    have : (i.val + 1) * (2*n+1) ≤ n * (2*n+1) := Nat.mul_le_mul_right _ (by omega)
    nlinarith
  · have := i.isLt; have := j.isLt
    have : (i.val + 1) * (2*n+1) ≤ (n+1) * (2*n+1) := Nat.mul_le_mul_right _ (by omega)
    nlinarith

def InnerOK {n : ℕ} (X : Finset (E n)) (t : ℕ) : Prop :=
  ∀ i j : Fin n, (i.val + 1) * (2*n+1) + j.val < t →
    sgn X (.inl (i,j.castSucc)) + sgn X (.inr (i.succ,j)) =
    sgn X (.inr (i.castSucc,j)) + sgn X (.inl (i,j.succ))

theorem sq_keys {n : ℕ} (i j : Fin n) :
    key n (.inl (i,j.castSucc)) = i.val*(2*n+1) + n + j.val ∧
    key n (.inr (i.succ,j)) = i.val*(2*n+1) + (2*n+1) + j.val ∧
    key n (.inr (i.castSucc,j)) = i.val*(2*n+1) + j.val ∧
    key n (.inl (i,j.succ)) = i.val*(2*n+1) + n + j.val + 1 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp only [key, Fin.val_castSucc, Fin.val_succ] <;> ring

theorem prefix_same {n : ℕ} (t : ℕ) (X X' Y A A' : Finset (E n))
    (hA : ∀ e, e ∈ A ↔ e ∈ X ∨ e ∈ Y) (hA' : ∀ e, e ∈ A' ↔ e ∈ X' ∨ e ∈ Y)
    (hX : ∀ e ∈ X, key n e < t) (hX' : ∀ e ∈ X', key n e < t) (hY : ∀ e ∈ Y, t ≤ key n e)
    (hF : ∀ e, t ≤ key n e + (2*n+1) → (e ∈ X ↔ e ∈ X'))
    (hbit : InnerOK X t ↔ InnerOK X' t) : Loc A ↔ Loc A' := by

  have inner : ∀ (Z W : Finset (E n)), (∀ e, e ∈ W ↔ e ∈ Z ∨ e ∈ Y) → (∀ e ∈ Z, key n e < t) →
      (Loc W ↔ InnerOK Z t ∧ ∀ i j : Fin n, ¬ (i.val + 1) * (2*n+1) + j.val < t →
        sgn W (.inl (i,j.castSucc)) + sgn W (.inr (i.succ,j)) =
        sgn W (.inr (i.castSucc,j)) + sgn W (.inl (i,j.succ))) := by
    intro Z W hW hZ
    have agree : ∀ i j : Fin n, (i.val + 1) * (2*n+1) + j.val < t →
        ∀ e, key n e ≤ (i.val + 1) * (2*n+1) + j.val → sgn W e = sgn Z e := by
      intro i j hij e he
      apply sgn_congr
      rw [hW]
      constructor
      · rintro (h | h)
        · exact h
        · have := hY e h; omega
      · exact Or.inl
    constructor
    · intro hL
      refine ⟨fun i j hij => ?_, fun i j _ => hL i j⟩
      obtain ⟨k1, k2, k3, k4⟩ := sq_keys i j
      have h := hL i j
      have hr : (i.val + 1) * (2*n+1) = i.val*(2*n+1) + (2*n+1) := by ring
      rwa [agree i j hij _ (by omega), agree i j hij _ (by omega), agree i j hij _ (by omega),
        agree i j hij _ (by omega)] at h
    · rintro ⟨h1, h2⟩ i j
      by_cases hij : (i.val + 1) * (2*n+1) + j.val < t
      · obtain ⟨k1, k2, k3, k4⟩ := sq_keys i j
        have hr : (i.val + 1) * (2*n+1) = i.val*(2*n+1) + (2*n+1) := by ring
        rw [agree i j hij _ (by omega), agree i j hij _ (by omega), agree i j hij _ (by omega),
          agree i j hij _ (by omega)]
        exact h1 i j hij
      · exact h2 i j hij
  rw [inner X A hA hX, inner X' A' hA' hX', hbit]
  apply and_congr_right
  intro _
  apply forall_congr'; intro i; apply forall_congr'; intro j; apply imp_congr_right; intro hij
  obtain ⟨k1, k2, k3, k4⟩ := sq_keys i j
  have hr : (i.val + 1) * (2*n+1) = i.val*(2*n+1) + (2*n+1) := by ring
  have same : ∀ e, t ≤ key n e + (2*n+1) → sgn A e = sgn A' e := by
    intro e he
    apply sgn_congr
    rw [hA, hA', hF e he]
  rw [same _ (by omega), same _ (by omega), same _ (by omega), same _ (by omega)]

noncomputable def pre (n t : ℕ) : Finset (E n) :=
  Finset.univ.filter (fun e => key n e < t)

theorem mem_pre {n t : ℕ} {e : E n} : e ∈ pre n t ↔ key n e < t := by
  simp [pre]

theorem frontier_card (n t : ℕ) (F : Finset (E n))
    (hF : ∀ e ∈ F, key n e < t ∧ t ≤ key n e + (2*n+1)) : F.card ≤ 2*n+1 := by
  have h := Finset.card_le_card_of_injOn (key n) (t := Finset.Ico (t - (2*n+1)) t)
    (fun e he => by
      have := hF e he
      simp only [Finset.coe_Ico, Set.mem_Ico]
      omega)
    (fun a _ b _ hab => key_inj n hab)
  simp only [Nat.card_Ico] at h
  omega

theorem upper (n : ℕ) (hn : 1 ≤ n) : letI : ∀ P : Prop, Decidable P := Classical.propDecidable
  ∃ cuts : Finset (Finset (E n)), Finset.univ ∈ cuts ∧
        (∀ S ∈ cuts, S.Nonempty) ∧
        (∀ S ∈ cuts, ∀ T ∈ cuts, S ⊆ T ∨ T ⊆ S ∨ Disjoint S T) ∧
        (∀ S ∈ cuts, 2 ≤ S.card → ∃ L ∈ cuts, ∃ R ∈ cuts, Disjoint L R ∧ L ∪ R = S) ∧
        ∃ (encode : Finset (E n) → Finset (E n) → Fin (2^(8*n+1)))
          (readout : Finset (E n) → Fin (2^(8*n+1)) → Finset (E n) → Prop),
          ∀ S ∈ cuts, ∀ X Y : Finset (E n), X ⊆ S → Disjoint S Y →
            (Grad (X ∪ Y) ↔ readout S (encode S X) Y) := by
  classical

  let cuts : Finset (Finset (E n)) := Finset.univ.filter
    (fun S => S.Nonempty ∧ ((∃ x, S = {x}) ∨ ∃ t, S = pre n t))
  have hwhole : pre n ((n+1)*(2*n+1)) = Finset.univ := by
    ext e; simp only [mem_pre, Finset.mem_univ, iff_true]; exact key_lt n e
  have hne : (Finset.univ : Finset (E n)).Nonempty := ⟨.inr (0, ⟨0, by omega⟩), Finset.mem_univ _⟩
  have memc : ∀ S, S ∈ cuts ↔ S.Nonempty ∧ ((∃ x, S = {x}) ∨ ∃ t, S = pre n t) := by
    intro S; simp [cuts]
  refine ⟨cuts, ?_, ?_, ?_, ?_, ?_⟩
  · rw [memc]; exact ⟨hne, Or.inr ⟨_, hwhole.symm⟩⟩
  · intro S hS; exact ((memc S).mp hS).1
  · intro S hS T hT
    obtain ⟨_, hshapeS⟩ := (memc S).mp hS
    obtain ⟨_, hshapeT⟩ := (memc T).mp hT
    rcases hshapeS with ⟨x, rfl⟩ | ⟨t, rfl⟩
    · by_cases hx : x ∈ T
      · exact Or.inl (Finset.singleton_subset_iff.mpr hx)
      · exact Or.inr (Or.inr (Finset.disjoint_singleton_left.mpr hx))
    · rcases hshapeT with ⟨x, rfl⟩ | ⟨u, rfl⟩
      · by_cases hx : x ∈ pre n t
        · exact Or.inr (Or.inl (Finset.singleton_subset_iff.mpr hx))
        · exact Or.inr (Or.inr (Finset.disjoint_singleton_right.mpr hx))
      · by_cases htu : t ≤ u
        · left; intro x hx; rw [mem_pre] at hx ⊢; omega
        · right; left; intro x hx; rw [mem_pre] at hx ⊢; omega
  · intro S hS hcard
    obtain ⟨hSn, hshape⟩ := (memc S).mp hS
    obtain ⟨z, hz, hmax⟩ := Finset.exists_max_image S (fun x => key n x) hSn
    have hrem : (S.erase z).Nonempty :=
      (Finset.erase_nonempty hz).mpr (Finset.one_lt_card.mp (by omega))
    have hprefix : S.erase z = pre n (key n z) := by
      rcases hshape with ⟨x, rfl⟩ | ⟨t, hS⟩
      · simp at hcard
      · ext x
        rw [Finset.mem_erase, mem_pre]
        have hzval : key n z < t := by rw [hS, mem_pre] at hz; exact hz
        constructor
        · rintro ⟨hxz, hx⟩
          have hle := hmax x hx
          have hne : key n x ≠ key n z := fun heq => hxz (key_inj n heq)
          omega
        · intro hx
          refine ⟨fun h => by subst h; omega, ?_⟩
          rw [hS, mem_pre]; omega
    refine ⟨S.erase z, ?_, {z}, ?_, ?_, ?_⟩
    · rw [memc]; exact ⟨hrem, Or.inr ⟨_, hprefix⟩⟩
    · rw [memc]; exact ⟨by simp, Or.inl ⟨z, rfl⟩⟩
    · exact Finset.disjoint_singleton_right.mpr (by simp)
    · ext x
      by_cases hx : x = z
      · subst x; simp [hz]
      · simp [hx]
  · have hB : 0 < 2^(8*n+1) := by positivity
    have de : (fun a b : E n => Classical.propDecidable (a = b)) = (fun a b => instDecidableEqSum a b) :=
      Subsingleton.elim _ _
    rw [de]
    apply codes cuts Grad _ hB
    intro S hS
    obtain ⟨_, hshape⟩ := (memc S).mp hS
    rcases hshape with ⟨x, rfl⟩ | ⟨t, rfl⟩
    · refine ⟨fun X => (true, X), ?_, ?_⟩
      · refine (Finset.card_image_le).trans ?_
        rw [Finset.card_powerset, Finset.card_singleton]
        exact Nat.pow_le_pow_right (by norm_num) (by omega)
      · intro X X' _ _ h Y _
        have : X = X' := (Prod.mk.inj h).2
        rw [this]
    · let F := (pre n t).filter (fun e => t ≤ key n e + (2*n+1))
      refine ⟨fun X => (decide (InnerOK X t), X.filter (fun e => t ≤ key n e + (2*n+1))), ?_, ?_⟩
      · have hsub : (pre n t).powerset.image
            (fun X => (decide (InnerOK X t), X.filter (fun e => t ≤ key n e + (2*n+1)))) ⊆
            (Finset.univ : Finset Bool) ×ˢ F.powerset := by
          intro p hp
          obtain ⟨X, hX, rfl⟩ := Finset.mem_image.mp hp
          rw [Finset.mem_powerset] at hX
          refine Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_powerset.mpr ?_⟩
          intro e he
          rw [Finset.mem_filter] at he ⊢
          exact ⟨hX he.1, he.2⟩
        refine (Finset.card_le_card hsub).trans ?_
        rw [Finset.card_product, Finset.card_powerset, Finset.card_univ, Fintype.card_bool]
        have hF : F.card ≤ 2*n+1 := frontier_card n t F (fun e he => by
          rw [Finset.mem_filter, mem_pre] at he; exact he)
        calc 2 * 2^F.card = 2^(F.card + 1) := by ring
          _ ≤ 2^(8*n+1) := Nat.pow_le_pow_right (by norm_num) (by omega)
      · intro X X' hX hX' h Y hY
        obtain ⟨h1, h2⟩ := Prod.mk.inj h
        rw [grad_iff_loc, grad_iff_loc]
        apply prefix_same t X X' Y
        · intro e; exact Finset.mem_union
        · intro e; exact Finset.mem_union
        · intro e he; exact mem_pre.mp (hX he)
        · intro e he; exact mem_pre.mp (hX' he)
        · intro e he
          have : e ∉ pre n t := fun h' => Finset.disjoint_left.mp hY h' he
          rw [mem_pre] at this; omega
        · intro e he
          have := congrArg (fun Z => e ∈ Z) h2
          simp only [Finset.mem_filter, he, and_true] at this
          exact this.to_iff
        · simpa using h1

def inc {n : ℕ} (v : ℕ × ℕ) : E n → Prop
  | .inl (i, j) => v = (i.val, j.val) ∨ v = (i.val + 1, j.val)
  | .inr (i, j) => v = (i.val, j.val) ∨ v = (i.val, j.val + 1)

def far (v w : ℕ × ℕ) : Prop := v.1 + 2 ≤ w.1 ∨ w.1 + 2 ≤ v.1 ∨ v.2 + 2 ≤ w.2 ∨ w.2 + 2 ≤ v.2

def par {n : ℕ} : E n → Prop
  | .inl (i, j) => (i.val + j.val) % 2 = 0
  | .inr (i, j) => (i.val + j.val) % 2 = 0

def D {n : ℕ} (σ : Finset (ℕ × ℕ)) (e : E n) : Prop := ∃ w ∈ σ, inc w e

def Fl {n : ℕ} (S : Finset (E n)) (σ τ : Finset (ℕ × ℕ)) (e : E n) : Prop :=
  (e ∈ S ∧ D σ e) ∨ (e ∉ S ∧ D τ e)

noncomputable def Xs {n : ℕ} (S : Finset (E n)) (σ : Finset (ℕ × ℕ)) : Finset (E n) :=
  @Finset.filter _ (fun e => par e ↔ ¬ D σ e) (Classical.decPred _) S

noncomputable def Ys {n : ℕ} (S : Finset (E n)) (τ : Finset (ℕ × ℕ)) : Finset (E n) :=
  @Finset.filter _ (fun e => e ∉ S ∧ (par e ↔ ¬ D τ e)) (Classical.decPred _) Finset.univ

theorem mem_Xs {n : ℕ} {S : Finset (E n)} {σ : Finset (ℕ × ℕ)} {e : E n} :
    e ∈ Xs S σ ↔ e ∈ S ∧ (par e ↔ ¬ D σ e) := by
  unfold Xs; exact @Finset.mem_filter _ _ (Classical.decPred _) _ _

theorem mem_Ys {n : ℕ} {S : Finset (E n)} {τ : Finset (ℕ × ℕ)} {e : E n} :
    e ∈ Ys S τ ↔ e ∉ S ∧ (par e ↔ ¬ D τ e) := by
  unfold Ys; rw [@Finset.mem_filter _ _ (Classical.decPred _) _ _]; simp

theorem Xs_sub {n : ℕ} (S : Finset (E n)) (σ : Finset (ℕ × ℕ)) : Xs S σ ⊆ S :=
  fun _ h => (mem_Xs.mp h).1

theorem Ys_disj {n : ℕ} (S : Finset (E n)) (τ : Finset (ℕ × ℕ)) : Disjoint S (Ys S τ) :=
  Finset.disjoint_left.mpr fun _ h h' => (mem_Ys.mp h').1 h

theorem mem_XY {n : ℕ} (S : Finset (E n)) (σ τ : Finset (ℕ × ℕ)) (e : E n) :
    e ∈ Xs S σ ∪ Ys S τ ↔ (par e ↔ ¬ Fl S σ τ e) := by
  rw [Finset.mem_union, mem_Xs, mem_Ys]
  unfold Fl
  by_cases h : e ∈ S <;> simp only [h, true_and, false_and, not_true, not_false_eq_true,
    and_false, or_false, false_or, true_and]

def Phi (f1 f2 f3 f4 : Prop) : Prop := ((f1 ↔ f3) ∧ (f2 ↔ f4)) ∨ ((f1 ↔ ¬f4) ∧ (f2 ↔ ¬f3))

theorem sq_crit {n : ℕ} (A : Finset (E n)) (F : E n → Prop) (hA : ∀ e, e ∈ A ↔ (par e ↔ ¬ F e))
    (i j : Fin n) :
    (sgn A (.inl (i,j.castSucc)) + sgn A (.inr (i.succ,j)) =
      sgn A (.inr (i.castSucc,j)) + sgn A (.inl (i,j.succ))) ↔
    Phi (F (.inl (i,j.castSucc))) (F (.inr (i.succ,j))) (F (.inr (i.castSucc,j)))
      (F (.inl (i,j.succ))) := by
  rw [sq_bal, hA, hA, hA, hA]
  have p2 : par (n := n) (.inr (i.succ,j)) ↔ ¬ par (n := n) (.inl (i,j.castSucc)) := by
    simp only [par, Fin.val_succ, Fin.val_castSucc]; omega
  have p3 : par (n := n) (.inr (i.castSucc,j)) ↔ par (n := n) (.inl (i,j.castSucc)) := by
    simp only [par, Fin.val_succ, Fin.val_castSucc]
  have p4 : par (n := n) (.inl (i,j.succ)) ↔ ¬ par (n := n) (.inl (i,j.castSucc)) := by
    simp only [par, Fin.val_succ, Fin.val_castSucc]; omega
  rw [p2, p3, p4]
  unfold Phi
  generalize par (n := n) (.inl (i,j.castSucc)) = P
  generalize F (.inl (i,j.castSucc)) = f1
  generalize F (.inr (i.succ,j)) = f2
  generalize F (.inr (i.castSucc,j)) = f3
  generalize F (.inl (i,j.succ)) = f4
  by_cases hP : P <;> by_cases h1 : f1 <;> by_cases h2 : f2 <;> by_cases h3 : f3 <;>
    by_cases h4 : f4 <;> simp [hP, h1, h2, h3, h4]

theorem D_sq {n : ℕ} (σ : Finset (ℕ × ℕ)) (i j : Fin n) :
    (D σ (.inl (i,j.castSucc)) ↔ (i.val, j.val) ∈ σ ∨ (i.val+1, j.val) ∈ σ) ∧
    (D σ (.inr (i.succ,j)) ↔ (i.val+1, j.val) ∈ σ ∨ (i.val+1, j.val+1) ∈ σ) ∧
    (D σ (.inr (i.castSucc,j)) ↔ (i.val, j.val) ∈ σ ∨ (i.val, j.val+1) ∈ σ) ∧
    (D σ (.inl (i,j.succ)) ↔ (i.val, j.val+1) ∈ σ ∨ (i.val+1, j.val+1) ∈ σ) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
  · simp only [D, inc, Fin.val_succ, Fin.val_castSucc]
    constructor
    · rintro ⟨w, hw, rfl | rfl⟩
      · exact Or.inl hw
      · exact Or.inr hw
    · rintro (h | h)
      · exact ⟨_, h, Or.inl rfl⟩
      · exact ⟨_, h, Or.inr rfl⟩

def Mixed {n : ℕ} (S : Finset (E n)) (v : ℕ × ℕ) : Prop := ∃ i j : Fin n,
  (v = (i.val, j.val) ∧ ((.inl (i,j.castSucc) : E n) ∈ S ↔ (.inr (i.castSucc,j) : E n) ∉ S)) ∨
  (v = (i.val+1, j.val) ∧ ((.inl (i,j.castSucc) : E n) ∈ S ↔ (.inr (i.succ,j) : E n) ∉ S)) ∨
  (v = (i.val, j.val+1) ∧ ((.inr (i.castSucc,j) : E n) ∈ S ↔ (.inl (i,j.succ) : E n) ∉ S)) ∨
  (v = (i.val+1, j.val+1) ∧ ((.inr (i.succ,j) : E n) ∈ S ↔ (.inl (i,j.succ) : E n) ∉ S))

def FarSet (G : Finset (ℕ × ℕ)) : Prop := ∀ v ∈ G, ∀ w ∈ G, v ≠ w → far v w

theorem one_corner {G : Finset (ℕ × ℕ)} (hG : FarSet G) (i j : ℕ) {x y : ℕ × ℕ}
    (hx : x ∈ G) (hy : y ∈ G) (hx1 : x.1 = i ∨ x.1 = i+1) (hx2 : x.2 = j ∨ x.2 = j+1)
    (hy1 : y.1 = i ∨ y.1 = i+1) (hy2 : y.2 = j ∨ y.2 = j+1) : x = y := by
  by_contra h
  have := hG x hx y hy h
  unfold far at this
  omega

theorem Fl_same {n : ℕ} (S : Finset (E n)) (σ : Finset (ℕ × ℕ)) (e : E n) :
    Fl S σ σ e ↔ D σ e := by
  unfold Fl; by_cases h : e ∈ S <;> simp [h]

theorem feas {n : ℕ} (S : Finset (E n)) (G σ : Finset (ℕ × ℕ)) (hG : FarSet G) (hσ : σ ⊆ G) :
    Loc (Xs S σ ∪ Ys S σ) := by
  intro i j
  rw [sq_crit _ (Fl S σ σ) (mem_XY S σ σ), Fl_same, Fl_same, Fl_same, Fl_same]
  obtain ⟨d1, d2, d3, d4⟩ := D_sq σ i j
  rw [d1, d2, d3, d4]
  have u : ∀ x y : ℕ × ℕ, x ≠ y → (x.1 = i.val ∨ x.1 = i.val+1) → (x.2 = j.val ∨ x.2 = j.val+1) →
      (y.1 = i.val ∨ y.1 = i.val+1) → (y.2 = j.val ∨ y.2 = j.val+1) → ¬ (x ∈ σ ∧ y ∈ σ) :=
    fun x y hxy a b c d hh => hxy (one_corner hG i.val j.val (hσ hh.1) (hσ hh.2) a b c d)
  have ne : ∀ a b c d : ℕ, (a, b) ≠ (c, d) ↔ ¬ (a = c ∧ b = d) := by simp
  have ab := u (i.val, j.val) (i.val+1, j.val) ((ne _ _ _ _).mpr (by omega))
    (by simp) (by simp) (by simp) (by simp)
  have ac := u (i.val, j.val) (i.val, j.val+1) ((ne _ _ _ _).mpr (by omega))
    (by simp) (by simp) (by simp) (by simp)
  have ad := u (i.val, j.val) (i.val+1, j.val+1) ((ne _ _ _ _).mpr (by omega))
    (by simp) (by simp) (by simp) (by simp)
  have bc := u (i.val+1, j.val) (i.val, j.val+1) ((ne _ _ _ _).mpr (by omega))
    (by simp) (by simp) (by simp) (by simp)
  have bd := u (i.val+1, j.val) (i.val+1, j.val+1) ((ne _ _ _ _).mpr (by omega))
    (by simp) (by simp) (by simp) (by simp)
  have cd := u (i.val, j.val+1) (i.val+1, j.val+1) ((ne _ _ _ _).mpr (by omega))
    (by simp) (by simp) (by simp) (by simp)
  unfold Phi
  generalize ((i.val, j.val) ∈ σ) = a at *
  generalize ((i.val+1, j.val) ∈ σ) = b at *
  generalize ((i.val, j.val+1) ∈ σ) = c at *
  generalize ((i.val+1, j.val+1) ∈ σ) = d at *
  by_cases ha : a <;> by_cases hb : b <;> by_cases hc : c <;> by_cases hd : d <;> simp_all

theorem infeas {n : ℕ} (S : Finset (E n)) (G σ τ : Finset (ℕ × ℕ)) (hG : FarSet G) (hσ : σ ⊆ G)
    (hτ : τ ⊆ G) (v : ℕ × ℕ) (hv : v ∈ G) (hdiff : v ∈ σ ↔ v ∉ τ) (hm : Mixed S v) :
    ¬ Loc (Xs S σ ∪ Ys S τ) := by
  obtain ⟨i, j, hc⟩ := hm
  intro hL
  have h := (sq_crit _ _ (mem_XY S σ τ) i j).mp (hL i j)
  unfold Fl at h
  obtain ⟨d1, d2, d3, d4⟩ := D_sq σ i j
  obtain ⟨t1, t2, t3, t4⟩ := D_sq τ i j
  rw [d1, d2, d3, d4, t1, t2, t3, t4] at h
  have nin : ∀ x : ℕ × ℕ, x ≠ v → (x.1 = i.val ∨ x.1 = i.val+1) →
      (x.2 = j.val ∨ x.2 = j.val+1) → (v.1 = i.val ∨ v.1 = i.val+1) →
      (v.2 = j.val ∨ v.2 = j.val+1) → x ∉ σ ∧ x ∉ τ := by
    intro x hxv a b c d
    constructor
    · intro hx; exact hxv (one_corner hG i.val j.val (hσ hx) hv a b c d)
    · intro hx; exact hxv (one_corner hG i.val j.val (hτ hx) hv a b c d)
  have ne : ∀ a b c d : ℕ, (a, b) ≠ (c, d) ↔ ¬ (a = c ∧ b = d) := by simp
  unfold Phi at h
  rcases hc with ⟨rfl, hs⟩ | ⟨rfl, hs⟩ | ⟨rfl, hs⟩ | ⟨rfl, hs⟩
  · have hb := nin (i.val+1, j.val) ((ne _ _ _ _).mpr (by omega)) (by simp) (by simp) (by simp) (by simp)
    have hc := nin (i.val, j.val+1) ((ne _ _ _ _).mpr (by omega)) (by simp) (by simp) (by simp) (by simp)
    have hd := nin (i.val+1, j.val+1) ((ne _ _ _ _).mpr (by omega)) (by simp) (by simp) (by simp) (by simp)
    simp only [hb.1, hb.2, hc.1, hc.2, hd.1, hd.2, or_false, false_or, and_false] at h
    generalize ((i.val, j.val) ∈ σ) = a at *
    generalize ((i.val, j.val) ∈ τ) = a' at *
    generalize ((.inl (i,j.castSucc) : E n) ∈ S) = s1 at *
    generalize ((.inr (i.succ,j) : E n) ∈ S) = s2 at *
    generalize ((.inr (i.castSucc,j) : E n) ∈ S) = s3 at *
    generalize ((.inl (i,j.succ) : E n) ∈ S) = s4 at *
    clear * - h hs hdiff
    tauto
  · have hb := nin (i.val, j.val) ((ne _ _ _ _).mpr (by omega)) (by simp) (by simp) (by simp) (by simp)
    have hc := nin (i.val, j.val+1) ((ne _ _ _ _).mpr (by omega)) (by simp) (by simp) (by simp) (by simp)
    have hd := nin (i.val+1, j.val+1) ((ne _ _ _ _).mpr (by omega)) (by simp) (by simp) (by simp) (by simp)
    simp only [hb.1, hb.2, hc.1, hc.2, hd.1, hd.2, or_false, false_or, and_false] at h
    generalize ((i.val+1, j.val) ∈ σ) = a at *
    generalize ((i.val+1, j.val) ∈ τ) = a' at *
    generalize ((.inl (i,j.castSucc) : E n) ∈ S) = s1 at *
    generalize ((.inr (i.succ,j) : E n) ∈ S) = s2 at *
    generalize ((.inr (i.castSucc,j) : E n) ∈ S) = s3 at *
    generalize ((.inl (i,j.succ) : E n) ∈ S) = s4 at *
    clear * - h hs hdiff
    tauto
  · have hb := nin (i.val, j.val) ((ne _ _ _ _).mpr (by omega)) (by simp) (by simp) (by simp) (by simp)
    have hc := nin (i.val+1, j.val) ((ne _ _ _ _).mpr (by omega)) (by simp) (by simp) (by simp) (by simp)
    have hd := nin (i.val+1, j.val+1) ((ne _ _ _ _).mpr (by omega)) (by simp) (by simp) (by simp) (by simp)
    simp only [hb.1, hb.2, hc.1, hc.2, hd.1, hd.2, or_false, false_or, and_false] at h
    generalize ((i.val, j.val+1) ∈ σ) = a at *
    generalize ((i.val, j.val+1) ∈ τ) = a' at *
    generalize ((.inl (i,j.castSucc) : E n) ∈ S) = s1 at *
    generalize ((.inr (i.succ,j) : E n) ∈ S) = s2 at *
    generalize ((.inr (i.castSucc,j) : E n) ∈ S) = s3 at *
    generalize ((.inl (i,j.succ) : E n) ∈ S) = s4 at *
    clear * - h hs hdiff
    tauto
  · have hb := nin (i.val, j.val) ((ne _ _ _ _).mpr (by omega)) (by simp) (by simp) (by simp) (by simp)
    have hc := nin (i.val+1, j.val) ((ne _ _ _ _).mpr (by omega)) (by simp) (by simp) (by simp) (by simp)
    have hd := nin (i.val, j.val+1) ((ne _ _ _ _).mpr (by omega)) (by simp) (by simp) (by simp) (by simp)
    simp only [hb.1, hb.2, hc.1, hc.2, hd.1, hd.2, or_false, false_or, and_false] at h
    generalize ((i.val+1, j.val+1) ∈ σ) = a at *
    generalize ((i.val+1, j.val+1) ∈ τ) = a' at *
    generalize ((.inl (i,j.castSucc) : E n) ∈ S) = s1 at *
    generalize ((.inr (i.succ,j) : E n) ∈ S) = s2 at *
    generalize ((.inr (i.castSucc,j) : E n) ∈ S) = s3 at *
    generalize ((.inl (i,j.succ) : E n) ∈ S) = s4 at *
    clear * - h hs hdiff
    tauto

theorem fool {n : ℕ} (S : Finset (E n)) (G : Finset (ℕ × ℕ)) (hG : FarSet G)
    (hmix : ∀ v ∈ G, Mixed S v) (B : ℕ) (enc : Finset (E n) → Fin B)
    (rd : Fin B → Finset (E n) → Prop)
    (h : ∀ X Y : Finset (E n), X ⊆ S → Disjoint S Y → (Grad (X ∪ Y) ↔ rd (enc X) Y)) :
    2 ^ G.card ≤ B := by
  classical
  have hinj : Set.InjOn (fun σ => enc (Xs S σ)) (G.powerset : Set (Finset (ℕ × ℕ))) := by
    intro σ hσ τ hτ heq
    simp only [Finset.coe_powerset, Set.mem_preimage, Set.mem_powerset_iff,
      Finset.coe_subset] at hσ hτ
    by_contra hne
    have : ∃ v, (v ∈ σ ↔ v ∉ τ) := by
      by_contra hall
      apply hne
      ext v
      by_contra hh
      exact hall ⟨v, by tauto⟩
    obtain ⟨v, hv⟩ := this
    have hvG : v ∈ G := by
      by_cases h1 : v ∈ σ
      · exact hσ h1
      · exact hτ (by tauto)
    have a := (h (Xs S σ) (Ys S σ) (Xs_sub S σ) (Ys_disj S σ)).mp
      ((grad_iff_loc _).mpr (feas S G σ hG hσ))
    simp only at heq
    rw [heq, ← h (Xs S τ) (Ys S σ) (Xs_sub S τ) (Ys_disj S σ), grad_iff_loc] at a
    exact infeas S G τ σ hG hτ hσ v hvG (by tauto) (hmix v hvG) a
  have := Finset.card_le_card_of_injOn (fun σ => enc (Xs S σ))
    (t := (Finset.univ : Finset (Fin B))) (fun _ _ => by simp) hinj
  simpa [Finset.card_powerset] using this

theorem balanced_cut {V : Type} [Fintype V] [DecidableEq V]
    (cuts : Finset (Finset V))
    (hroot : Finset.univ ∈ cuts)
    (hnonempty : ∀ S ∈ cuts, S.Nonempty)
    (hsplit : ∀ S ∈ cuts, 2 ≤ S.card →
      ∃ L ∈ cuts, ∃ R ∈ cuts, Disjoint L R ∧ L ∪ R = S)
    (hsize : 2 ≤ Fintype.card V) :
    ∃ S ∈ cuts, Fintype.card V ≤ 3 * S.card ∧ 3 * S.card ≤ 2 * Fintype.card V := by
  let large := cuts.filter fun S => Fintype.card V ≤ 3 * S.card
  have hlarge : large.Nonempty := by
    refine ⟨Finset.univ, Finset.mem_filter.mpr ⟨hroot, ?_⟩⟩
    simp only [Finset.card_univ]
    omega
  obtain ⟨S, hS, hmin⟩ := large.exists_min_image Finset.card hlarge
  obtain ⟨hScuts, hSbound⟩ := Finset.mem_filter.mp hS
  refine ⟨S, hScuts, hSbound, ?_⟩
  by_contra hupper
  obtain ⟨L, hL, R, hR, hdisjoint, hunion⟩ := hsplit S hScuts (by omega)
  have hcard : L.card + R.card = S.card := by
    rw [← Finset.card_union_of_disjoint hdisjoint, hunion]
  have hLpos : 0 < L.card := Finset.card_pos.mpr (hnonempty L hL)
  have hRpos : 0 < R.card := Finset.card_pos.mpr (hnonempty R hR)
  have hLsmall : ¬ Fintype.card V ≤ 3 * L.card := by
    intro h
    have := hmin L (Finset.mem_filter.mpr ⟨hL, h⟩)
    omega
  have hRsmall : ¬ Fintype.card V ≤ 3 * R.card := by
    intro h
    have := hmin R (Finset.mem_filter.mpr ⟨hR, h⟩)
    omega
  omega

def Pure {n : ℕ} (S : Finset (E n)) (i j : Fin n) : Prop :=
  (((.inl (i,j.castSucc) : E n) ∈ S ↔ (.inr (i.succ,j) : E n) ∈ S) ∧
   ((.inl (i,j.castSucc) : E n) ∈ S ↔ (.inr (i.castSucc,j) : E n) ∈ S) ∧
   ((.inl (i,j.castSucc) : E n) ∈ S ↔ (.inl (i,j.succ) : E n) ∈ S))

theorem impure_mixed {n : ℕ} (S : Finset (E n)) (i j : Fin n) (h : ¬ Pure S i j) :
    ∃ v, Mixed S v ∧ (v.1 = i.val ∨ v.1 = i.val+1) ∧ (v.2 = j.val ∨ v.2 = j.val+1) := by
  by_cases ha : ((.inl (i,j.castSucc) : E n) ∈ S ↔ (.inr (i.castSucc,j) : E n) ∉ S)
  · exact ⟨(i.val, j.val), ⟨i, j, Or.inl ⟨rfl, ha⟩⟩, by simp, by simp⟩
  by_cases hb : ((.inl (i,j.castSucc) : E n) ∈ S ↔ (.inr (i.succ,j) : E n) ∉ S)
  · exact ⟨(i.val+1, j.val), ⟨i, j, Or.inr (Or.inl ⟨rfl, hb⟩)⟩, by simp, by simp⟩
  by_cases hc : ((.inr (i.castSucc,j) : E n) ∈ S ↔ (.inl (i,j.succ) : E n) ∉ S)
  · exact ⟨(i.val, j.val+1), ⟨i, j, Or.inr (Or.inr (Or.inl ⟨rfl, hc⟩))⟩, by simp, by simp⟩
  exfalso
  apply h
  unfold Pure
  clear h
  generalize ((.inl (i,j.castSucc) : E n) ∈ S) = s1 at *
  generalize ((.inr (i.succ,j) : E n) ∈ S) = s2 at *
  generalize ((.inr (i.castSucc,j) : E n) ∈ S) = s3 at *
  generalize ((.inl (i,j.succ) : E n) ∈ S) = s4 at *
  tauto

theorem row_const {n : ℕ} (S : Finset (E n)) (i : Fin n) (hbad : ∀ j, Pure S i j) :
    ∀ j : Fin (n+1), ((.inl (i,j) : E n) ∈ S ↔ (.inl (i,0) : E n) ∈ S) := by
  intro ⟨j, hj⟩
  induction j with
  | zero => rfl
  | succ k ih =>
    have hk : k < n := by omega
    have := (hbad ⟨k, hk⟩).2.2
    have e3 : (⟨k, hk⟩ : Fin n).castSucc = ⟨k, by omega⟩ := rfl
    have e4 : (⟨k, hk⟩ : Fin n).succ = ⟨k+1, hj⟩ := rfl
    rw [e3, e4] at this
    exact this.symm.trans (ih (by omega))

theorem col_const {n : ℕ} (S : Finset (E n)) (j : Fin n) (hbad : ∀ i, Pure S i j) :
    ∀ i : Fin (n+1), ((.inr (i,j) : E n) ∈ S ↔ (.inr (0,j) : E n) ∈ S) := by
  intro ⟨i, hi⟩
  induction i with
  | zero => rfl
  | succ k ih =>
    have hk : k < n := by omega
    have h := hbad ⟨k, hk⟩
    unfold Pure at h
    have e3 : (⟨k, hk⟩ : Fin n).castSucc = ⟨k, by omega⟩ := rfl
    have e4 : (⟨k, hk⟩ : Fin n).succ = ⟨k+1, hi⟩ := rfl
    rw [e3, e4] at h
    exact (h.1.symm.trans h.2.1).trans (ih (by omega))

def bandN (n : ℕ) : E n → ℕ
  | .inl (i, _) => i.val
  | .inr (i, _) => if i.val < n then i.val else i.val - 1

def off (n : ℕ) : E n → ℕ
  | .inl (_, j) => j.val
  | .inr (i, j) => if i.val < n then n + 1 + j.val else 2*n + 1 + j.val

theorem bo_inj (n : ℕ) : Function.Injective (fun e : E n => (bandN n e, off n e)) := by
  intro x y h
  simp only [Prod.mk.injEq] at h
  rcases x with ⟨i, j⟩ | ⟨i, j⟩ <;> rcases y with ⟨i', j'⟩ | ⟨i', j'⟩ <;>
    simp only [bandN, off] at h <;>
    have := i.isLt <;> have := j.isLt <;> have := i'.isLt <;> have := j'.isLt
  · have hi : i = i' := Fin.ext h.1
    have hj : j = j' := Fin.ext h.2
    rw [hi, hj]
  · exfalso; split_ifs at h <;> omega
  · exfalso; split_ifs at h <;> omega
  · have hi : i = i' := Fin.ext (by split_ifs at h <;> omega)
    have hj : j = j' := Fin.ext (by split_ifs at h <;> omega)
    rw [hi, hj]

theorem band_mem {n : ℕ} (S : Finset (E n)) (i : Fin n) (hbad : ∀ j, Pure S i j) (e : E n)
    (he : bandN n e = i.val) : e ∈ S ↔ (.inl (i,0) : E n) ∈ S := by
  rcases e with ⟨i', j⟩ | ⟨i', j⟩
  · simp only [bandN] at he
    have : i' = i := Fin.ext he
    subst this
    exact row_const S i' hbad j
  · simp only [bandN] at he
    have h := hbad j
    unfold Pure at h
    have r := row_const S i hbad j.castSucc
    by_cases hi : i'.val < n
    · rw [if_pos hi] at he
      have : i' = i.castSucc := Fin.ext (by simp [he])
      subst this
      exact (h.2.1.symm).trans r
    · rw [if_neg hi] at he
      have : i' = i.succ := Fin.ext (by simp; have := i'.isLt; omega)
      subst this
      exact (h.1.symm).trans r

theorem arith (n g k : ℕ) (hn : 28 ≤ n) (h1 : 2*n*(n+1) ≤ 3*(g*(3*n+1))) (hk : 27*k ≤ n+26) :
    3*k ≤ g := by
  by_contra hc
  have h9 : 9*g ≤ n + 17 := by omega
  have h2 : 9*g*(3*n+1) ≤ (n+17)*(3*n+1) := Nat.mul_le_mul_right _ h9
  nlinarith

theorem card_E (n : ℕ) : Fintype.card (E n) = 2*n*(n+1) := by
  simp [E, Fintype.card_sum, Fintype.card_prod]; ring

noncomputable def GoodRows {n : ℕ} (S : Finset (E n)) : Finset ℕ :=
  @Finset.filter _ (fun i => ∃ h : i < n, ∃ j, ¬ Pure S ⟨i, h⟩ j) (Classical.decPred _)
    (Finset.range n)

theorem rows_many {n : ℕ} (S : Finset (E n)) (hn : 28 ≤ n)
    (hb1 : Fintype.card (E n) ≤ 3 * S.card) (hb2 : 3 * S.card ≤ 2 * Fintype.card (E n))
    (j0 : Fin n) (hcol : ∀ i, Pure S i j0) (k : ℕ) (hk : 27*k ≤ n+26) :
    3*k ≤ (GoodRows S).card := by
  classical
  rw [card_E] at hb1 hb2
  let β := (.inr (0, j0) : E n) ∈ S
  have rowβ : ∀ i : Fin n, (∀ j, Pure S i j) → ((.inl (i,0) : E n) ∈ S ↔ β) := by
    intro i hbad
    have h := hcol i
    unfold Pure at h
    exact ((row_const S i hbad j0.castSucc).symm.trans h.2.1).trans (col_const S j0 hcol _)
  let Z := Finset.univ.filter (fun e : E n => (e ∈ S ↔ ¬ β))
  have hZ : Z.card ≤ (GoodRows S).card * (3*n+1) := by
    have := Finset.card_le_card_of_injOn (fun e : E n => (bandN n e, off n e)) (s := Z)
      (t := (GoodRows S) ×ˢ Finset.range (3*n+1)) ?_ (fun a _ b _ h => bo_inj n h)
    · simpa [Finset.card_product] using this
    intro e he
    have heZ : (e ∈ S ↔ ¬ β) := (Finset.mem_filter.mp he).2
    simp only [Finset.coe_product, Set.mem_prod, Finset.mem_coe, Finset.mem_range]
    have hband : bandN n e < n := by
      rcases e with ⟨i, j⟩ | ⟨i, j⟩ <;> simp only [bandN] <;> have := i.isLt
      · exact i.isLt
      · split_ifs <;> omega
    refine ⟨?_, ?_⟩
    · unfold GoodRows
      rw [@Finset.mem_filter _ _ (Classical.decPred _) _ _]
      refine ⟨Finset.mem_range.mpr hband, hband, ?_⟩
      by_contra hno
      have hbad : ∀ j, Pure S ⟨bandN n e, hband⟩ j := by
        intro j; by_contra hj; exact hno ⟨j, hj⟩
      have := (band_mem S ⟨bandN n e, hband⟩ hbad e rfl).trans (rowβ _ hbad)
      tauto
    · rcases e with ⟨i, j⟩ | ⟨i, j⟩ <;> simp only [off] <;> have := i.isLt <;> have := j.isLt
      · omega
      · split_ifs <;> omega
  have hZ3 : 2*n*(n+1) ≤ 3 * Z.card := by
    have hsplit := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (E n))) (fun e => e ∈ S)
    have hS : (Finset.univ.filter (fun e => e ∈ S)) = S := by ext; simp
    rw [hS, Finset.card_univ, card_E] at hsplit
    by_cases hβ : β
    · have : Z = Finset.univ.filter (fun e => ¬ e ∈ S) := by
        ext e; simp only [Z, Finset.mem_filter, Finset.mem_univ, true_and]; tauto
      rw [this]; omega
    · have : Z = S := by
        ext e; simp only [Z, Finset.mem_filter, Finset.mem_univ, true_and]; tauto
      rw [this]; omega
  exact arith n _ k hn (hZ3.trans (by omega)) hk

theorem pick {n : ℕ} (S : Finset (E n)) (k : ℕ) (I : Finset ℕ) (hI : 3*k ≤ I.card)
    (proj : ℕ × ℕ → ℕ)
    (hproj : ∀ v w : ℕ × ℕ, proj v + 2 ≤ proj w ∨ proj w + 2 ≤ proj v → far v w)
    (hv : ∀ i ∈ I, ∃ v, Mixed S v ∧ (proj v = i ∨ proj v = i+1)) :
    ∃ G : Finset (ℕ × ℕ), k ≤ G.card ∧ FarSet G ∧ ∀ v ∈ G, Mixed S v := by
  classical
  have hv' : ∀ i, ∃ v, i ∈ I → Mixed S v ∧ (proj v = i ∨ proj v = i+1) := by
    intro i
    by_cases hi : i ∈ I
    · obtain ⟨v, hv⟩ := hv i hi; exact ⟨v, fun _ => hv⟩
    · exact ⟨(0, 0), fun h => absurd h hi⟩
  choose vtx hvtx using hv'
  have hcover : I ⊆ (I.filter (· % 3 = 0) ∪ I.filter (· % 3 = 1)) ∪ I.filter (· % 3 = 2) := by
    intro i hi
    have : i % 3 = 0 ∨ i % 3 = 1 ∨ i % 3 = 2 := by omega
    rcases this with h | h | h <;> simp [hi, h]
  have hc := (Finset.card_le_card hcover).trans
    ((Finset.card_union_le _ _).trans (Nat.add_le_add_right (Finset.card_union_le _ _) _))
  have : ∃ r, k ≤ (I.filter (· % 3 = r)).card := by
    by_cases h0 : k ≤ (I.filter (· % 3 = 0)).card
    · exact ⟨0, h0⟩
    by_cases h1 : k ≤ (I.filter (· % 3 = 1)).card
    · exact ⟨1, h1⟩
    by_cases h2 : k ≤ (I.filter (· % 3 = 2)).card
    · exact ⟨2, h2⟩
    omega
  obtain ⟨r, hr⟩ := this
  let J := I.filter (· % 3 = r)
  have hfar : ∀ i ∈ J, ∀ i' ∈ J, i ≠ i' → proj (vtx i) + 2 ≤ proj (vtx i') ∨
      proj (vtx i') + 2 ≤ proj (vtx i) := by
    intro i hi i' hi' hne
    obtain ⟨hiI, hir⟩ := Finset.mem_filter.mp hi
    obtain ⟨hiI', hir'⟩ := Finset.mem_filter.mp hi'
    have a := (hvtx i hiI).2
    have b := (hvtx i' hiI').2
    omega
  refine ⟨J.image vtx, ?_, ?_, ?_⟩
  · rw [Finset.card_image_of_injOn]
    · exact hr
    · intro i hi i' hi' h
      by_contra hne
      have := hfar i hi i' hi' hne
      rw [h] at this
      omega
  · intro v hv w hw hne
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hv
    obtain ⟨i', hi', rfl⟩ := Finset.mem_image.mp hw
    exact hproj _ _ (hfar i hi i' hi' (fun h => hne (by rw [h])))
  · intro v hv
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hv
    exact (hvtx i (Finset.mem_filter.mp hi).1).1

theorem gadgets {n : ℕ} (S : Finset (E n)) (hn : 28 ≤ n)
    (hb1 : Fintype.card (E n) ≤ 3 * S.card) (hb2 : 3 * S.card ≤ 2 * Fintype.card (E n))
    (k : ℕ) (hk : 27*k ≤ n+26) :
    ∃ G : Finset (ℕ × ℕ), k ≤ G.card ∧ FarSet G ∧ ∀ v ∈ G, Mixed S v := by
  by_cases hcol : ∃ j0 : Fin n, ∀ i, Pure S i j0
  · obtain ⟨j0, hj0⟩ := hcol
    apply pick S k (GoodRows S) (rows_many S hn hb1 hb2 j0 hj0 k hk) Prod.fst
    · intro v w h; unfold far; omega
    · intro i hi
      unfold GoodRows at hi
      rw [@Finset.mem_filter _ _ (Classical.decPred _) _ _] at hi
      obtain ⟨_, h, j, hj⟩ := hi
      obtain ⟨v, hv, h1, _⟩ := impure_mixed S ⟨i, h⟩ j hj
      exact ⟨v, hv, h1⟩
  · apply pick S k (Finset.range n) (by simp; omega) Prod.snd
    · intro v w h; unfold far; omega
    · intro j hj
      have hj' : j < n := Finset.mem_range.mp hj
      have : ∃ i, ¬ Pure S i ⟨j, hj'⟩ := by
        by_contra hno
        exact hcol ⟨⟨j, hj'⟩, fun i => by by_contra h; exact hno ⟨i, h⟩⟩
      obtain ⟨i, hi⟩ := this
      obtain ⟨v, hv, _, h2⟩ := impure_mixed S i ⟨j, hj'⟩ hi
      exact ⟨v, hv, h2⟩

theorem two_le_B {n : ℕ} (hn : 1 ≤ n) (B : ℕ) (enc : Finset (E n) → Fin B)
    (rd : Fin B → Finset (E n) → Prop)
    (h : ∀ X : Finset (E n), (Grad (X ∪ ∅) ↔ rd (enc X) ∅)) : 2 ≤ B := by
  classical
  let z : Fin n := ⟨0, hn⟩
  have h1 : Grad ((∅ : Finset (E n)) ∪ ∅) := by
    rw [grad_iff_loc]
    intro i j
    simp [sgn]
  have h2 : ¬ Grad (({.inl (z, z.castSucc)} : Finset (E n)) ∪ ∅) := by
    rw [grad_iff_loc]
    intro hL
    have := hL z z
    have ne1 : (Sum.inl (z, z.succ) : E n) ≠ Sum.inl (z, z.castSucc) := by
      intro h; simp [Fin.ext_iff] at h
    simp only [sgn, Finset.union_empty, Finset.mem_singleton, ne1] at this
    simp at this
  have hne : enc ∅ ≠ enc {.inl (z, z.castSucc)} := by
    intro he
    exact h2 ((h _).mpr (he ▸ (h ∅).mp h1))
  have a := (enc ∅).isLt
  have b := (enc {.inl (z, z.castSucc)}).isLt
  by_contra hB
  apply hne
  ext
  omega

theorem lower (n : ℕ) (hn : 1 ≤ n) : letI : ∀ P : Prop, Decidable P := Classical.propDecidable
  ∀ B : ℕ, (∃ cuts : Finset (Finset (E n)), Finset.univ ∈ cuts ∧
        (∀ S ∈ cuts, S.Nonempty) ∧
        (∀ S ∈ cuts, ∀ T ∈ cuts, S ⊆ T ∨ T ⊆ S ∨ Disjoint S T) ∧
        (∀ S ∈ cuts, 2 ≤ S.card → ∃ L ∈ cuts, ∃ R ∈ cuts, Disjoint L R ∧ L ∪ R = S) ∧
        ∃ (encode : Finset (E n) → Finset (E n) → Fin B)
          (readout : Finset (E n) → Fin B → Finset (E n) → Prop),
          ∀ S ∈ cuts, ∀ X Y : Finset (E n), X ⊆ S → Disjoint S Y →
            (Grad (X ∪ Y) ↔ readout S (encode S X) Y)) → 2^((n+26)/27) ≤ B := by
  intro B hB
  have de : (fun a b : E n => Classical.propDecidable (a = b)) = (fun a b => instDecidableEqSum a b) :=
    Subsingleton.elim _ _
  rw [de] at hB
  obtain ⟨cuts, hroot, hne, _, hsplit, enc, rd, h⟩ := hB
  by_cases hsmall : n ≤ 27
  · have hk : (n+26)/27 = 1 := by omega
    rw [hk, pow_one]
    exact two_le_B hn B (enc Finset.univ) (rd Finset.univ)
      (fun X => h _ hroot X ∅ (Finset.subset_univ X) (Finset.disjoint_empty_right _))
  · have hn28 : 28 ≤ n := by omega
    have hcard : 2 ≤ Fintype.card (E n) := by rw [card_E]; nlinarith
    obtain ⟨S, hS, hb1, hb2⟩ := balanced_cut cuts hroot hne hsplit hcard
    have hk : 27 * ((n+26)/27) ≤ n + 26 := by
      have := Nat.div_mul_le_self (n+26) 27; linarith
    obtain ⟨G, hGk, hG, hmix⟩ := gadgets S hn28 hb1 hb2 _ hk
    have := fool S G hG hmix B (enc S) (rd S) (fun X Y hX hY => h S hS X Y hX hY)
    exact (Nat.pow_le_pow_right (by norm_num) hGk).trans this

end PEqualNP.Outside.L_lib_2796

theorem PEqualNP.Outside.L_lib_2796 :
letI : ∀ P : Prop, Decidable P := Classical.propDecidable
∀ n : Nat, 1 ≤ n →
  let E := (Fin n × Fin (n+1)) ⊕ (Fin (n+1) × Fin n)
  let sign := fun (A : Finset E) (e : E) => if e ∈ A then (1 : Int) else -1
  let gradient := fun (A : Finset E) =>
    ∃ h : Nat → Nat → Int,
      (∀ i : Fin n, ∀ j : Fin (n+1), h (i.val+1) j.val - h i.val j.val = sign A (.inl (i,j))) ∧
      (∀ i : Fin (n+1), ∀ j : Fin n, h i.val (j.val+1) - h i.val j.val = sign A (.inr (i,j)))
  let hierarchy := fun (B : Nat) =>
      (∃ cuts : Finset (Finset E), Finset.univ ∈ cuts ∧
        (∀ S ∈ cuts, S.Nonempty) ∧
        (∀ S ∈ cuts, ∀ T ∈ cuts, S ⊆ T ∨ T ⊆ S ∨ Disjoint S T) ∧
        (∀ S ∈ cuts, 2 ≤ S.card → ∃ L ∈ cuts, ∃ R ∈ cuts, Disjoint L R ∧ L ∪ R = S) ∧
        ∃ (encode : Finset E → Finset E → Fin B)
          (readout : Finset E → Fin B → Finset E → Prop),
          ∀ S ∈ cuts, ∀ X Y : Finset E, X ⊆ S → Disjoint S Y →
            (gradient (X ∪ Y) ↔ readout S (encode S X) Y))
  (∀ A, gradient A ↔ ∀ i j : Fin n,
    sign A (.inl (i,j.castSucc)) + sign A (.inr (i.succ,j)) =
    sign A (.inr (i.castSucc,j)) + sign A (.inl (i,j.succ))) ∧
  hierarchy (2^(8*n+1)) ∧ ∀ B, hierarchy B → 2^((n+26)/27) ≤ B := by
  intro n hn
  dsimp only
  exact ⟨fun A => PEqualNP.Outside.L_lib_2796.grad_iff_loc A, PEqualNP.Outside.L_lib_2796.upper n hn, PEqualNP.Outside.L_lib_2796.lower n hn⟩
