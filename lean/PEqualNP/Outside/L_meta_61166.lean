import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_61166

open Matrix

variable {I T : Type} [Fintype I] [DecidableEq I] [Fintype T] [DecidableEq T]


noncomputable def Φ (A : Matrix I I (ZMod 2)) (X : Matrix I T (ZMod 2)) (Y : Matrix T I (ZMod 2)) (Z : Matrix T T (ZMod 2)) : (ZMod 2) :=
  (fromBlocks A X Y Z).det

lemma unit_eq_one (x : (ZMod 2)) (h : IsUnit x) : x = 1 := by
  fin_cases x
  · exact absurd h not_isUnit_zero
  · rfl

lemma ne_zero_eq_one (x : (ZMod 2)) (h : x ≠ 0) : x = 1 := by
  fin_cases x
  · exact absurd rfl h
  · rfl

lemma det_eq_one_of_isUnit (V : Matrix I I (ZMod 2)) (h : IsUnit V) : V.det = 1 :=
  unit_eq_one _ ((isUnit_iff_isUnit_det V).1 h)

lemma Φ_transport (V U A : Matrix I I (ZMod 2)) (hV : IsUnit V) (hU : IsUnit U)
    (X : Matrix I T (ZMod 2)) (Y : Matrix T I (ZMod 2)) (Z : Matrix T T (ZMod 2)) :
    Φ (V * A * U) (V * X) (Y * U) Z = Φ A X Y Z := by
  have h : fromBlocks (V * A * U) (V * X) (Y * U) Z =
      fromBlocks V 0 0 1 * fromBlocks A X Y Z * fromBlocks U 0 0 (1 : Matrix T T (ZMod 2)) := by
    simp [fromBlocks_multiply, Matrix.mul_assoc]
  unfold Φ
  rw [h, det_mul, det_mul, det_fromBlocks_zero₂₁, det_fromBlocks_zero₂₁,
    det_eq_one_of_isUnit V hV, det_eq_one_of_isUnit U hU]
  simp

lemma Φ_colop' (A : Matrix I I (ZMod 2)) (X : Matrix I T (ZMod 2)) (Y : Matrix T I (ZMod 2)) (Z : Matrix T T (ZMod 2))
    (K : Matrix I T (ZMod 2)) : Φ A (X + A * K) Y (Z + Y * K) = Φ A X Y Z := by
  have h : fromBlocks A (X + A * K) Y (Z + Y * K) =
      fromBlocks A X Y Z * fromBlocks 1 K 0 (1 : Matrix T T (ZMod 2)) := by
    simp [fromBlocks_multiply, add_comm]
  unfold Φ
  rw [h, det_mul, det_fromBlocks_zero₂₁]
  simp

lemma Φ_slice (A : Matrix I I (ZMod 2)) (X : Matrix I T (ZMod 2)) (Y : Matrix T I (ZMod 2)) :
    Φ A X (-Y) 1 = (A + X * Y).det := by
  unfold Φ
  rw [det_fromBlocks_one₂₂]
  simp

lemma Φ_left (G A : Matrix I I (ZMod 2)) (X : Matrix I T (ZMod 2)) (Y : Matrix T I (ZMod 2)) (Z : Matrix T T (ZMod 2)) :
    Φ (G * A) (G * X) Y Z = G.det * Φ A X Y Z := by
  have h : fromBlocks (G * A) (G * X) Y Z =
      fromBlocks G 0 0 (1 : Matrix T T (ZMod 2)) * fromBlocks A X Y Z := by
    simp [fromBlocks_multiply]
  unfold Φ
  rw [h, det_mul, det_fromBlocks_zero₂₁]
  simp

lemma rank_add_le' {m : Type} [Fintype m] (P Q : Matrix m m (ZMod 2)) :
    (P + Q).rank ≤ P.rank + Q.rank := by
  unfold Matrix.rank
  rw [Matrix.mulVecLin_add]
  calc Module.finrank (ZMod 2) (LinearMap.range (P.mulVecLin + Q.mulVecLin))
      ≤ Module.finrank (ZMod 2) ↥(LinearMap.range P.mulVecLin ⊔ LinearMap.range Q.mulVecLin : Submodule (ZMod 2) (m → ZMod 2)) :=
        Submodule.finrank_mono (LinearMap.range_add_le _ _)
    _ ≤ _ := Submodule.finrank_add_le_finrank_add_finrank _ _

lemma Φ_zero (A : Matrix I I (ZMod 2)) (X : Matrix I T (ZMod 2)) (Y : Matrix T I (ZMod 2)) (Z : Matrix T T (ZMod 2))
    (h : A.rank + Y.rank < Fintype.card I) : Φ A X Y Z = 0 := by
  by_contra hne
  have hr := rank_of_det_ne_zero hne
  rw [Fintype.card_sum] at hr
  let L1 : Matrix (I ⊕ T) I (ZMod 2) := Matrix.of fun r i => Sum.elim (fun j => if j = i then 1 else 0) (fun _ => 0) r
  let R1 : Matrix I (I ⊕ T) (ZMod 2) := Matrix.of fun i r => Sum.elim (fun j => if i = j then 1 else 0) (fun _ => 0) r
  let L2 : Matrix (I ⊕ T) T (ZMod 2) := Matrix.of fun r i => Sum.elim (fun _ => 0) (fun j => if j = i then 1 else 0) r
  let XZ : Matrix (I ⊕ T) T (ZMod 2) := Matrix.of fun r c => Sum.elim (fun i => X i c) (fun j => Z j c) r
  let R2 : Matrix T (I ⊕ T) (ZMod 2) := Matrix.of fun c r => Sum.elim (fun _ => 0) (fun j => if c = j then 1 else 0) r
  have hdec : fromBlocks A X Y Z = (L1 * A * R1 + L2 * Y * R1) + XZ * R2 := by
    ext (i | i) (j | j) <;> simp [L1, R1, L2, XZ, R2, Matrix.mul_apply, fromBlocks]
  have h1 : (L1 * A * R1).rank ≤ A.rank :=
    (rank_mul_le_left _ _).trans (rank_mul_le_right _ _)
  have h2 : (L2 * Y * R1).rank ≤ Y.rank :=
    (rank_mul_le_left _ _).trans (rank_mul_le_right _ _)
  have h3 : (XZ * R2).rank ≤ Fintype.card T :=
    (rank_mul_le_right _ _).trans (rank_le_card_height _)
  have := rank_add_le' (L1 * A * R1 + L2 * Y * R1) (XZ * R2)
  have := rank_add_le' (L1 * A * R1) (L2 * Y * R1)
  rw [hdec] at hr
  omega


lemma Φ_updateRow (A : Matrix I I (ZMod 2)) (X : Matrix I T (ZMod 2)) (Y : Matrix T I (ZMod 2))
    (Z : Matrix T T (ZMod 2)) (a : T) (z : T → ZMod 2) :
    Φ A X Y (Z.updateRow a z) = Φ A X Y Z + Φ A X (Y.updateRow a 0) (Z.updateRow a (z - Z a)) := by
  have h1 : fromBlocks A X Y (Z.updateRow a z) = (fromBlocks A X Y Z).updateRow (Sum.inr a)
      (fromBlocks A X Y Z (Sum.inr a) + Sum.elim (0 : I → ZMod 2) (z - Z a)) := by
    ext (i | i) (j | j) <;> simp [updateRow_apply, fromBlocks] <;> (try split_ifs) <;> (try (intro hh; subst hh)) <;> simp_all
  have h2 : fromBlocks A X (Y.updateRow a 0) (Z.updateRow a (z - Z a)) =
      (fromBlocks A X Y Z).updateRow (Sum.inr a) (Sum.elim (0 : I → ZMod 2) (z - Z a)) := by
    ext (i | i) (j | j) <;> simp [updateRow_apply, fromBlocks] <;> (try split_ifs) <;> (try (intro hh; subst hh)) <;> simp_all
  unfold Φ
  rw [h1, det_updateRow_add, updateRow_eq_self, h2]

lemma rank_updateRow_zero_lt (Y : Matrix T I (ZMod 2)) (a : T) :
    (Y.updateRow a 0).rank < Fintype.card T := by
  have h : Y.updateRow a 0 = diagonal (fun i => if i = a then (0 : ZMod 2) else 1) * Y := by
    ext i j
    by_cases hi : i = a
    · subst hi; simp [updateRow_apply, diagonal_mul]
    · simp [updateRow_apply, diagonal_mul, hi]
  rw [h]
  refine lt_of_le_of_lt (rank_mul_le_left _ _) ?_
  rw [rank_diagonal]
  apply Fintype.card_subtype_lt (x := a)
  simp

lemma Φ_Zindep (A : Matrix I I (ZMod 2)) (h : A.rank + Fintype.card T ≤ Fintype.card I)
    (X : Matrix I T (ZMod 2)) (Y : Matrix T I (ZMod 2)) (Z Z' : Matrix T T (ZMod 2)) :
    Φ A X Y Z = Φ A X Y Z' := by
  suffices H : ∀ S : Finset T, Φ A X Y Z = Φ A X Y (Matrix.of fun a => if a ∈ S then Z' a else Z a) by
    have := H Finset.univ
    simp only [Finset.mem_univ, ite_true] at this
    exact this
  intro S
  induction S using Finset.induction_on with
  | empty => simp; rfl
  | insert a S ha ih =>
    have hm : (Matrix.of fun b => if b ∈ insert a S then Z' b else Z b) =
        (Matrix.of fun b => if b ∈ S then Z' b else Z b).updateRow a (Z' a) := by
      ext i j
      by_cases hi : i = a
      · subst hi; simp [updateRow_apply]
      · simp [updateRow_apply, hi]
    rw [hm, Φ_updateRow, ← ih, Φ_zero A X (Y.updateRow a 0), add_zero]
    have := rank_updateRow_zero_lt Y a
    omega

lemma pad {K : Type} [Fintype K] (hK : Fintype.card K ≤ Fintype.card T)
    (X2 : Matrix I K (ZMod 2)) (Y2 : Matrix K I (ZMod 2)) :
    ∃ X : Matrix I T (ZMod 2), ∃ Y : Matrix T I (ZMod 2), X * Y = X2 * Y2 := by
  classical
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le hK
  let E : Matrix K T (ZMod 2) := Matrix.of fun k c => if e k = c then 1 else 0
  have hE : E * Eᵀ = 1 := by
    ext k k'
    simp [E, Matrix.mul_apply, e.injective.eq_iff]
    rw [Matrix.one_apply]
  refine ⟨X2 * E, Eᵀ * Y2, ?_⟩
  rw [Matrix.mul_assoc, ← Matrix.mul_assoc E, hE, Matrix.one_mul]

noncomputable def diag1 (V : Finset I) : Matrix I I (ZMod 2) := diagonal fun i => if i ∈ V then 1 else 0

def Eab (a b : I) : Matrix I I (ZMod 2) := Matrix.of fun i j => if i = a ∧ j = b then 1 else 0

lemma diag1_fac (V : Finset I) : ∃ X2 : Matrix I V (ZMod 2), ∃ Y2 : Matrix V I (ZMod 2),
    X2 * Y2 = diag1 V := by
  refine ⟨Matrix.of fun i k => if i = k.1 then 1 else 0, Matrix.of fun k j => if k.1 = j then 1 else 0, ?_⟩
  ext i j
  simp only [Matrix.mul_apply, Matrix.of_apply, diag1, diagonal_apply, mul_ite, mul_one, mul_zero]
  by_cases hij : i = j
  · subst hij
    by_cases hi : i ∈ V
    · simp [hi]
      rw [Finset.sum_eq_single ⟨i, hi⟩] <;> aesop
    · simp [hi]
      apply Finset.sum_eq_zero
      intro x _
      split_ifs with h1 h2
      · exact absurd (h1 ▸ x.2) hi
      · rfl
      · rfl
  · simp [hij]
    apply Finset.sum_eq_zero
    intro x _
    split_ifs with h1 h2
    · exact absurd (h2.trans h1) hij
    · rfl
    · rfl

lemma diag1E_fac (V : Finset I) (a b : I) : ∃ X2 : Matrix I (Option V) (ZMod 2),
    ∃ Y2 : Matrix (Option V) I (ZMod 2), X2 * Y2 = diag1 V + Eab a b := by
  obtain ⟨X1, Y1, h1⟩ := diag1_fac V
  refine ⟨Matrix.of fun i o => o.elim (if i = a then 1 else 0) (fun k => X1 i k),
    Matrix.of fun o j => o.elim (if j = b then 1 else 0) (fun k => Y1 k j), ?_⟩
  rw [← h1]
  ext i j
  simp only [Matrix.mul_apply, Fintype.sum_option, Matrix.of_apply, Option.elim, Matrix.add_apply, Eab]
  rw [add_comm]
  congr 1
  split_ifs <;> simp_all

lemma det_add_Eab (M : Matrix I I (ZMod 2)) (a b : I) :
    (M + Eab a b).det = M.det + adjugate M b a := by
  have h : M + Eab a b = M.updateRow a (M a + Pi.single b 1) := by
    ext i j
    by_cases hi : i = a
    · subst hi; by_cases hj : j = b
      · subst hj; simp [Eab, updateRow_apply]
      · simp [Eab, updateRow_apply, hj, Pi.single_apply]
    · simp [Eab, updateRow_apply, hi]
  rw [h, det_updateRow_add, updateRow_eq_self, adjugate_apply]

lemma nf (A : Matrix I I (ZMod 2)) : ∃ V U : Matrix I I (ZMod 2), IsUnit V ∧ IsUnit U ∧
    ∃ d : I → ZMod 2, V * A * U = diagonal d := by
  obtain ⟨V, U, e, hV, hU, h⟩ := exists_rank_normal_form A
  refine ⟨V, U, hV, hU, (Sum.elim (fun _ => (1 : ZMod 2)) (fun _ => 0)) ∘ e, ?_⟩
  rw [h, ← diagonal_one, ← diagonal_zero, fromBlocks_diagonal, submatrix_diagonal_equiv]

lemma rowsp_le_iff (M N : Matrix I I (ZMod 2)) :
    Submodule.span (ZMod 2) (Set.range (fun i => M i)) ≤ Submodule.span (ZMod 2) (Set.range (fun i => N i)) ↔
      ∃ K : Matrix I I (ZMod 2), M = K * N := by
  change Submodule.span (ZMod 2) (Set.range M.row) ≤ Submodule.span (ZMod 2) (Set.range N.row) ↔ _
  rw [← range_vecMulLinear N]
  constructor
  · intro h
    have : ∀ i, ∃ v, N.vecMulLinear v = M i := fun i =>
      h (Submodule.subset_span (Set.mem_range_self (f := M.row) i))
    choose K hK using this
    refine ⟨Matrix.of K, ?_⟩
    ext i j
    rw [← hK i]
    simp [vecMul, dotProduct, Matrix.mul_apply]
  · rintro ⟨K, rfl⟩
    rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    refine ⟨K i, ?_⟩
    ext j
    simp [vecMul, dotProduct, Matrix.mul_apply, Matrix.row]

lemma colsp_le_iff (M N : Matrix I I (ZMod 2)) :
    Submodule.span (ZMod 2) (Set.range (fun j => fun i => M i j)) ≤
      Submodule.span (ZMod 2) (Set.range (fun j => fun i => N i j)) ↔
      ∃ K : Matrix I I (ZMod 2), M = N * K := by
  have := rowsp_le_iff Mᵀ Nᵀ
  change Submodule.span (ZMod 2) (Set.range (fun i => Mᵀ i)) ≤ Submodule.span (ZMod 2) (Set.range (fun i => Nᵀ i)) ↔ _
  rw [this]
  constructor
  · rintro ⟨K, hK⟩
    exact ⟨Kᵀ, by rw [← transpose_transpose M, hK]; simp⟩
  · rintro ⟨K, rfl⟩
    exact ⟨Kᵀ, by simp⟩

lemma eq_zero_of_rank (A : Matrix I I (ZMod 2)) (h : A.rank = 0) : A = 0 := by
  rw [rank_eq_finrank_span_row, Submodule.finrank_eq_zero] at h
  ext i j
  have := Submodule.subset_span (R := ZMod 2) (Set.mem_range_self (f := A.row) i)
  rw [h] at this
  simp at this
  have := congrFun this j
  simpa [Matrix.row] using this


def Φeq (A B : Matrix I I (ZMod 2)) : Prop := ∀ (X : Matrix I T (ZMod 2)) (Y : Matrix T I (ZMod 2))
  (Z : Matrix T T (ZMod 2)), Φ A X Y Z = Φ B X Y Z

lemma slice_eq {A B : Matrix I I (ZMod 2)} (h : Φeq (T := T) A B) {K : Type} [Fintype K]
    (hK : Fintype.card K ≤ Fintype.card T) (X2 : Matrix I K (ZMod 2)) (Y2 : Matrix K I (ZMod 2)) :
    (A + X2 * Y2).det = (B + X2 * Y2).det := by
  obtain ⟨X, Y, hXY⟩ := pad (T := T) hK X2 Y2
  have := h X (-Y) 1
  rw [Φ_slice, Φ_slice, hXY] at this
  exact this

lemma nf' (A : Matrix I I (ZMod 2)) : ∃ V V' U U' : Matrix I I (ZMod 2), V * V' = 1 ∧ V' * V = 1 ∧
    U * U' = 1 ∧ U' * U = 1 ∧ ∃ d : I → ZMod 2, V * A * U = diagonal d := by
  obtain ⟨V, U, ⟨v, rfl⟩, ⟨u, rfl⟩, d, h⟩ := nf A
  exact ⟨v, ↑v⁻¹, u, ↑u⁻¹, v.mul_inv, v.inv_mul, u.mul_inv, u.inv_mul, d, h⟩

lemma isUnit_det_of (V V' : Matrix I I (ZMod 2)) (h : V * V' = 1) : IsUnit V.det :=
  ⟨⟨V.det, V'.det, by rw [← det_mul, h, det_one], by rw [mul_comm, ← det_mul, h, det_one]⟩, rfl⟩

lemma isUnit_of (V V' : Matrix I I (ZMod 2)) (h : V * V' = 1) : IsUnit V :=
  (isUnit_iff_isUnit_det V).2 (isUnit_det_of V V' h)

lemma rank_conj (V V' U U' A : Matrix I I (ZMod 2)) (hV : V * V' = 1) (hU : U * U' = 1) :
    (V * A * U).rank = A.rank := by
  rw [rank_mul_eq_left_of_isUnit_det U _ (isUnit_det_of U U' hU),
    rank_mul_eq_right_of_isUnit_det V _ (isUnit_det_of V V' hV)]

lemma Φ_nf (V V' U U' A : Matrix I I (ZMod 2)) (hV : V * V' = 1) (hU' : U' * U = 1)
    (X : Matrix I T (ZMod 2)) (Y : Matrix T I (ZMod 2)) (Z : Matrix T T (ZMod 2)) :
    Φ (V * A * U) X Y Z = Φ A (V' * X) (Y * U') Z := by
  have h := Φ_transport V U A (isUnit_of V V' hV) (isUnit_of U U' (mul_eq_one_comm.mp hU'))
    (V' * X) (Y * U') Z
  have e1 : V * (V' * X) = X := by rw [← Matrix.mul_assoc, hV, Matrix.one_mul]
  have e2 : Y * U' * U = Y := by rw [Matrix.mul_assoc, hU', Matrix.mul_one]
  rw [e1, e2] at h
  exact h

lemma Φeq_conj (V V' U U' A B : Matrix I I (ZMod 2)) (hV : V * V' = 1) (hU' : U' * U = 1)
    (h : Φeq (T := T) A B) : Φeq (T := T) (V * A * U) (V * B * U) := by
  intro X Y Z
  rw [Φ_nf V V' U U' A hV hU', Φ_nf V V' U U' B hV hU', h]

lemma Φeq_unconj (V V' U U' A B : Matrix I I (ZMod 2)) (hV : V * V' = 1) (hU' : U' * U = 1)
    (hV' : V' * V = 1) (hU : U * U' = 1)
    (h : Φeq (T := T) (V * A * U) (V * B * U)) : Φeq (T := T) A B := by
  have := Φeq_conj V' V U' U _ _ hV' hU h
  intro X Y Z
  have h2 := this X Y Z
  simp only [← Matrix.mul_assoc, hV', Matrix.one_mul] at h2
  simp only [Matrix.mul_assoc, hU, Matrix.mul_one] at h2
  exact h2

lemma diag_facts (d : I → ZMod 2) :
    (diagonal d).rank + (Finset.univ.filter (fun i => d i = 0)).card = Fintype.card I ∧
    diagonal d + diag1 (Finset.univ.filter (fun i => d i = 0)) = 1 ∧
    diagonal d * diagonal d = diagonal d := by
  refine ⟨?_, ?_, ?_⟩
  · rw [rank_diagonal, Fintype.card_subtype, add_comm, ← Finset.card_univ]
    exact Finset.card_filter_add_card_filter_not (s := Finset.univ) (fun i => d i = 0)
  · ext i j
    by_cases hij : i = j
    · subst hij
      simp only [diag1, Matrix.add_apply, diagonal_apply_eq, Finset.mem_filter, Finset.mem_univ,
        true_and, one_apply_eq]
      by_cases h : d i = 0
      · simp [h]
      · simp [h, ne_zero_eq_one _ h]
    · simp [diag1, hij, one_apply_ne hij]
  · rw [diagonal_mul_diagonal]
    congr 1
    funext i
    by_cases h : d i = 0
    · simp [h]
    · simp [ne_zero_eq_one _ h]

lemma gen_zero (A : Matrix I I (ZMod 2)) (h : A.rank < Fintype.card I - Fintype.card T)
    (X : Matrix I T (ZMod 2)) (Y : Matrix T I (ZMod 2)) (Z : Matrix T T (ZMod 2)) :
    Φ A X Y Z = 0 := by
  apply Φ_zero
  have := rank_le_card_height Y
  omega

lemma gen_nonzero (A : Matrix I I (ZMod 2)) (h : Fintype.card I - Fintype.card T ≤ A.rank) :
    ∃ (X : Matrix I T (ZMod 2)) (Y : Matrix T I (ZMod 2)) (Z : Matrix T T (ZMod 2)),
      Φ A X Y Z ≠ 0 := by
  obtain ⟨V, V', U, U', hV, hV', hU, hU', d, hd⟩ := nf' A
  obtain ⟨h1, h2, -⟩ := diag_facts d
  have hr := rank_conj V V' U U' A hV hU
  rw [hd] at hr
  set U0 := Finset.univ.filter (fun i => d i = 0)
  obtain ⟨X2, Y2, hXY⟩ := diag1_fac U0
  obtain ⟨X, Y, hpad⟩ := pad (T := T) (by simp; omega) X2 Y2
  refine ⟨V' * X, (-Y) * U', 1, ?_⟩
  rw [← Φ_nf V V' U U' A hV hU', hd, Φ_slice, hpad, hXY, h2, det_one]
  exact one_ne_zero

lemma gen_big (A B : Matrix I I (ZMod 2)) (h : Fintype.card I - Fintype.card T < A.rank)
    (hAB : Φeq (T := T) A B) : A = B := by
  obtain ⟨V, V', U, U', hV, hV', hU, hU', d, hd⟩ := nf' A
  obtain ⟨h1, h2, -⟩ := diag_facts d
  have hr := rank_conj V V' U U' A hV hU
  rw [hd] at hr
  set U0 := Finset.univ.filter (fun i => d i = 0)
  have hE := Φeq_conj V V' U U' A B hV hU' hAB
  rw [hd] at hE
  set B0 := V * B * U
  have hcard : U0.card + 1 ≤ Fintype.card T := by omega
  set C := B0 + diag1 U0
  have hdetC : C.det = 1 := by
    obtain ⟨X2, Y2, hXY⟩ := diag1_fac U0
    have := slice_eq hE (by simp; omega) X2 Y2
    rw [hXY, h2, det_one] at this
    exact this.symm
  have hadj : adjugate C = 1 := by
    ext b a
    obtain ⟨X2, Y2, hXY⟩ := diag1E_fac U0 a b
    have := slice_eq hE (by simp; omega) X2 Y2
    rw [hXY, ← add_assoc, ← add_assoc, h2, det_add_Eab, det_add_Eab, det_one, hdetC,
      adjugate_one] at this
    simpa using this.symm
  have hC : C = 1 := by
    have := mul_adjugate C
    rwa [hadj, hdetC, Matrix.mul_one, one_smul] at this
  have hB0 : B0 = diagonal d := by
    have e1 : B0 = C - diag1 U0 := by simp [C]
    rw [e1, hC, ← h2]
    simp
  have : V' * (V * A * U) * U' = V' * B0 * U' := by rw [hd, hB0]
  simp only [B0, ← Matrix.mul_assoc, hV', Matrix.one_mul] at this
  simpa [Matrix.mul_assoc, hU] using this


lemma xfer_row (P P' Q X0 Y0 : Matrix I I (ZMod 2)) (hP : P' * P = 1)
    (h : ∃ K, X0 = K * Y0) : ∃ K, P * X0 * Q = K * (P * Y0 * Q) := by
  obtain ⟨K, rfl⟩ := h
  refine ⟨P * K * P', ?_⟩
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc P' P, hP, Matrix.one_mul]

lemma xfer_col (P Q Q' X0 Y0 : Matrix I I (ZMod 2)) (hQ : Q * Q' = 1)
    (h : ∃ K, X0 = Y0 * K) : ∃ K, P * X0 * Q = (P * Y0 * Q) * K := by
  obtain ⟨K, rfl⟩ := h
  refine ⟨Q' * K * Q, ?_⟩
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc Q Q', hQ, Matrix.one_mul]

lemma rank_rows (A : Matrix I I (ZMod 2)) :
    A.rank = Module.finrank (ZMod 2) (Submodule.span (ZMod 2) (Set.range (fun i => A i))) :=
  rank_eq_finrank_span_row A

lemma rank_cols (A : Matrix I I (ZMod 2)) :
    A.rank = Module.finrank (ZMod 2) (Submodule.span (ZMod 2) (Set.range (fun j => fun i => A i j))) :=
  rank_eq_finrank_span_cols A

lemma gen_mid_fwd (A B : Matrix I I (ZMod 2)) (hA : A.rank = Fintype.card I - Fintype.card T)
    (hB : B.rank = Fintype.card I - Fintype.card T) (hAB : Φeq (T := T) A B) :
    Submodule.span (ZMod 2) (Set.range (fun i => A i)) = Submodule.span (ZMod 2) (Set.range (fun i => B i)) ∧
    Submodule.span (ZMod 2) (Set.range (fun j => fun i => A i j)) =
      Submodule.span (ZMod 2) (Set.range (fun j => fun i => B i j)) := by
  obtain ⟨V, V', U, U', hV, hV', hU, hU', d, hd⟩ := nf' A
  obtain ⟨h1, -, -⟩ := diag_facts d
  have hr := rank_conj V V' U U' A hV hU
  rw [hd] at hr
  set U0 := Finset.univ.filter (fun i => d i = 0)
  have hE := Φeq_conj V V' U U' A B hV hU' hAB
  rw [hd] at hE
  set B0 := V * B * U with hB0def
  have hcard : U0.card ≤ Fintype.card T := by omega
  have key : ∀ i0 ∈ U0, ∀ k, B0 k i0 = 0 ∧ B0 i0 k = 0 := by
    intro i0 hi0 k
    have hd0 : d i0 = 0 := by simpa [U0] using hi0
    set V1 := U0.erase i0
    have hV1 : V1.card + 1 ≤ Fintype.card T := by
      rw [Finset.card_erase_of_mem hi0]
      have : 0 < U0.card := Finset.card_pos.2 ⟨i0, hi0⟩
      omega
    set N : Matrix I I (ZMod 2) := diagonal (fun i => if i = i0 then 0 else 1)
    have hN : diagonal d + diag1 V1 = N := by
      ext i j
      by_cases hij : i = j
      · subst hij
        by_cases hi : i = i0
        · subst hi; simp [N, diag1, V1, hd0]
        · by_cases hdi : d i = 0
          · simp [N, diag1, V1, U0, hi, hdi]
          · simp [N, diag1, V1, U0, hi, hdi, ne_zero_eq_one _ hdi]
      · simp [N, diag1, hij]
    set C := B0 + diag1 V1
    have hdetC : C.det = N.det := by
      obtain ⟨X2, Y2, hXY⟩ := diag1_fac V1
      have := slice_eq hE (by simp; omega) X2 Y2
      rw [hXY, hN] at this
      exact this.symm
    have hadj : adjugate C = adjugate N := by
      ext b a
      obtain ⟨X2, Y2, hXY⟩ := diag1E_fac V1 a b
      have := slice_eq hE (by simp; omega) X2 Y2
      rw [hXY, ← add_assoc, ← add_assoc, hN, det_add_Eab, det_add_Eab, hdetC] at this
      simpa using this.symm
    have hdetN : N.det = 0 := by
      rw [det_diagonal]
      exact Finset.prod_eq_zero (Finset.mem_univ i0) (by simp)
    have hadjN : adjugate N = diagonal (fun i => if i = i0 then 1 else 0) := by
      rw [adjugate_diagonal]
      congr 1
      funext i
      by_cases hi : i = i0
      · subst hi
        simp only [ite_true]
        apply Finset.prod_eq_one
        intro j hj
        simp [Finset.ne_of_mem_erase hj]
      · simp only [hi, ite_false]
        exact Finset.prod_eq_zero (Finset.mem_erase.2 ⟨Ne.symm hi, Finset.mem_univ i0⟩) (by simp)
    have m1 := mul_adjugate C
    have m2 := adjugate_mul C
    rw [hadj, hadjN, hdetC, hdetN, zero_smul] at m1 m2
    have e1 := congrFun (congrFun m1 k) i0
    have e2 := congrFun (congrFun m2 i0) k
    simp only [mul_diagonal, diagonal_mul, ite_true, mul_one, one_mul, Matrix.zero_apply] at e1 e2
    have hnot : i0 ∉ V1 := Finset.notMem_erase i0 U0
    constructor
    · by_cases hk : k = i0
      · subst hk; simpa [C, diag1, hnot] using e1
      · simpa [C, diag1, hk] using e1
    · by_cases hk : k = i0
      · subst hk; simpa [C, diag1, hnot] using e2
      · simpa [C, diag1, Ne.symm hk] using e2
  have hB0 : B0 = diagonal d * B0 * diagonal d := by
    ext i j
    simp only [mul_diagonal, diagonal_mul]
    by_cases hi : d i = 0
    · rw [(key i (by simp [U0, hi]) j).2, hi]; simp
    · by_cases hj : d j = 0
      · rw [(key j (by simp [U0, hj]) i).1, hj]; simp
      · rw [ne_zero_eq_one _ hi, ne_zero_eq_one _ hj]; simp
  have hBe : B = V' * B0 * U' := by
    simp only [hB0def, ← Matrix.mul_assoc, hV', Matrix.one_mul]
    rw [Matrix.mul_assoc, hU, Matrix.mul_one]
  have hAe : A = V' * diagonal d * U' := by
    rw [← hd]
    simp only [← Matrix.mul_assoc, hV', Matrix.one_mul]
    rw [Matrix.mul_assoc, hU, Matrix.mul_one]
  have r1 : ∃ K, B = K * A := by
    rw [hBe, hAe]
    exact xfer_row V' V U' B0 (diagonal d) hV ⟨diagonal d * B0, hB0⟩
  have r2 : ∃ K, B = A * K := by
    rw [hBe, hAe]
    exact xfer_col V' U' U B0 (diagonal d) hU' ⟨B0 * diagonal d, by rw [← Matrix.mul_assoc]; exact hB0⟩
  constructor
  · rw [← rowsp_le_iff] at r1
    exact (Submodule.eq_of_le_of_finrank_eq r1 (by rw [← rank_rows, ← rank_rows, hA, hB])).symm
  · rw [← colsp_le_iff] at r2
    exact (Submodule.eq_of_le_of_finrank_eq r2 (by rw [← rank_cols, ← rank_cols, hA, hB])).symm


lemma gen_mid_bwd (A B : Matrix I I (ZMod 2)) (hA : A.rank = Fintype.card I - Fintype.card T)
    (hB : B.rank = Fintype.card I - Fintype.card T)
    (hrows : Submodule.span (ZMod 2) (Set.range (fun i => A i)) = Submodule.span (ZMod 2) (Set.range (fun i => B i)))
    (hcols : Submodule.span (ZMod 2) (Set.range (fun j => fun i => A i j)) =
      Submodule.span (ZMod 2) (Set.range (fun j => fun i => B i j))) : Φeq (T := T) A B := by
  by_cases hTI : Fintype.card T ≤ Fintype.card I
  swap
  · have hA0 := eq_zero_of_rank A (by omega)
    have hB0 := eq_zero_of_rank B (by omega)
    rw [hA0, hB0]
    intro X Y Z; rfl
  obtain ⟨V, V', U, U', hV, hV', hU, hU', d, hd⟩ := nf' A
  obtain ⟨-, -, hDD⟩ := diag_facts d
  apply Φeq_unconj V V' U U' A B hV hU' hV' hU
  rw [hd]
  set D := diagonal d
  set B0 := V * B * U with hB0def
  have hrB0 : B0.rank = B.rank := rank_conj V V' U U' B hV hU
  have k1 : ∃ K, B0 = K * D := by
    rw [hB0def, ← hd]; exact xfer_row V V' U B A hV' ((rowsp_le_iff B A).1 hrows.ge)
  have k2 : ∃ K, D = K * B0 := by
    rw [hB0def, ← hd]; exact xfer_row V V' U A B hV' ((rowsp_le_iff A B).1 hrows.le)
  have k3 : ∃ K, B0 = D * K := by
    rw [hB0def, ← hd]; exact xfer_col V U U' B A hU ((colsp_le_iff B A).1 hcols.ge)
  have k4 : ∃ K, D = B0 * K := by
    rw [hB0def, ← hd]; exact xfer_col V U U' A B hU ((colsp_le_iff A B).1 hcols.le)
  obtain ⟨K1, h1⟩ := k1
  obtain ⟨K2, h2⟩ := k2
  obtain ⟨K3, h3⟩ := k3
  obtain ⟨K4, h4⟩ := k4
  clear_value D B0
  have eDB : D * B0 = B0 := by
    conv_lhs => rw [h3]
    rw [← Matrix.mul_assoc, hDD, ← h3]
  have eBD : B0 * D = B0 := by
    conv_lhs => rw [h1]
    rw [Matrix.mul_assoc, hDD, ← h1]
  set G := B0 + (1 - D)
  have hLG : (K2 * D + (1 - D)) * G = 1 := by
    simp only [G, add_mul, mul_add, mul_sub, sub_mul, Matrix.mul_one, Matrix.one_mul, Matrix.mul_assoc,
      eDB, hDD, ← h2, sub_self, Matrix.mul_zero, add_zero, zero_add]
    abel
  have hdetG : G.det = 1 := by
    apply unit_eq_one
    refine isUnit_of_mul_isUnit_right (x := (K2 * D + (1 - D)).det) ?_
    rw [← det_mul, hLG, det_one]; exact isUnit_one
  have hGD : G * D = B0 := by
    simp only [G, add_mul, sub_mul, Matrix.one_mul, eBD, hDD, sub_self, add_zero]
  intro X Y Z
  have hGX : G * X = X + B0 * (X - K4 * X) := by
    have e : D * X = B0 * (K4 * X) := by rw [← Matrix.mul_assoc, ← h4]
    rw [Matrix.add_mul, Matrix.sub_mul, Matrix.one_mul, e, Matrix.mul_sub]
    abel
  have := Φ_left G D X Y Z
  rw [hGD, hGX, hdetG, one_mul] at this
  rw [← this, Φ_Zindep B0 (by omega) _ Y Z (Z + Y * (X - K4 * X)), Φ_colop']

theorem main (A B : Matrix I I (ZMod 2)) :
    Φeq (T := T) A B ↔
      (A.rank < Fintype.card I - Fintype.card T ∧ B.rank < Fintype.card I - Fintype.card T) ∨
      (A.rank = Fintype.card I - Fintype.card T ∧ B.rank = Fintype.card I - Fintype.card T ∧
        Submodule.span (ZMod 2) (Set.range (fun i => A i)) = Submodule.span (ZMod 2) (Set.range (fun i => B i)) ∧
        Submodule.span (ZMod 2) (Set.range (fun j => fun i => A i j)) =
          Submodule.span (ZMod 2) (Set.range (fun j => fun i => B i j))) ∨
      (Fintype.card I - Fintype.card T < A.rank ∧ A = B) := by
  constructor
  · intro h
    rcases lt_trichotomy A.rank (Fintype.card I - Fintype.card T) with ha | ha | ha
    · left
      refine ⟨ha, ?_⟩
      by_contra hb
      obtain ⟨X, Y, Z, hne⟩ := gen_nonzero (T := T) B (by omega)
      rw [← h, gen_zero A ha] at hne
      exact hne rfl
    · have hb1 : Fintype.card I - Fintype.card T ≤ B.rank := by
        by_contra hb
        obtain ⟨X, Y, Z, hne⟩ := gen_nonzero (T := T) A (by omega)
        rw [h, gen_zero B (by omega)] at hne
        exact hne rfl
      have hb : B.rank = Fintype.card I - Fintype.card T := by
        rcases lt_or_eq_of_le hb1 with hb | hb
        · have := gen_big B A hb (fun X Y Z => (h X Y Z).symm)
          subst this; omega
        · exact hb.symm
      right; left
      exact ⟨ha, hb, gen_mid_fwd A B ha hb h⟩
    · right; right
      exact ⟨ha, gen_big A B ha h⟩
  · rintro (⟨ha, hb⟩ | ⟨ha, hb, hr, hc⟩ | ⟨-, rfl⟩)
    · intro X Y Z
      rw [gen_zero A ha, gen_zero B hb]
    · exact gen_mid_bwd A B ha hb hr hc
    · intro X Y Z; rfl


noncomputable def Mx {n t : ℕ} (A : Matrix (Fin n) (Fin n) (ZMod 2))
    (y : Finset ((Fin n ⊕ Fin t) × (Fin n ⊕ Fin t))) : Matrix (Fin n ⊕ Fin t) (Fin n ⊕ Fin t) (ZMod 2) :=
  fromBlocks A (Matrix.of fun u v => if (Sum.inl u, Sum.inr v) ∈ y then 1 else 0)
    (Matrix.of fun u v => if (Sum.inr u, Sum.inl v) ∈ y then 1 else 0)
    (Matrix.of fun u v => if (Sum.inr u, Sum.inr v) ∈ y then 1 else 0)

lemma ite_ne (x : ZMod 2) [Decidable (¬ x = 0)] : (if ¬ x = 0 then (1 : ZMod 2) else 0) = x := by
  by_cases h : x = 0
  · simp [h]
  · simp [h, ne_zero_eq_one x h]

lemma ite_ne' (x : ZMod 2) [Decidable (x = 0)] : (if x = 0 then (0 : ZMod 2) else 1) = x := by
  by_cases h : x = 0
  · simp [h]
  · simp [h, ne_zero_eq_one x h]

lemma sign_cast {J : Type} [Fintype J] [DecidableEq J] (σ : Equiv.Perm J) :
    ((Equiv.Perm.sign σ : ℤ) : ZMod 2) = 1 := by
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> rw [h] <;> decide

open Classical in
lemma count_cast {n t : ℕ} (A : Matrix (Fin n) (Fin n) (ZMod 2))
    (y : Finset ((Fin n ⊕ Fin t) × (Fin n ⊕ Fin t))) :
    (((Finset.univ.filter (fun π : Equiv.Perm (Fin n ⊕ Fin t) => ∀ i : Fin n ⊕ Fin t,
      Sum.elim (fun u : Fin n => Sum.elim (fun v : Fin n => A u v ≠ 0)
        (fun v : Fin t => (i, Sum.inr v) ∈ y) (π i))
        (fun _ : Fin t => (i, π i) ∈ y) i)).card : ℕ) : ZMod 2) = (Mx A y).det := by
  rw [Finset.natCast_card_filter, ← det_transpose, det_apply']
  apply Finset.sum_congr rfl
  intro σ _
  rw [sign_cast, one_mul]
  have hent : ∀ i, (Mx A y)ᵀ (σ i) i = if (Sum.elim (fun u : Fin n => Sum.elim (fun v : Fin n => A u v ≠ 0)
        (fun v : Fin t => (i, Sum.inr v) ∈ y) (σ i))
        (fun _ : Fin t => (i, σ i) ∈ y) i) then 1 else 0 := by
    intro i
    rw [transpose_apply]
    rcases i with u | u
    · rcases σ (Sum.inl u) with v | v
      · simp only [Mx, fromBlocks_apply₁₁, Sum.elim_inl]
        by_cases hh : A u v = 0
        · simp [hh]
        · simp [hh]
          exact ne_zero_eq_one _ hh
      · simp [Mx, fromBlocks] <;> (split_ifs <;> simp_all)
    · rcases σ (Sum.inr u) with v | v <;> simp [Mx, fromBlocks] <;> (split_ifs <;> simp_all)
  simp_rw [hent]
  rw [Fintype.prod_boole]

open Classical in
lemma bridge {n t : ℕ} (A B' : Matrix (Fin n) (Fin n) (ZMod 2)) :
    (∀ y : Finset ((Fin n ⊕ Fin t) × (Fin n ⊕ Fin t)),
      (Finset.univ.filter (fun π : Equiv.Perm (Fin n ⊕ Fin t) => ∀ i : Fin n ⊕ Fin t,
      Sum.elim (fun u : Fin n => Sum.elim (fun v : Fin n => A u v ≠ 0)
        (fun v : Fin t => (i, Sum.inr v) ∈ y) (π i))
        (fun _ : Fin t => (i, π i) ∈ y) i)).card % 2 =
      (Finset.univ.filter (fun π : Equiv.Perm (Fin n ⊕ Fin t) => ∀ i : Fin n ⊕ Fin t,
      Sum.elim (fun u : Fin n => Sum.elim (fun v : Fin n => B' u v ≠ 0)
        (fun v : Fin t => (i, Sum.inr v) ∈ y) (π i))
        (fun _ : Fin t => (i, π i) ∈ y) i)).card % 2) ↔ Φeq (T := Fin t) A B' := by
  simp_rw [← ZMod.natCast_eq_natCast_iff', count_cast]
  constructor
  · intro h X Y Z
    let y : Finset ((Fin n ⊕ Fin t) × (Fin n ⊕ Fin t)) :=
      Finset.univ.filter (fun p => fromBlocks (0 : Matrix (Fin n) (Fin n) (ZMod 2)) X Y Z p.1 p.2 ≠ 0)
    have hM : ∀ C : Matrix (Fin n) (Fin n) (ZMod 2), Mx C y = fromBlocks C X Y Z := by
      intro C
      ext (i | i) (j | j) <;> simp only [Mx, y, fromBlocks_apply₁₁, fromBlocks_apply₁₂,
        fromBlocks_apply₂₁, fromBlocks_apply₂₂, Matrix.of_apply, Finset.mem_filter, Finset.mem_univ,
        true_and] <;> first | rfl | exact ite_ne _
    have := h y
    rw [hM, hM] at this
    exact this
  · intro h y
    exact h _ _ _

open Classical in
lemma final_std (n t : ℕ) (A B' : Matrix (Fin n) (Fin n) (ZMod 2)) :
    (∀ y : Finset ((Fin n ⊕ Fin t) × (Fin n ⊕ Fin t)),
      (Finset.univ.filter (fun π : Equiv.Perm (Fin n ⊕ Fin t) => ∀ i : Fin n ⊕ Fin t,
      Sum.elim (fun u : Fin n => Sum.elim (fun v : Fin n => A u v ≠ 0)
        (fun v : Fin t => (i, Sum.inr v) ∈ y) (π i))
        (fun _ : Fin t => (i, π i) ∈ y) i)).card % 2 =
      (Finset.univ.filter (fun π : Equiv.Perm (Fin n ⊕ Fin t) => ∀ i : Fin n ⊕ Fin t,
      Sum.elim (fun u : Fin n => Sum.elim (fun v : Fin n => B' u v ≠ 0)
        (fun v : Fin t => (i, Sum.inr v) ∈ y) (π i))
        (fun _ : Fin t => (i, π i) ∈ y) i)).card % 2) ↔
    (A.rank < n - t ∧ B'.rank < n - t) ∨
    (A.rank = n - t ∧ B'.rank = n - t ∧
      Submodule.span (ZMod 2) (Set.range (fun i => A i)) = Submodule.span (ZMod 2) (Set.range (fun i => B' i)) ∧
      Submodule.span (ZMod 2) (Set.range (fun j => fun i => A i j)) =
        Submodule.span (ZMod 2) (Set.range (fun j => fun i => B' i j))) ∨
    (n - t < A.rank ∧ A = B') := by
  have hm := main (T := Fin t) A B'
  simp only [Fintype.card_fin] at hm
  exact (bridge A B').trans hm

end PEqualNP.Outside.L_meta_61166

theorem PEqualNP.Outside.L_meta_61166 :
letI : ∀ P : Prop, Decidable P := Classical.propDecidable
∀ n t : Nat,
  let I := Fin n
  let T := Fin t
  let J := I ⊕ T
  let F := ZMod 2
  let B := Matrix I I F
  let count := fun (A : B) (y : Finset (J × J)) =>
    (Finset.univ.filter (fun π : Equiv.Perm J => ∀ i : J,
      Sum.elim (fun u : I => Sum.elim (fun v : I => A u v ≠ 0)
        (fun v : T => (i, Sum.inr v) ∈ y) (π i))
        (fun _ : T => (i, π i) ∈ y) i)).card % 2
  let rows := fun (A : B) => Submodule.span F (Set.range (fun i : I => A i))
  let cols := fun (A : B) => Submodule.span F (Set.range (fun j : I => fun i : I => A i j))
  let s := n-t
  ∀ A B' : B, ((∀ y, count A y = count B' y) ↔
    (A.rank < s ∧ B'.rank < s) ∨
    (A.rank = s ∧ B'.rank = s ∧ rows A = rows B' ∧ cols A = cols B') ∨
    (s < A.rank ∧ A = B')) := by
  intro n t I T J F B count rows cols s A B'
  convert PEqualNP.Outside.L_meta_61166.final_std n t A B'
