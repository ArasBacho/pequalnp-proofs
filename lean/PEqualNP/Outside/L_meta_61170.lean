import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_61170

open Finset

abbrev F := ZMod 2

theorem z2 : ∀ a : F, a ≠ 0 ↔ a = 1 := by decide

theorem z2ne : ∀ a b : F, a ≠ b ↔ (a ≠ 0 ↔ ¬ b ≠ 0) := by decide

theorem z2eq : ∀ a b : F, (a ≠ 0 ↔ b ≠ 0) → a = b := by decide

section gen
variable {n : ℕ} {ι : Type*} [DecidableEq ι]

def Wf (f : ι → (Fin n → F)) (S : Finset ι) : Submodule F (Fin n → F) :=
  Submodule.span F (f '' ↑S)

theorem Wf_mono (f : ι → (Fin n → F)) {S S' : Finset ι} (h : S ⊆ S') : Wf f S ≤ Wf f S' :=
  Submodule.span_mono (Set.image_mono (by simpa using h))

theorem mem_Wf (f : ι → (Fin n → F)) {S : Finset ι} {i : ι} (h : i ∈ S) : f i ∈ Wf f S :=
  Submodule.subset_span ⟨i, h, rfl⟩

theorem finrank_Wf (f : ι → (Fin n → F)) (S : Finset ι) :
    Module.finrank F (Wf f S) ≤ S.card := by
  unfold Wf
  have : f '' ↑S = ↑(S.image f) := by simp
  rw [this]
  exact (finrank_span_finset_le_card _).trans card_image_le

theorem finrank_sup_Wf (U : Submodule F (Fin n → F)) (f : ι → (Fin n → F)) (S : Finset ι) :
    Module.finrank F ↥(U ⊔ Wf f S) ≤ Module.finrank F U + S.card :=
  (Submodule.finrank_add_le_finrank_add_finrank _ _).trans (by have := finrank_Wf f S; omega)

theorem top_bound (U : Submodule F (Fin n → F)) (f : ι → (Fin n → F)) (S : Finset ι)
    (h : U ⊔ Wf f S = ⊤) : n ≤ Module.finrank F U + S.card := by
  have := finrank_sup_Wf U f S
  rw [h, finrank_top, Module.finrank_fin_fun] at this
  exact this

theorem finrank_le_n (U : Submodule F (Fin n → F)) : Module.finrank F U ≤ n := by
  have := Submodule.finrank_le U
  rwa [Module.finrank_fin_fun] at this

theorem sum_mem_Wf [Fintype ι] (f : ι → (Fin n → F)) (S : Finset ι) (g : ι → F)
    (hg : ∀ i ∉ S, g i = 0) : ∑ i, g i • f i ∈ Wf f S := by
  refine Submodule.sum_mem _ (fun i _ => ?_)
  by_cases hi : i ∈ S
  · exact Submodule.smul_mem _ _ (mem_Wf f hi)
  · rw [hg i hi, zero_smul]; exact Submodule.zero_mem _

theorem mem_Wf_iff [Fintype ι] (f : ι → (Fin n → F)) (S : Finset ι) (v : Fin n → F) :
    v ∈ Wf f S ↔ ∃ g : ι → F, (∀ i ∉ S, g i = 0) ∧ ∑ i, g i • f i = v := by
  constructor
  · intro hv
    obtain ⟨l, hl, rfl⟩ := (Finsupp.mem_span_image_iff_linearCombination F).mp hv
    refine ⟨l, fun i hi => ?_, ?_⟩
    · by_contra h
      exact hi (hl (Finsupp.mem_support_iff.mpr h))
    · rw [Finsupp.linearCombination_apply, Finsupp.sum_fintype]
      intro i; simp
  · rintro ⟨g, hg, rfl⟩
    exact sum_mem_Wf f S g hg

theorem sum_split [Fintype ι] (f : ι → (Fin n → F)) (S : Finset ι) (g : ι → F)
    (hg : ∀ i ∉ S, g i = 0) {s : ι} (hs : g s = 1) :
    ∃ w ∈ Wf f (S.erase s), ∑ i, g i • f i = f s + w := by
  refine ⟨∑ i ∈ univ.erase s, g i • f i, ?_, ?_⟩
  · refine Submodule.sum_mem _ (fun i hi => ?_)
    by_cases h : i ∈ S
    · exact Submodule.smul_mem _ _ (mem_Wf f (mem_erase.mpr ⟨(mem_erase.mp hi).1, h⟩))
    · rw [hg i h, zero_smul]; exact Submodule.zero_mem _
  · rw [← add_sum_erase _ _ (mem_univ s), hs, one_smul]

theorem finrank_sup_single (p : Submodule F (Fin n → F)) {v : Fin n → F} (hv : v ∉ p) :
    Module.finrank F ↥(p ⊔ Submodule.span F {v}) = Module.finrank F p + 1 := by
  have hv0 : v ≠ 0 := fun h => hv (h ▸ p.zero_mem)
  have h1 := Submodule.finrank_sup_add_finrank_inf_eq p (Submodule.span F {v})
  have h2 : p ⊓ Submodule.span F {v} = ⊥ :=
    ((Submodule.disjoint_span_singleton' hv0).mpr hv).eq_bot
  rw [h2, finrank_bot, finrank_span_singleton hv0] at h1
  omega

theorem sup_insert_eq (U : Submodule F (Fin n → F)) (f : ι → (Fin n → F)) (a : ι) (K : Finset ι) :
    U ⊔ Wf f (insert a K) = (U ⊔ Wf f K) ⊔ Submodule.span F {f a} := by
  simp only [Wf, coe_insert, Set.image_insert_eq, Submodule.span_insert]
  rw [sup_comm (Submodule.span F {f a}), sup_assoc]

theorem exists_basis_sub (U : Submodule F (Fin n → F)) (f : ι → (Fin n → F)) (K : Finset ι) :
    ∃ K' ⊆ K, U ⊔ Wf f K' = U ⊔ Wf f K ∧
      Module.finrank F ↥(U ⊔ Wf f K) = Module.finrank F U + K'.card := by
  induction K using Finset.induction_on with
  | empty => exact ⟨∅, subset_refl _, rfl, by
      have h0 : Wf f (∅ : Finset ι) = ⊥ := by unfold Wf; simp
      rw [h0, sup_bot_eq, card_empty, add_zero]⟩
  | insert a K ha ih =>
    obtain ⟨K', hsub, heq, hrk⟩ := ih
    by_cases hm : f a ∈ U ⊔ Wf f K
    · have : U ⊔ Wf f (insert a K) = U ⊔ Wf f K := by
        rw [sup_insert_eq]
        exact sup_eq_left.mpr ((Submodule.span_singleton_le_iff_mem _ _).mpr hm)
      refine ⟨K', hsub.trans (subset_insert _ _), ?_, ?_⟩
      · rw [this]; exact heq
      · rw [this]; exact hrk
    · refine ⟨insert a K', insert_subset_insert _ hsub, ?_, ?_⟩
      · rw [sup_insert_eq, sup_insert_eq, heq]
      · rw [sup_insert_eq, finrank_sup_single _ hm, hrk,
          card_insert_of_notMem (fun h => ha (hsub h))]
        ring

end gen

section mat
variable {n t : ℕ}

def Acol (A : Matrix (Fin n) (Fin n) F) : Fin n → (Fin n → F) := fun j i => A i j
def xcol (x : Matrix (Fin n) (Fin t) F) : Fin t → (Fin n → F) := fun k i => x i k
def col (A : Matrix (Fin n) (Fin n) F) (x : Matrix (Fin n) (Fin t) F) :
    Fin n ⊕ Fin t → (Fin n → F) := Sum.elim (Acol A) (xcol x)
def Mt (A : Matrix (Fin n) (Fin n) F) (x : Matrix (Fin n) (Fin t) F)
    (y : Matrix (Fin t) (Fin n ⊕ Fin t) F) : Matrix (Fin n ⊕ Fin t) (Fin n ⊕ Fin t) F :=
  Matrix.of fun u c => Sum.elim (fun u => col A x c u) (fun u => y u c) u
def Nm (A : Matrix (Fin n) (Fin n) F) (x : Matrix (Fin n) (Fin t) F) :
    Matrix (Fin n) (Fin n ⊕ Fin t) F := Matrix.of fun i j => col A x j i

theorem prod_z2 {ι : Type*} [Fintype ι] (f : ι → F) [Decidable (∀ i, f i ≠ 0)] :
    ∏ i, f i = if ∀ i, f i ≠ 0 then 1 else 0 := by
  split_ifs with h
  · exact Finset.prod_eq_one (fun i _ => (z2 _).mp (h i))
  · push Not at h
    obtain ⟨i, hi⟩ := h
    exact Finset.prod_eq_zero (mem_univ i) hi

theorem entry (A : Matrix (Fin n) (Fin n) F) (x : Matrix (Fin n) (Fin t) F)
    (y : Matrix (Fin t) (Fin n ⊕ Fin t) F) (u c : Fin n ⊕ Fin t) :
    Mt A x y u c ≠ 0 ↔ Sum.elim (fun u : Fin n => Sum.elim (fun v : Fin n => A u v ≠ 0)
          (fun v : Fin t => x u v ≠ 0) c) (fun u : Fin t => y u c ≠ 0) u := by
  rcases u with u | u <;> rcases c with c | c <;> rfl

theorem obs_eq (A : Matrix (Fin n) (Fin n) F) (x : Matrix (Fin n) (Fin t) F)
    (y : Matrix (Fin t) (Fin n ⊕ Fin t) F) (fi : Fintype (Equiv.Perm (Fin n ⊕ Fin t)))
    (inst : DecidablePred fun π : Equiv.Perm (Fin n ⊕ Fin t) => ∀ i : Fin n ⊕ Fin t,
        Sum.elim (fun u : Fin n => Sum.elim (fun v : Fin n => A u v ≠ 0)
          (fun v : Fin t => x u v ≠ 0) (π i)) (fun u : Fin t => y u (π i) ≠ 0) i) :
    ((@Finset.filter _ (fun π : Equiv.Perm (Fin n ⊕ Fin t) => ∀ i : Fin n ⊕ Fin t,
        Sum.elim (fun u : Fin n => Sum.elim (fun v : Fin n => A u v ≠ 0)
          (fun v : Fin t => x u v ≠ 0) (π i)) (fun u : Fin t => y u (π i) ≠ 0) i) inst
          (@Finset.univ _ fi)).card : F) = (Mt A x y).det := by
  classical
  obtain rfl : fi = Equiv.instFintype := Subsingleton.elim _ _
  rw [← Matrix.det_transpose, Matrix.det_apply, Finset.card_filter, Nat.cast_sum]
  refine Finset.sum_congr rfl (fun σ _ => ?_)
  have hs : ∀ a : F, Equiv.Perm.sign σ • a = a := by
    intro a
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h
    · simp [h]
    · rw [h, Units.neg_smul, one_smul]; exact ZMod.neg_eq_self_mod_two a
  rw [hs, prod_z2]
  simp only [Matrix.transpose_apply, entry]
  split_ifs <;> simp_all

theorem mulVec_inl (A : Matrix (Fin n) (Fin n) F) (x : Matrix (Fin n) (Fin t) F)
    (y : Matrix (Fin t) (Fin n ⊕ Fin t) F) (w : Fin n ⊕ Fin t → F) (i : Fin n) :
    (Mt A x y).mulVec w (Sum.inl i) = (∑ j, w j • col A x j) i := by
  simp only [Matrix.mulVec, dotProduct, Mt, Matrix.of_apply, Sum.elim_inl, Finset.sum_apply,
    Pi.smul_apply, smul_eq_mul, mul_comm]

theorem mulVec_inr (A : Matrix (Fin n) (Fin n) F) (x : Matrix (Fin n) (Fin t) F)
    (y : Matrix (Fin t) (Fin n ⊕ Fin t) F) (w : Fin n ⊕ Fin t → F) (k : Fin t) :
    (Mt A x y).mulVec w (Sum.inr k) = ∑ j, y k j * w j := by
  simp only [Matrix.mulVec, dotProduct, Mt, Matrix.of_apply, Sum.elim_inr]

theorem Nm_mulVec (A : Matrix (Fin n) (Fin n) F) (x : Matrix (Fin n) (Fin t) F)
    (w : Fin n ⊕ Fin t → F) : (Nm A x).mulVec w = ∑ j, w j • col A x j := by
  funext i
  simp only [Matrix.mulVec, dotProduct, Nm, Matrix.of_apply, Finset.sum_apply,
    Pi.smul_apply, smul_eq_mul, mul_comm]

theorem col_mem (A : Matrix (Fin n) (Fin n) F) (x : Matrix (Fin n) (Fin t) F) (j) :
    col A x j ∈ Wf (Acol A) univ ⊔ Wf (xcol x) univ := by
  rcases j with j | j
  · exact Submodule.mem_sup_left (mem_Wf _ (mem_univ j))
  · exact Submodule.mem_sup_right (mem_Wf _ (mem_univ j))

theorem sum_col_mem (A : Matrix (Fin n) (Fin n) F) (x : Matrix (Fin n) (Fin t) F)
    (w : Fin n ⊕ Fin t → F) :
    ∑ j, w j • col A x j ∈ Wf (Acol A) univ ⊔ Wf (xcol x) univ :=
  Submodule.sum_mem _ (fun j _ => Submodule.smul_mem _ _ (col_mem A x j))

theorem span_of_det (A : Matrix (Fin n) (Fin n) F) (x : Matrix (Fin n) (Fin t) F)
    (y : Matrix (Fin t) (Fin n ⊕ Fin t) F) (h : (Mt A x y).det ≠ 0) :
    Wf (Acol A) univ ⊔ Wf (xcol x) univ = ⊤ := by
  have hu : IsUnit (Mt A x y) := (Matrix.isUnit_iff_isUnit_det _).mpr (Ne.isUnit h)
  have hs := Matrix.mulVec_surjective_iff_isUnit.mpr hu
  rw [eq_top_iff]
  intro b _
  obtain ⟨w, hw⟩ := hs (Sum.elim b 0)
  have : b = ∑ j, w j • col A x j := by
    funext i
    rw [← mulVec_inl A x y w i, hw]; rfl
  rw [this]; exact sum_col_mem A x w

theorem range_Nm (A : Matrix (Fin n) (Fin n) F) (x : Matrix (Fin n) (Fin t) F) :
    LinearMap.range (Nm A x).mulVecLin = Wf (Acol A) univ ⊔ Wf (xcol x) univ := by
  rw [Matrix.range_mulVecLin]
  have : (Nm A x).col = col A x := rfl
  rw [this, col, Set.Sum.elim_range, Submodule.span_union]
  simp [Wf]

theorem det_eq_of_ker (A : Matrix (Fin n) (Fin n) F) (x x' : Matrix (Fin n) (Fin t) F)
    (hx : Wf (Acol A) univ ⊔ Wf (xcol x) univ = ⊤)
    (hx' : Wf (Acol A) univ ⊔ Wf (xcol x') univ = ⊤)
    (hker : ∀ w : Fin n ⊕ Fin t → F, ∑ j, w j • col A x j = 0 → ∑ j, w j • col A x' j = 0)
    (y : Matrix (Fin t) (Fin n ⊕ Fin t) F) : (Mt A x y).det = (Mt A x' y).det := by
  obtain ⟨R, hR⟩ := LinearMap.exists_rightInverse_of_surjective (Nm A x).mulVecLin
    (by rw [range_Nm, hx])
  have hR' : ∀ v, (Nm A x).mulVec (R v) = v := fun v => by
    have := LinearMap.congr_fun hR v
    simpa using this
  set G : Matrix (Fin n) (Fin n) F := LinearMap.toMatrix' ((Nm A x').mulVecLin ∘ₗ R) with hGdef
  have key : ∀ w, (G * Nm A x).mulVec w = (Nm A x').mulVec w := by
    intro w
    rw [← Matrix.mulVec_mulVec, hGdef, LinearMap.toMatrix'_mulVec]
    simp only [LinearMap.coe_comp, Function.comp_apply, Matrix.mulVecLin_apply]
    have h0 : (Nm A x).mulVec (w - R ((Nm A x).mulVec w)) = 0 := by
      rw [Matrix.mulVec_sub, hR', sub_self]
    have h1 := hker _ (by rw [← Nm_mulVec]; exact h0)
    rw [← Nm_mulVec, Matrix.mulVec_sub, sub_eq_zero] at h1
    exact h1.symm
  have hG : G * Nm A x = Nm A x' := by
    ext i j
    have := congrFun (key (Pi.single j 1)) i
    simpa [Matrix.mulVec_single_one] using this
  have hGu : IsUnit G := by
    apply Matrix.mulVec_surjective_iff_isUnit.mp
    intro v
    have hs : LinearMap.range (Nm A x').mulVecLin = ⊤ := by rw [range_Nm, hx']
    obtain ⟨w, hw⟩ := LinearMap.range_eq_top.mp hs v
    refine ⟨(Nm A x).mulVec w, ?_⟩
    rw [Matrix.mulVec_mulVec, hG]; exact hw
  have hdet : G.det = 1 := (z2 _).mp ((Matrix.isUnit_iff_isUnit_det G).mp hGu).ne_zero
  have hM : Mt A x' y = Matrix.fromBlocks G 0 0 1 * Mt A x y := by
    ext u c
    rcases u with i | k
    · have := congrFun (congrFun hG i) c
      simp only [Matrix.mul_apply, Nm, Matrix.of_apply] at this
      simp only [Matrix.mul_apply, Fintype.sum_sum_type, Matrix.fromBlocks_apply₁₁,
        Matrix.fromBlocks_apply₁₂, Matrix.zero_apply, zero_mul, Finset.sum_const_zero, add_zero]
      simp only [Mt, Matrix.of_apply, Sum.elim_inl]
      exact this.symm
    · simp only [Matrix.mul_apply, Fintype.sum_sum_type, Matrix.fromBlocks_apply₂₁,
        Matrix.fromBlocks_apply₂₂, Matrix.zero_apply, zero_mul, Finset.sum_const_zero, zero_add,
        Matrix.one_apply]
      simp [Mt]
  rw [hM, Matrix.det_mul, Matrix.det_fromBlocks_zero₂₁, hdet, Matrix.det_one]
  ring

end mat

section mtc
variable {n t : ℕ}

def oldS (z : Matrix (Fin t) (Fin n ⊕ Fin t) F) : Finset (Fin n) :=
  univ.filter fun j => ∀ i, z i (Sum.inl j) = 0
def portsS (z : Matrix (Fin t) (Fin n ⊕ Fin t) F) : Finset (Fin t) :=
  univ.filter fun k => ∀ i, z i (Sum.inr k) = 0
def IsMt (z : Matrix (Fin t) (Fin n ⊕ Fin t) F) : Prop :=
  ∃ c : Fin t → Fin n ⊕ Fin t, Function.Injective c ∧ ∀ i j, z i j = if j = c i then 1 else 0

theorem mem_filter' {α : Type*} [Fintype α] (p : α → Prop) (inst : DecidablePred p) (a : α) :
    a ∈ @Finset.filter α p inst univ ↔ p a := by
  haveI := inst
  simp

theorem isMt_of (z : Matrix (Fin t) (Fin n ⊕ Fin t) F)
    (i1 : ∀ i, DecidablePred fun j => z i j ≠ 0) (i2 : ∀ j, DecidablePred fun i => z i j ≠ 0)
    (h1 : ∀ i, (@Finset.filter _ (fun j => z i j ≠ 0) (i1 i) univ).card = 1)
    (h2 : ∀ j, (@Finset.filter _ (fun i => z i j ≠ 0) (i2 j) univ).card ≤ 1) : IsMt z := by
  have h : ∀ i, ∃ a, @Finset.filter _ (fun j => z i j ≠ 0) (i1 i) univ = {a} :=
    fun i => Finset.card_eq_one.mp (h1 i)
  choose c hc using h
  have hm : ∀ i j, z i j ≠ 0 ↔ j = c i := by
    intro i j
    rw [← mem_filter' _ (i1 i) j, hc i, mem_singleton]
  refine ⟨c, ?_, ?_⟩
  · intro i i' hii
    have := Finset.card_le_one.mp (h2 (c i)) i ((mem_filter' _ _ i).mpr ((hm i _).mpr rfl)) i'
      ((mem_filter' _ _ i').mpr ((hm i' _).mpr hii))
    exact this
  · intro i j
    by_cases hj : j = c i
    · rw [if_pos hj]; exact (z2 _).mp ((hm i j).mpr hj)
    · rw [if_neg hj]; by_contra h; exact hj ((hm i j).mp h)

theorem char (A : Matrix (Fin n) (Fin n) F) (x : Matrix (Fin n) (Fin t) F)
    (z : Matrix (Fin t) (Fin n ⊕ Fin t) F) (hz : IsMt z) :
    ((Mt A x z).det ≠ 0 ↔ Wf (Acol A) (oldS z) ⊔ Wf (xcol x) (portsS z) = ⊤) ∧
      (oldS z).card + (portsS z).card = n := by
  obtain ⟨c, hc, hzc⟩ := hz
  have hzero : ∀ i j, z i j = 0 ↔ c i ≠ j := by
    intro i j; rw [hzc]; by_cases h : j = c i <;> simp [h, eq_comm]
  have memO : ∀ j, j ∈ oldS z ↔ ∀ i, c i ≠ Sum.inl j := by
    intro j; simp [oldS, hzero]
  have memP : ∀ k, k ∈ portsS z ↔ ∀ i, c i ≠ Sum.inr k := by
    intro k; simp [portsS, hzero]
  set Z := Wf (Acol A) (oldS z) ⊔ Wf (xcol x) (portsS z) with hZ
  have colZ : ∀ j, (∀ i, c i ≠ j) → col A x j ∈ Z := by
    intro j hj
    rcases j with j | j
    · exact Submodule.mem_sup_left (mem_Wf _ ((memO j).mpr hj))
    · exact Submodule.mem_sup_right (mem_Wf _ ((memP j).mpr hj))
  have hinr : ∀ w k, ((Mt A x z).mulVec w) (Sum.inr k) = w (c k) := by
    intro w k
    rw [mulVec_inr]
    simp only [hzc, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', mem_univ, if_true]
  refine ⟨⟨fun h => ?_, fun h => ?_⟩, ?_⟩
  · have hu : IsUnit (Mt A x z) := (Matrix.isUnit_iff_isUnit_det _).mpr (Ne.isUnit h)
    have hs := Matrix.mulVec_surjective_iff_isUnit.mpr hu
    rw [eq_top_iff]
    intro b _
    obtain ⟨w, hw⟩ := hs (Sum.elim b 0)
    have hb : b = ∑ j, w j • col A x j := by
      funext i
      rw [← mulVec_inl A x z w i, hw]; rfl
    rw [hb]
    refine Submodule.sum_mem _ (fun j _ => ?_)
    by_cases hj : ∀ i, c i ≠ j
    · exact Submodule.smul_mem _ _ (colZ j hj)
    · push Not at hj
      obtain ⟨i, rfl⟩ := hj
      have : w (c i) = 0 := by
        have := hinr w i; rw [hw] at this; simpa using this.symm
      rw [this, zero_smul]; exact Submodule.zero_mem _
  · have hs : Function.Surjective (Mt A x z).mulVec := by
      intro τ
      set w0 : Fin n ⊕ Fin t → F := fun j => ∑ k, if j = c k then τ (Sum.inr k) else 0 with hw0
      have hw0c : ∀ k, w0 (c k) = τ (Sum.inr k) := by
        intro k
        simp only [hw0, hc.eq_iff, Finset.sum_ite_eq, mem_univ, if_true]
      set b : Fin n → F := (fun i => τ (Sum.inl i)) - ∑ j, w0 j • col A x j with hb
      have hbZ : b ∈ Z := by rw [h]; exact Submodule.mem_top
      obtain ⟨p, hp, q, hq, hpq⟩ := Submodule.mem_sup.mp hbZ
      obtain ⟨g1, hg1, rfl⟩ := (mem_Wf_iff _ _ _).mp hp
      obtain ⟨g2, hg2, rfl⟩ := (mem_Wf_iff _ _ _).mp hq
      set g : Fin n ⊕ Fin t → F := Sum.elim g1 g2 with hg
      have hgs : ∑ j, g j • col A x j = b := by
        rw [← hpq, Fintype.sum_sum_type]; rfl
      have hgc : ∀ k, g (c k) = 0 := by
        intro k
        rcases hck : c k with i | i
        · exact hg1 i (fun hi => (memO i).mp hi k hck)
        · exact hg2 i (fun hi => (memP i).mp hi k hck)
      refine ⟨w0 + g, ?_⟩
      funext u
      rcases u with i | k
      · rw [mulVec_inl]
        simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib, hgs, hb]
        simp
      · rw [hinr, Pi.add_apply, hw0c, hgc, add_zero]
    have hu : IsUnit (Mt A x z) := Matrix.mulVec_surjective_iff_isUnit.mp hs
    exact ((Matrix.isUnit_iff_isUnit_det _).mp hu).ne_zero
  · have : (oldS z).disjSum (portsS z) = (univ.image c)ᶜ := by
      ext j
      rcases j with j | j <;> simp [mem_disjSum, memO, memP]
    have h2 := congrArg Finset.card this
    rw [card_disjSum, card_compl, card_image_of_injective _ hc] at h2
    simp at h2
    omega

theorem mk_match (B : Finset (Fin n)) (S : Finset (Fin t)) (h : B.card + S.card = n) :
    ∃ z : Matrix (Fin t) (Fin n ⊕ Fin t) F, IsMt z ∧ oldS z = B ∧ portsS z = S := by
  set C := (B.disjSum S)ᶜ with hC
  have hcard : Fintype.card (Fin t) = Fintype.card ↥C := by
    rw [Fintype.card_coe, hC, card_compl, card_disjSum]; simp; omega
  set e := Fintype.equivOfCardEq hcard
  set c : Fin t → Fin n ⊕ Fin t := fun k => (e k).val with hcdef
  have hcinj : Function.Injective c := fun a b hab => e.injective (Subtype.val_injective hab)
  have hrange : ∀ j, (∃ i, c i = j) ↔ j ∈ C := by
    intro j
    constructor
    · rintro ⟨i, rfl⟩; exact (e i).2
    · intro hj; exact ⟨e.symm ⟨j, hj⟩, by simp [hcdef]⟩
  refine ⟨Matrix.of fun i j => if j = c i then 1 else 0, ⟨c, hcinj, fun i j => rfl⟩, ?_, ?_⟩
  · ext j
    have hrO : (∃ i, c i = Sum.inl j) ↔ j ∉ B := by
      rw [hrange, hC, mem_compl, inl_mem_disjSum]
    rw [oldS, Finset.mem_filter]
    simp only [mem_univ, true_and, Matrix.of_apply]
    constructor
    · intro hj; by_contra hb
      obtain ⟨i, hi⟩ := hrO.mpr hb
      have := hj i; rw [if_pos hi.symm] at this; exact one_ne_zero this
    · intro hb i; rw [if_neg]; intro hi
      exact hrO.mp ⟨i, hi.symm⟩ hb
  · ext j
    have hrO : (∃ i, c i = Sum.inr j) ↔ j ∉ S := by
      rw [hrange, hC, mem_compl, inr_mem_disjSum]
    rw [portsS, Finset.mem_filter]
    simp only [mem_univ, true_and, Matrix.of_apply]
    constructor
    · intro hj; by_contra hb
      obtain ⟨i, hi⟩ := hrO.mpr hb
      have := hj i; rw [if_pos hi.symm] at this; exact one_ne_zero this
    · intro hb i; rw [if_neg]; intro hi
      exact hrO.mp ⟨i, hi.symm⟩ hb

end mtc

section core
variable {n t : ℕ} (A : Matrix (Fin n) (Fin n) F)

theorem get_S0 (x : Matrix (Fin n) (Fin t) F)
    (hG : Wf (Acol A) univ ⊔ Wf (xcol x) univ = ⊤) :
    ∃ S0 : Finset (Fin t), Wf (Acol A) univ ⊔ Wf (xcol x) S0 = ⊤ ∧
      S0.card = n - Module.finrank F (Wf (Acol A) univ) := by
  obtain ⟨K', -, heq, hrk⟩ := exists_basis_sub (Wf (Acol A) univ) (xcol x) univ
  rw [hG, finrank_top, Module.finrank_fin_fun] at hrk
  exact ⟨K', heq.trans hG, by omega⟩

theorem drop (x : Matrix (Fin n) (Fin t) F) (S0 : Finset (Fin t))
    (hS : Wf (Acol A) univ ⊔ Wf (xcol x) S0 = ⊤)
    (hc : S0.card = n - Module.finrank F (Wf (Acol A) univ)) (s : Fin t) (hs : s ∈ S0) :
    Wf (Acol A) univ ⊔ Wf (xcol x) (S0.erase s) ≠ ⊤ := fun h => by
  have h1 := top_bound _ _ _ h
  rw [card_erase_of_mem hs] at h1
  have h2 := card_pos.mpr ⟨s, hs⟩
  have h3 := finrank_le_n (Wf (Acol A) univ)
  omega

theorem indep (x : Matrix (Fin n) (Fin t) F) (S0 : Finset (Fin t))
    (hS : Wf (Acol A) univ ⊔ Wf (xcol x) S0 = ⊤)
    (hc : S0.card = n - Module.finrank F (Wf (Acol A) univ)) (γ : Fin t → F)
    (hγ : ∀ s ∉ S0, γ s = 0) (hV : ∑ s, γ s • xcol x s ∈ Wf (Acol A) univ) : ∀ s, γ s = 0 := by
  intro s
  by_contra hne
  have hs1 := (z2 _).mp hne
  have hsS : s ∈ S0 := by by_contra h; exact hne (hγ s h)
  obtain ⟨w, hw, heq⟩ := sum_split (xcol x) S0 γ hγ hs1
  apply drop A x S0 hS hc s hsS
  rw [eq_top_iff, ← hS]
  apply sup_le le_sup_left
  apply Submodule.span_le.mpr
  rintro _ ⟨i, hi, rfl⟩
  by_cases his : i = s
  · subst his
    have : xcol x i = ∑ s, γ s • xcol x s - w := by rw [heq]; abel
    rw [this]
    exact sub_mem (Submodule.mem_sup_left hV) (Submodule.mem_sup_right hw)
  · exact Submodule.mem_sup_right (mem_Wf _ (mem_erase.mpr ⟨his, hi⟩))

theorem exch (x : Matrix (Fin n) (Fin t) F) (S0 : Finset (Fin t))
    (hS : Wf (Acol A) univ ⊔ Wf (xcol x) S0 = ⊤)
    (hc : S0.card = n - Module.finrank F (Wf (Acol A) univ)) (k : Fin t) (hk : k ∉ S0)
    (s : Fin t) (hs : s ∈ S0) (a : Fin n → F) (ha : a ∈ Wf (Acol A) univ) (c : Fin t → F)
    (hc0 : ∀ i ∉ S0, c i = 0) (hdec : xcol x k = a + ∑ i, c i • xcol x i) :
    (Wf (Acol A) univ ⊔ Wf (xcol x) (insert k (S0.erase s)) = ⊤ ↔ c s ≠ 0) := by
  constructor
  · intro htop hcs
    apply drop A x S0 hS hc s hs
    rw [eq_top_iff, ← htop]
    apply sup_le le_sup_left
    apply Submodule.span_le.mpr
    rintro _ ⟨i, hi, rfl⟩
    rcases mem_insert.mp hi with rfl | hi'
    · rw [hdec]
      refine add_mem (Submodule.mem_sup_left ha) (Submodule.mem_sup_right
        (sum_mem_Wf _ _ c (fun j hj => ?_)))
      by_cases h : j = s
      · subst h; exact hcs
      · exact hc0 j (fun h' => hj (mem_erase.mpr ⟨h, h'⟩))
    · exact Submodule.mem_sup_right (mem_Wf _ hi')
  · intro hcs
    obtain ⟨w, hw, heq⟩ := sum_split (xcol x) S0 c hc0 ((z2 _).mp hcs)
    rw [eq_top_iff, ← hS]
    apply sup_le le_sup_left
    apply Submodule.span_le.mpr
    rintro _ ⟨i, hi, rfl⟩
    by_cases his : i = s
    · subst his
      have : xcol x i = xcol x k - a - w := by rw [hdec, heq]; abel
      rw [this]
      exact sub_mem (sub_mem (Submodule.mem_sup_right (mem_Wf _ (mem_insert_self _ _)))
        (Submodule.mem_sup_left ha))
        (Submodule.mem_sup_right (Wf_mono _ (subset_insert _ _) hw))
    · exact Submodule.mem_sup_right (mem_Wf _ (mem_insert_of_mem (mem_erase.mpr ⟨his, hi⟩)))

theorem hyp (x : Matrix (Fin n) (Fin t) F) (S0 : Finset (Fin t))
    (hS : Wf (Acol A) univ ⊔ Wf (xcol x) S0 = ⊤)
    (hc : S0.card = n - Module.finrank F (Wf (Acol A) univ)) (k : Fin t)
    (a : Fin n → F) (ha : a ∈ Wf (Acol A) univ) (c : Fin t → F)
    (hc0 : ∀ i ∉ S0, c i = 0) (hdec : xcol x k = a + ∑ i, c i • xcol x i)
    (H : Submodule F (Fin n → F)) (hH : H ≤ Wf (Acol A) univ)
    (hHr : Module.finrank F H + 1 = Module.finrank F (Wf (Acol A) univ)) :
    (H ⊔ Wf (xcol x) (insert k S0) = ⊤ ↔ a ∉ H) := by
  constructor
  · intro htop haH
    have hle : H ⊔ Wf (xcol x) (insert k S0) ≤ H ⊔ Wf (xcol x) S0 := by
      apply sup_le le_sup_left
      apply Submodule.span_le.mpr
      rintro _ ⟨i, hi, rfl⟩
      rcases mem_insert.mp hi with rfl | hi'
      · rw [hdec]
        exact add_mem (Submodule.mem_sup_left haH)
          (Submodule.mem_sup_right (sum_mem_Wf _ _ c hc0))
      · exact Submodule.mem_sup_right (mem_Wf _ hi')
    rw [htop] at hle
    have h1 := top_bound H (xcol x) S0 (top_unique hle)
    have h3 := finrank_le_n (Wf (Acol A) univ)
    omega
  · intro haH
    have hHa : H ⊔ Submodule.span F {a} = Wf (Acol A) univ :=
      Submodule.eq_of_le_of_finrank_eq
        (sup_le hH ((Submodule.span_singleton_le_iff_mem _ _).mpr ha))
        (by rw [finrank_sup_single _ haH, hHr])
    have hamem : a ∈ Wf (xcol x) (insert k S0) := by
      have : a = xcol x k - ∑ i, c i • xcol x i := by rw [hdec]; abel
      rw [this]
      exact sub_mem (mem_Wf _ (mem_insert_self _ _))
        (Wf_mono _ (subset_insert _ _) (sum_mem_Wf _ _ c hc0))
    rw [eq_top_iff, ← hS]
    apply sup_le
    · rw [← hHa]
      exact sup_le le_sup_left
        ((Submodule.span_singleton_le_iff_mem _ _).mpr (Submodule.mem_sup_right hamem))
    · exact le_sup_of_le_right (Wf_mono _ (subset_insert _ _))

theorem z2cases : ∀ μ : F, μ = 0 ∨ μ = 1 := by decide

theorem xor_lem (H V : Submodule F (Fin n → F)) (hH : H ≤ V)
    (hr : Module.finrank F H + 1 = Module.finrank F V) (a a' : Fin n → F) (ha : a ∈ V)
    (ha' : a' ∈ V) (hd : a' - a ∉ H) : (a ∉ H ↔ ¬ a' ∉ H) := by
  by_cases h1 : a ∈ H <;> by_cases h2 : a' ∈ H
  · exact absurd (sub_mem h2 h1) hd
  · simp [h1, h2]
  · simp [h1, h2]
  · exfalso
    have hHa : H ⊔ Submodule.span F {a} = V :=
      Submodule.eq_of_le_of_finrank_eq
        (sup_le hH ((Submodule.span_singleton_le_iff_mem _ _).mpr ha))
        (by rw [finrank_sup_single _ h1, hr])
    rw [← hHa] at ha'
    obtain ⟨h, hh, y, hy, hsum⟩ := Submodule.mem_sup.mp ha'
    obtain ⟨μ, rfl⟩ := Submodule.mem_span_singleton.mp hy
    rcases z2cases μ with rfl | rfl
    · apply h2; rw [← hsum]; simpa using hh
    · apply hd; rw [← hsum]; simpa using hh

theorem decomp (x : Matrix (Fin n) (Fin t) F) (S0 : Finset (Fin t))
    (hS : Wf (Acol A) univ ⊔ Wf (xcol x) S0 = ⊤) (k : Fin t) :
    ∃ a ∈ Wf (Acol A) univ, ∃ c : Fin t → F, (∀ i ∉ S0, c i = 0) ∧
      xcol x k = a + ∑ i, c i • xcol x i := by
  have hm : xcol x k ∈ Wf (Acol A) univ ⊔ Wf (xcol x) S0 := by rw [hS]; exact Submodule.mem_top
  obtain ⟨a, ha, w, hw, hsum⟩ := Submodule.mem_sup.mp hm
  obtain ⟨c, hc0, hcw⟩ := (mem_Wf_iff _ _ _).mp hw
  exact ⟨a, ha, c, hc0, by rw [hcw, hsum]⟩

theorem expand (vec : Fin t → (Fin n → F)) (ah : Fin t → (Fin n → F)) (ch : Fin t → Fin t → F)
    (hv : ∀ k, vec k = ah k + ∑ s, ch k s • vec s) (b : Fin t → F) :
    ∑ k, b k • vec k = ∑ k, b k • ah k + ∑ s, (∑ k, b k * ch k s) • vec s := by
  calc ∑ k, b k • vec k = ∑ k, b k • (ah k + ∑ s, ch k s • vec s) :=
        Finset.sum_congr rfl (fun k _ => by rw [← hv k])
    _ = ∑ k, b k • ah k + ∑ k, ∑ s, (b k * ch k s) • vec s := by
        simp only [smul_add, Finset.sum_add_distrib, Finset.smul_sum, smul_smul]
    _ = _ := by
        rw [Finset.sum_comm]
        simp only [Finset.sum_smul]

def Ag1 (x x' : Matrix (Fin n) (Fin t) F) : Prop :=
  ∀ S : Finset (Fin t), S.card = n - Module.finrank F (Wf (Acol A) univ) →
    (Wf (Acol A) univ ⊔ Wf (xcol x) S = ⊤ ↔ Wf (Acol A) univ ⊔ Wf (xcol x') S = ⊤)

def Ag2 (x x' : Matrix (Fin n) (Fin t) F) : Prop :=
  ∀ S : Finset (Fin t), S.card = n - Module.finrank F (Wf (Acol A) univ) + 1 →
    ∀ v ∈ Wf (Acol A) univ, v ≠ 0 → ∃ H : Submodule F (Fin n → F), H ≤ Wf (Acol A) univ ∧
      Module.finrank F H + 1 = Module.finrank F (Wf (Acol A) univ) ∧ v ∉ H ∧
      (H ⊔ Wf (xcol x) S = ⊤ ↔ H ⊔ Wf (xcol x') S = ⊤)

theorem G_trans (x x' : Matrix (Fin n) (Fin t) F) (h1 : Ag1 A x x')
    (hG : Wf (Acol A) univ ⊔ Wf (xcol x) univ = ⊤) :
    Wf (Acol A) univ ⊔ Wf (xcol x') univ = ⊤ := by
  obtain ⟨S0, hS, hc⟩ := get_S0 A x hG
  rw [eq_top_iff, ← (h1 S0 hc).mp hS]
  exact sup_le_sup_left (Wf_mono _ (subset_univ _)) _

theorem eq_of_agree (x x' : Matrix (Fin n) (Fin t) F) (h1 : Ag1 A x x') (h2 : Ag2 A x x')
    (hG : Wf (Acol A) univ ⊔ Wf (xcol x) univ = ⊤)
    (hG' : Wf (Acol A) univ ⊔ Wf (xcol x') univ = ⊤)
    (y : Matrix (Fin t) (Fin n ⊕ Fin t) F) : (Mt A x y).det = (Mt A x' y).det := by
  obtain ⟨S0, hS, hc⟩ := get_S0 A x hG
  have hS' := (h1 S0 hc).mp hS
  choose a ha c hc0 hdec using decomp A x S0 hS
  choose a' ha' c' hc0' hdec' using decomp A x' S0 hS'
  have hcc : ∀ k ∉ S0, c k = c' k := by
    intro k hk
    funext s
    by_cases hs : s ∈ S0
    · apply z2eq
      rw [← exch A x S0 hS hc k hk s hs (a k) (ha k) (c k) (hc0 k) (hdec k),
        ← exch A x' S0 hS' hc k hk s hs (a' k) (ha' k) (c' k) (hc0' k) (hdec' k)]
      apply h1
      have : k ∉ S0.erase s := fun h => hk (mem_of_mem_erase h)
      rw [card_insert_of_notMem this, card_erase_of_mem hs]
      have := card_pos.mpr ⟨s, hs⟩
      omega
    · rw [hc0 k s hs, hc0' k s hs]
  have haa : ∀ k ∉ S0, a k = a' k := by
    intro k hk
    by_contra hne
    have hv0 : a' k - a k ≠ 0 := sub_ne_zero.mpr (Ne.symm hne)
    have hvV : a' k - a k ∈ Wf (Acol A) univ := sub_mem (ha' k) (ha k)
    obtain ⟨H, hH, hHr, hvH, hiff⟩ := h2 (insert k S0)
      (by rw [card_insert_of_notMem hk, hc]) _ hvV hv0
    have e1 := hyp A x S0 hS hc k (a k) (ha k) (c k) (hc0 k) (hdec k) H hH hHr
    have e2 := hyp A x' S0 hS' hc k (a' k) (ha' k) (c' k) (hc0' k) (hdec' k) H hH hHr
    have := xor_lem H _ hH hHr (a k) (a' k) (ha k) (ha' k) hvH
    rw [← e1, ← e2, hiff] at this
    tauto
  set ch : Fin t → Fin t → F := fun k s => if k ∈ S0 then (if s = k then 1 else 0) else c k s
    with hch
  set ah : Fin t → (Fin n → F) := fun k => if k ∈ S0 then 0 else a k with hah
  have hx : ∀ k, xcol x k = ah k + ∑ s, ch k s • xcol x s := by
    intro k
    by_cases hk : k ∈ S0
    · simp [hch, hah, hk, ite_smul]
    · simp only [hch, hah, hk, if_false]; exact hdec k
  have hx' : ∀ k, xcol x' k = ah k + ∑ s, ch k s • xcol x' s := by
    intro k
    by_cases hk : k ∈ S0
    · simp [hch, hah, hk, ite_smul]
    · simp only [hch, hah, hk, if_false]; rw [haa k hk, hcc k hk]; exact hdec' k
  have hahV : ∀ k, ah k ∈ Wf (Acol A) univ := by
    intro k; by_cases hk : k ∈ S0
    · simp only [hah, hk, if_true]; exact Submodule.zero_mem _
    · simp only [hah, hk, if_false]; exact ha k
  have hker : ∀ w : Fin n ⊕ Fin t → F, ∑ j, w j • col A x j = 0 →
      ∑ j, w j • col A x' j = 0 := by
    intro w hw
    rw [Fintype.sum_sum_type] at hw ⊢
    simp only [col, Sum.elim_inl, Sum.elim_inr] at hw ⊢
    rw [expand _ _ _ hx] at hw
    rw [expand _ _ _ hx']
    set γ : Fin t → F := fun s => ∑ k, w (Sum.inr k) * ch k s with hγ
    have hγS : ∀ s ∉ S0, γ s = 0 := by
      intro s hs
      refine Finset.sum_eq_zero (fun k _ => ?_)
      by_cases hk : k ∈ S0
      · have : s ≠ k := fun h => hs (h ▸ hk)
        simp [hch, hk, this]
      · simp [hch, hk, hc0 k s hs]
    have hαV : ∑ i, w (Sum.inl i) • Acol A i ∈ Wf (Acol A) univ :=
      sum_mem_Wf _ _ _ (fun i hi => absurd (mem_univ i) hi)
    have hβV : ∑ k, w (Sum.inr k) • ah k ∈ Wf (Acol A) univ :=
      Submodule.sum_mem _ (fun k _ => Submodule.smul_mem _ _ (hahV k))
    have hγV : ∑ s, γ s • xcol x s ∈ Wf (Acol A) univ := by
      have : ∑ s, γ s • xcol x s = -(∑ i, w (Sum.inl i) • Acol A i +
          ∑ k, w (Sum.inr k) • ah k) := by
        rw [eq_neg_iff_add_eq_zero, ← hw]; abel
      rw [this]; exact neg_mem (add_mem hαV hβV)
    have hγ0 := indep A x S0 hS hc γ hγS hγV
    have hz : ∀ (v : Fin t → (Fin n → F)), ∑ s, γ s • v s = 0 := by
      intro v; simp [hγ0]
    rw [hz] at hw ⊢
    exact hw
  exact det_eq_of_ker A x x' hG hG' hker y

end core

section nec
variable {n t : ℕ} (A : Matrix (Fin n) (Fin n) F)

theorem mem_filter_s {α : Type*} (s : Finset α) (p : α → Prop) (ip : DecidablePred p) (a : α) :
    a ∈ @Finset.filter α p ip s ↔ a ∈ s ∧ p a := @Finset.mem_filter α p ip s a

theorem card_mono {α : Type*} (s : Finset α) (p q : α → Prop) (ip : DecidablePred p)
    (iq : DecidablePred q) (h : ∀ a ∈ s, p a → q a) :
    (@Finset.filter α p ip s).card ≤ (@Finset.filter α q iq s).card := by
  apply card_le_card
  intro a ha
  rw [mem_filter_s] at ha ⊢
  exact ⟨ha.1, h a ha.1 ha.2⟩

theorem build (S : Finset (Fin t)) (hS : S.card = n - Module.finrank F (Wf (Acol A) univ)) :
    ∃ x : Matrix (Fin n) (Fin t) F, (∀ k ∉ S, xcol x k = 0) ∧
      Wf (Acol A) univ ⊔ Wf (xcol x) S = ⊤ := by
  set std : Fin n → (Fin n → F) := fun i j => if i = j then 1 else 0 with hstd_def
  have hstd : Wf (Acol A) univ ⊔ Wf std univ = ⊤ := by
    rw [eq_top_iff]
    intro v _
    apply Submodule.mem_sup_right
    rw [pi_eq_sum_univ v]
    exact sum_mem_Wf std univ _ (fun i hi => absurd (mem_univ i) hi)
  obtain ⟨K', -, heq, hrk⟩ := exists_basis_sub (Wf (Acol A) univ) std univ
  rw [hstd, finrank_top, Module.finrank_fin_fun] at hrk
  have hcard : Fintype.card ↥S = Fintype.card ↥K' := by simp only [Fintype.card_coe]; omega
  set φ := Fintype.equivOfCardEq hcard
  set x : Matrix (Fin n) (Fin t) F :=
    Matrix.of fun i k => if h : k ∈ S then std (φ ⟨k, h⟩).val i else 0 with hx
  have hxk : ∀ k (h : k ∈ S), xcol x k = std (φ ⟨k, h⟩).val := by
    intro k h; funext i; simp [xcol, hx, h]
  refine ⟨x, ?_, ?_⟩
  · intro k hk; funext i; simp [xcol, hx, hk]
  · have hle : Wf std K' ≤ Wf (xcol x) S := by
      apply Submodule.span_le.mpr
      rintro _ ⟨j, hj, rfl⟩
      set k := φ.symm ⟨j, hj⟩ with hkdef
      have e1 : std j = xcol x k.val := by rw [hxk k.val k.2]; simp [k]
      rw [e1]; exact mem_Wf _ k.2
    rw [eq_top_iff, ← heq.trans hstd]
    exact sup_le_sup_left hle _

theorem basisB : ∃ B : Finset (Fin n), Wf (Acol A) B = Wf (Acol A) univ ∧
    B.card = Module.finrank F (Wf (Acol A) univ) := by
  obtain ⟨K', -, heq, hrk⟩ := exists_basis_sub ⊥ (Acol A) univ
  rw [bot_sup_eq, bot_sup_eq] at heq
  rw [bot_sup_eq, finrank_bot, zero_add] at hrk
  exact ⟨K', heq, hrk.symm⟩

theorem anaA (x : Matrix (Fin n) (Fin t) F) (S1 : Finset (Fin t))
    (hS1 : S1.card = n - Module.finrank F (Wf (Acol A) univ)) (hx0 : ∀ k ∉ S1, xcol x k = 0)
    (z : Matrix (Fin t) (Fin n ⊕ Fin t) F) (hz : IsMt z)
    (htop : Wf (Acol A) (oldS z) ⊔ Wf (xcol x) (portsS z) = ⊤) :
    portsS z = S1 ∧ Wf (Acol A) (oldS z) = Wf (Acol A) univ := by
  have hcard := (char A x z hz).2
  have hle : Wf (xcol x) (portsS z) ≤ Wf (xcol x) (portsS z ∩ S1) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨k, hk, rfl⟩
    by_cases h : k ∈ S1
    · exact mem_Wf _ (mem_inter.mpr ⟨hk, h⟩)
    · rw [hx0 k h]; exact Submodule.zero_mem _
  have htop' : Wf (Acol A) (oldS z) ⊔ Wf (xcol x) (portsS z ∩ S1) = ⊤ :=
    top_unique (htop ▸ sup_le_sup_left hle _)
  have hb := top_bound _ _ _ htop'
  have hOV : Wf (Acol A) (oldS z) ≤ Wf (Acol A) univ := Wf_mono _ (subset_univ _)
  have f1 := Submodule.finrank_mono hOV
  have f2 := finrank_Wf (Acol A) (oldS z)
  have c1 : (portsS z ∩ S1).card ≤ S1.card := card_le_card inter_subset_right
  have c2 := finrank_le_n (Wf (Acol A) univ)
  have hO : Wf (Acol A) (oldS z) = Wf (Acol A) univ :=
    Submodule.eq_of_le_of_finrank_eq hOV (by omega)
  have hsub : S1 ⊆ portsS z := by
    have := eq_of_subset_of_card_le (inter_subset_right : portsS z ∩ S1 ⊆ S1) (by omega)
    rw [← this]; exact inter_subset_left
  exact ⟨(eq_of_subset_of_card_le hsub (by omega)).symm, hO⟩

theorem anaB (x x' : Matrix (Fin n) (Fin t) F) (S1 : Finset (Fin t)) (k0 : Fin t)
    (hk0 : k0 ∉ S1)
    (hS1 : S1.card = n - Module.finrank F (Wf (Acol A) univ)) (hx0 : ∀ k ∉ S1, xcol x k = 0)
    (v : Fin n → F) (hv : v ∈ Wf (Acol A) univ) (hv0 : v ≠ 0)
    (hx' : ∀ k, xcol x' k = xcol x k + if k = k0 then v else 0)
    (z : Matrix (Fin t) (Fin n ⊕ Fin t) F) (hz : IsMt z)
    (hne : (Mt A x z).det ≠ (Mt A x' z).det) :
    portsS z = insert k0 S1 ∧
      Module.finrank F (Wf (Acol A) (oldS z)) + 1 = Module.finrank F (Wf (Acol A) univ) ∧
      v ∉ Wf (Acol A) (oldS z) := by
  have hc := char A x z hz
  have hc' := char A x' z hz
  have hsame : ∀ k, k ≠ k0 → xcol x' k = xcol x k := by
    intro k hk; rw [hx', if_neg hk, add_zero]
  have hx0' : xcol x k0 = 0 := hx0 k0 hk0
  have hdx : (Mt A x z).det = 0 := by
    by_contra hd
    obtain ⟨hp, -⟩ := anaA A x S1 hS1 hx0 z hz (hc.1.mp hd)
    have : Wf (Acol A) (oldS z) ⊔ Wf (xcol x') (portsS z) = ⊤ := by
      rw [eq_top_iff, ← hc.1.mp hd]
      apply sup_le_sup_left
      apply Submodule.span_le.mpr
      rintro _ ⟨k, hk, rfl⟩
      have hkk : k ≠ k0 := fun h => hk0 (h ▸ (hp ▸ hk))
      rw [← hsame k hkk]; exact mem_Wf _ hk
    exact hne (z2eq _ _ (by rw [hc.1, hc'.1]; exact ⟨fun _ => this, fun _ => hc.1.mp hd⟩))
  have hdx' : (Mt A x' z).det ≠ 0 := fun h => hne (by rw [hdx, h])
  have htop := hc'.1.mp hdx'
  set O := Wf (Acol A) (oldS z) with hOdef
  set Pz := portsS z with hPz
  have hk0P : k0 ∈ Pz := by
    by_contra hk
    apply hdx'
    exfalso
    apply hdx ▸ (hc.1.mpr ?_ : (Mt A x z).det ≠ 0)
    · rfl
    rw [eq_top_iff, ← htop]
    apply sup_le_sup_left
    apply Submodule.span_le.mpr
    rintro _ ⟨k, hk', rfl⟩
    have hkk : k ≠ k0 := fun h => hk (h ▸ hk')
    rw [hsame k hkk]; exact mem_Wf _ hk'
  have hle : Wf (xcol x') Pz ≤ Submodule.span F {v} ⊔ Wf (xcol x) (Pz ∩ S1) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨k, hk, rfl⟩
    by_cases hkk : k = k0
    · subst hkk
      rw [hx', hx0', zero_add, if_pos rfl]
      exact Submodule.mem_sup_left (Submodule.mem_span_singleton_self v)
    · rw [hsame k hkk]
      by_cases hS : k ∈ S1
      · exact Submodule.mem_sup_right (mem_Wf _ (mem_inter.mpr ⟨hk, hS⟩))
      · rw [hx0 k hS]; exact Submodule.zero_mem _
  have htop' : (O ⊔ Submodule.span F {v}) ⊔ Wf (xcol x) (Pz ∩ S1) = ⊤ := by
    rw [eq_top_iff, ← htop, sup_assoc]
    exact sup_le_sup_left hle _
  have hb := top_bound _ _ _ htop'
  have hOV : O ≤ Wf (Acol A) univ := Wf_mono _ (subset_univ _)
  have hOvV : O ⊔ Submodule.span F {v} ≤ Wf (Acol A) univ :=
    sup_le hOV ((Submodule.span_singleton_le_iff_mem _ _).mpr hv)
  have f1 := Submodule.finrank_mono hOvV
  have f2 : Module.finrank F ↥(O ⊔ Submodule.span F {v}) ≤ Module.finrank F O + 1 := by
    have := Submodule.finrank_add_le_finrank_add_finrank O (Submodule.span F {v})
    rw [finrank_span_singleton hv0] at this; exact this
  have f3 : Module.finrank F O ≤ (oldS z).card := finrank_Wf _ _
  have c1 : (Pz ∩ S1).card ≤ S1.card := card_le_card inter_subset_right
  have c2 := finrank_le_n (Wf (Acol A) univ)
  have hcard := hc.2
  have hsub : S1 ⊆ Pz := by
    have := eq_of_subset_of_card_le (inter_subset_right : Pz ∩ S1 ⊆ S1) (by omega)
    rw [← this]; exact inter_subset_left
  have hsub' : insert k0 S1 ⊆ Pz := insert_subset hk0P hsub
  have hci := card_insert_of_notMem hk0
  have hc3 := card_le_card hsub'
  have hfr : Module.finrank F O + 1 = Module.finrank F (Wf (Acol A) univ) := by omega
  refine ⟨(eq_of_subset_of_card_le hsub' (by omega)).symm, hfr, fun hvO => ?_⟩
  have : O ⊔ Submodule.span F {v} = O :=
    sup_eq_left.mpr ((Submodule.span_singleton_le_iff_mem _ _).mpr hvO)
  rw [this] at f1 hb
  omega

end nec

section dec

theorem decode_iff {X Y : Type*} (Q : Finset Y) (f : X → Y → F) (e u : ℕ)
    (i1 : ∀ h : ↥Q → Option F, DecidablePred fun z : ↥Q => h z = none)
    (i2 : ∀ (x : X) (h : ↥Q → Option F),
      DecidablePred fun z : ↥Q => ∃ a : F, h z = some a ∧ a ≠ f x z.val) :
    (∃ dec : (↥Q → Option F) → Y → F, ∀ x : X, ∀ h : ↥Q → Option F,
        (@Finset.filter _ (fun z : ↥Q => h z = none) (i1 h) univ).card ≤ u →
        (@Finset.filter _ (fun z : ↥Q => ∃ a : F, h z = some a ∧ a ≠ f x z.val)
          (i2 x h) univ).card ≤ e →
        ∀ y : Y, dec h y = f x y) ↔
      ∀ x x' : X, f x ≠ f x' → 2*e+u+1 ≤ (Q.filter fun z => f x z ≠ f x' z).card := by
  classical
  have hsub : ∀ x x' : X, (Q.filter fun z => f x z ≠ f x' z).card =
      (univ.filter fun z : ↥Q => f x z.val ≠ f x' z.val).card := by
    intro x x'
    rw [← Finset.card_map (Function.Embedding.subtype (· ∈ Q))]
    congr 1
    ext y
    simp only [mem_filter, mem_map, mem_univ, true_and, Function.Embedding.coe_subtype]
    constructor
    · rintro ⟨hy, hne⟩; exact ⟨⟨y, hy⟩, hne, rfl⟩
    · rintro ⟨z, hne, rfl⟩; exact ⟨z.2, hne⟩
  constructor
  · rintro ⟨dec, hdec⟩ x x' hne
    rw [hsub]
    by_contra hlt
    push Not at hlt
    set D := univ.filter fun z : ↥Q => f x z.val ≠ f x' z.val with hD
    obtain ⟨E1, hE1D, hE1c⟩ := Finset.exists_subset_card_eq (s := D) (n := min u D.card)
      (min_le_right _ _)
    set R := D \ E1 with hR
    have hRc : R.card = D.card - min u D.card := by rw [hR, card_sdiff_of_subset hE1D, hE1c]
    obtain ⟨R1, hR1R, hR1c⟩ := Finset.exists_subset_card_eq (s := R) (n := min e R.card)
      (min_le_right _ _)
    set h : ↥Q → Option F := fun z => if z ∈ E1 then none else
      if z ∈ R1 then some (f x' z.val) else some (f x z.val) with hh
    have hdiff : ∀ z, z ∉ D → f x z.val = f x' z.val := by
      intro z hz; by_contra hne'; exact hz (by rw [hD, mem_filter]; exact ⟨mem_univ _, hne'⟩)
    have hnone : ∀ z, h z = none ↔ z ∈ E1 := by
      intro z; simp only [hh]; split_ifs <;> simp_all
    have herr : ∀ (w : X), (w = x ∨ w = x') → ∀ z, (∃ a : F, h z = some a ∧ a ≠ f w z.val) →
        z ∈ R := by
      intro w hw z ⟨a, ha, hne'⟩
      have hzE : z ∉ E1 := fun hz => by simp [hh, hz] at ha
      rw [hR, mem_sdiff]
      refine ⟨?_, hzE⟩
      by_contra hzD
      have := hdiff z hzD
      simp only [hh, hzE, if_false] at ha
      split_ifs at ha <;> (obtain rfl := Option.some.inj ha; rcases hw with rfl | rfl <;>
        simp_all)
    have c1 : (univ.filter fun z : ↥Q => h z = none).card ≤ u := by
      have : (univ.filter fun z : ↥Q => h z = none) = E1 := by
        ext z; simp [hnone]
      rw [this, hE1c]; exact min_le_left _ _
    have c2 : (univ.filter fun z : ↥Q => ∃ a : F, h z = some a ∧ a ≠ f x z.val).card ≤ e := by
      calc _ ≤ R1.card := by
            apply card_le_card
            intro z hz
            rw [mem_filter] at hz
            have hzR := herr x (Or.inl rfl) z hz.2
            by_contra hz1
            obtain ⟨a, ha, hne'⟩ := hz.2
            have hzE : z ∉ E1 := (mem_sdiff.mp hzR).2
            simp only [hh, hzE, hz1, if_false] at ha
            exact hne' (Option.some.inj ha).symm
        _ ≤ e := by rw [hR1c]; exact min_le_left _ _
    have c2' : (univ.filter fun z : ↥Q => ∃ a : F, h z = some a ∧ a ≠ f x' z.val).card ≤ e := by
      calc _ ≤ (R \ R1).card := by
            apply card_le_card
            intro z hz
            rw [mem_filter] at hz
            have hzR := herr x' (Or.inr rfl) z hz.2
            rw [mem_sdiff]
            refine ⟨hzR, fun hz1 => ?_⟩
            obtain ⟨a, ha, hne'⟩ := hz.2
            have hzE : z ∉ E1 := (mem_sdiff.mp hzR).2
            simp only [hh, hzE, hz1, if_false, if_true] at ha
            exact hne' (Option.some.inj ha).symm
        _ ≤ e := by
            rw [card_sdiff_of_subset hR1R, hR1c, hRc]
            omega
    apply hne
    funext y
    rw [← hdec x h (by convert c1) (by convert c2) y, hdec x' h (by convert c1) (by convert c2') y]
  · intro hsep
    refine ⟨fun h y => if hx : ∃ x : X, (univ.filter fun z : ↥Q => h z = none).card ≤ u ∧
        (univ.filter fun z : ↥Q => ∃ a : F, h z = some a ∧ a ≠ f x z.val).card ≤ e
        then f hx.choose y else 0, ?_⟩
    intro x h hu he y
    have hx : ∃ x : X, (univ.filter fun z : ↥Q => h z = none).card ≤ u ∧
        (univ.filter fun z : ↥Q => ∃ a : F, h z = some a ∧ a ≠ f x z.val).card ≤ e :=
      ⟨x, by convert hu, by convert he⟩
    simp only [dif_pos hx]
    obtain ⟨hu0, he0⟩ := hx.choose_spec
    set x0 := hx.choose
    by_contra hne
    have hfne : f x0 ≠ f x := fun h' => hne (by rw [h'])
    have hb := hsep x0 x hfne
    rw [hsub] at hb
    have : (univ.filter fun z : ↥Q => f x0 z.val ≠ f x z.val) ⊆
        (univ.filter fun z : ↥Q => h z = none) ∪
        (univ.filter fun z : ↥Q => ∃ a : F, h z = some a ∧ a ≠ f x0 z.val) ∪
        (univ.filter fun z : ↥Q => ∃ a : F, h z = some a ∧ a ≠ f x z.val) := by
      intro z hz
      simp only [mem_filter, mem_univ, true_and, mem_union] at hz ⊢
      rcases hzh : h z with _ | a
      · left; left; rfl
      · by_cases h1 : a = f x0 z.val
        · right; exact ⟨a, rfl, fun h2 => hz (h1 ▸ h2)⟩
        · left; right; exact ⟨a, rfl, h1⟩
    have hc := card_le_card this
    have hu' : (univ.filter fun z : ↥Q => h z = none).card ≤ u := by convert hu
    have he' : (univ.filter fun z : ↥Q => ∃ a : F, h z = some a ∧ a ≠ f x z.val).card ≤ e := by
      convert he
    have hU := card_union_le ((univ.filter fun z : ↥Q => h z = none) ∪
      (univ.filter fun z : ↥Q => ∃ a : F, h z = some a ∧ a ≠ f x0 z.val))
      (univ.filter fun z : ↥Q => ∃ a : F, h z = some a ∧ a ≠ f x z.val)
    have hU2 := card_union_le (univ.filter fun z : ↥Q => h z = none)
      (univ.filter fun z : ↥Q => ∃ a : F, h z = some a ∧ a ≠ f x0 z.val)
    omega

end dec

section fin
variable {n t : ℕ}

theorem core_iff (A : Matrix (Fin n) (Fin n) F) (P : Finset (Matrix (Fin t) (Fin n ⊕ Fin t) F))
    (hP : ∀ z ∈ P, IsMt z)
    (f : Matrix (Fin n) (Fin t) F → Matrix (Fin t) (Fin n ⊕ Fin t) F → F)
    (hf : ∀ x y, f x y = (Mt A x y).det) (K : ℕ) (r : ℕ)
    (hr : r = Module.finrank F (Wf (Acol A) univ)) (V : Submodule F (Fin n → F))
    (hV : V = Wf (Acol A) univ)
    (p1 : Finset (Fin t) → Matrix (Fin t) (Fin n ⊕ Fin t) F → Prop)
    (i1 : ∀ S, DecidablePred (p1 S))
    (hp1 : ∀ S, ∀ z ∈ P, (p1 S z ↔ portsS z = S ∧ Wf (Acol A) (oldS z) = Wf (Acol A) univ))
    (p2 : Finset (Fin t) → (Fin n → F) → Matrix (Fin t) (Fin n ⊕ Fin t) F → Prop)
    (i2 : ∀ S v, DecidablePred (p2 S v))
    (hp2 : ∀ S v, ∀ z ∈ P, (p2 S v z ↔ portsS z = S ∧
      Module.finrank F (Wf (Acol A) (oldS z)) + 1 = Module.finrank F (Wf (Acol A) univ) ∧
      v ∉ Wf (Acol A) (oldS z))) :
    (∀ x x', f x ≠ f x' → K ≤ (P.filter fun z => f x z ≠ f x' z).card) ↔
      ((0 < n - r → ∀ S : Finset (Fin t), S.card = n - r →
          K ≤ (@Finset.filter _ (p1 S) (i1 S) P).card) ∧
        (∀ S : Finset (Fin t), S.card = n - r + 1 → ∀ v : Fin n → F, v ∈ V → v ≠ 0 →
          K ≤ (@Finset.filter _ (p2 S v) (i2 S v) P).card)) := by
  subst hr; subst hV
  have hrn := finrank_le_n (Wf (Acol A) univ)
  constructor
  · intro hsep
    refine ⟨fun hd S hS => ?_, fun S hS v hv hv0 => ?_⟩
    · obtain ⟨x, hx0, htop⟩ := build A S hS
      obtain ⟨B, hB, hBc⟩ := basisB A
      obtain ⟨z0, hz0, hzo, hzp⟩ := mk_match B S (by omega)
      have h0 : ∀ z : Matrix (Fin t) (Fin n ⊕ Fin t) F, IsMt z →
          (Mt A (0 : Matrix (Fin n) (Fin t) F) z).det = 0 := by
        intro z hz
        by_contra hne
        have h1 := (char A 0 z hz).1.mp hne
        have hW0 : Wf (xcol (0 : Matrix (Fin n) (Fin t) F)) (portsS z) = ⊥ := by
          rw [eq_bot_iff]
          apply Submodule.span_le.mpr
          rintro _ ⟨k, _, rfl⟩
          have : xcol (0 : Matrix (Fin n) (Fin t) F) k = 0 := by funext i; rfl
          rw [this]; exact Submodule.zero_mem _
        rw [hW0, sup_bot_eq] at h1
        have h2 : Wf (Acol A) univ = ⊤ := top_unique (h1 ▸ Wf_mono _ (subset_univ _))
        have h3 := congrArg (fun s : Submodule F (Fin n → F) => Module.finrank F s) h2
        simp only [finrank_top, Module.finrank_fin_fun] at h3
        omega
      have hne : f x ≠ f 0 := by
        intro heq
        have := congrFun heq z0
        rw [hf, hf, h0 z0 hz0] at this
        exact ((char A x z0 hz0).1.mpr (by rw [hzo, hzp, hB]; exact htop)) this
      refine (hsep x 0 hne).trans (card_mono _ _ _ _ _ ?_)
      intro z hz hd'
      rw [hp1 S z hz]
      rw [hf, hf, h0 z (hP z hz)] at hd'
      exact anaA A x S hS hx0 z (hP z hz) ((char A x z (hP z hz)).1.mp hd')
    · obtain ⟨k0, hk0⟩ := card_pos.mp (show 0 < S.card by omega)
      have hS1 : (S.erase k0).card = n - Module.finrank F (Wf (Acol A) univ) := by
        rw [card_erase_of_mem hk0]; omega
      obtain ⟨x, hx0, htop⟩ := build A (S.erase k0) hS1
      set x' : Matrix (Fin n) (Fin t) F :=
        Matrix.of fun i k => x i k + if k = k0 then v i else 0 with hx'def
      have hx' : ∀ k, xcol x' k = xcol x k + if k = k0 then v else 0 := by
        intro k; funext i; by_cases h : k = k0 <;> simp [xcol, hx'def, h]
      have hk0S1 : k0 ∉ S.erase k0 := notMem_erase k0 S
      obtain ⟨B, hB, hBc⟩ := basisB A
      have hvB : v ∈ Wf (Acol A) B := hB ▸ hv
      obtain ⟨g, hg0, hgv⟩ := (mem_Wf_iff _ _ _).mp hvB
      have hex : ∃ b, g b ≠ 0 := by
        by_contra hall
        push Not at hall
        apply hv0
        rw [← hgv]
        simp [hall]
      obtain ⟨b, hb⟩ := hex
      have hbB : b ∈ B := by by_contra h; exact hb (hg0 b h)
      obtain ⟨w, hw, hsplit⟩ := sum_split (Acol A) B g hg0 ((z2 _).mp hb)
      have hAb : Acol A b = v - w := by rw [← hgv, hsplit]; abel
      have hBpos := card_pos.mpr ⟨b, hbB⟩
      have hvB' : v ∉ Wf (Acol A) (B.erase b) := by
        intro hvin
        have hle : Wf (Acol A) B ≤ Wf (Acol A) (B.erase b) := by
          apply Submodule.span_le.mpr
          rintro _ ⟨i, hi, rfl⟩
          by_cases hib : i = b
          · subst hib; rw [hAb]; exact sub_mem hvin hw
          · exact mem_Wf _ (mem_erase.mpr ⟨hib, hi⟩)
        have e1 := Submodule.finrank_mono hle
        have e2 := finrank_Wf (Acol A) (B.erase b)
        rw [hB] at e1
        rw [card_erase_of_mem hbB] at e2
        omega
      obtain ⟨z0, hz0, hzo, hzp⟩ := mk_match (B.erase b) S
        (by rw [card_erase_of_mem hbB]; omega)
      have hdx : (Mt A x z0).det = 0 := by
        by_contra hd
        obtain ⟨hp, -⟩ := anaA A x (S.erase k0) hS1 hx0 z0 hz0 ((char A x z0 hz0).1.mp hd)
        rw [hzp] at hp
        exact hk0S1 (hp ▸ hk0)
      have hdx' : (Mt A x' z0).det ≠ 0 := by
        rw [(char A x' z0 hz0).1, hzo, hzp, eq_top_iff, ← htop]
        apply sup_le
        · rw [← hB]
          apply Submodule.span_le.mpr
          rintro _ ⟨i, hi, rfl⟩
          by_cases hib : i = b
          · subst hib
            rw [hAb]
            have hv' : v ∈ Wf (xcol x') S := by
              have := mem_Wf (xcol x') hk0
              rwa [hx', if_pos rfl, hx0 k0 hk0S1, zero_add] at this
            exact sub_mem (Submodule.mem_sup_right hv') (Submodule.mem_sup_left hw)
          · exact Submodule.mem_sup_left (mem_Wf _ (mem_erase.mpr ⟨hib, hi⟩))
        · apply le_sup_of_le_right
          apply Submodule.span_le.mpr
          rintro _ ⟨k, hk, rfl⟩
          have hkk : k ≠ k0 := fun h => hk0S1 (h ▸ hk)
          have := mem_Wf (xcol x') (mem_of_mem_erase hk)
          rwa [hx', if_neg hkk, add_zero] at this
      have hne : f x ≠ f x' := by
        intro heq
        have := congrFun heq z0
        rw [hf, hf, hdx] at this
        exact hdx' this.symm
      refine (hsep x x' hne).trans (card_mono _ _ _ _ _ ?_)
      intro z hz hd'
      rw [hp2 S v z hz]
      rw [hf, hf] at hd'
      have := anaB A x x' (S.erase k0) k0 hk0S1 hS1 hx0 v hv hv0 hx' z (hP z hz) hd'
      rw [insert_erase hk0] at this
      exact this
  · rintro ⟨hc1, hc2⟩ x x' hne
    by_contra hlt
    push Not at hlt
    have ag1 : Ag1 A x x' := by
      intro S hS
      by_cases hd : 0 < n - Module.finrank F (Wf (Acol A) univ)
      · by_contra hiff
        refine absurd ((hc1 hd S hS).trans (card_mono _ _ _ _ _ ?_)) (not_le.mpr hlt)
        intro z hz hpz
        rw [hp1 S z hz] at hpz
        obtain ⟨hpS, hO⟩ := hpz
        rw [hf, hf, z2ne, (char A x z (hP z hz)).1, (char A x' z (hP z hz)).1, hpS, hO]
        tauto
      · have hVt : Wf (Acol A) univ = ⊤ :=
          Submodule.eq_top_of_finrank_eq (by rw [Module.finrank_fin_fun]; omega)
        simp [hVt]
    have ag2 : Ag2 A x x' := by
      intro S hS v hv hv0
      by_contra hno
      refine absurd ((hc2 S hS v hv hv0).trans (card_mono _ _ _ _ _ ?_)) (not_le.mpr hlt)
      intro z hz hpz
      rw [hp2 S v z hz] at hpz
      obtain ⟨hpS, hfr, hvO⟩ := hpz
      have hni : ¬ (Wf (Acol A) (oldS z) ⊔ Wf (xcol x) S = ⊤ ↔
          Wf (Acol A) (oldS z) ⊔ Wf (xcol x') S = ⊤) :=
        fun hiff => hno ⟨_, Wf_mono _ (subset_univ _), hfr, hvO, hiff⟩
      rw [hf, hf, z2ne, (char A x z (hP z hz)).1, (char A x' z (hP z hz)).1, hpS]
      tauto
    obtain ⟨y, hy⟩ : ∃ y, (Mt A x y).det ≠ (Mt A x' y).det := by
      by_contra hall
      push Not at hall
      exact hne (funext fun y => by rw [hf, hf, hall y])
    by_cases hG : Wf (Acol A) univ ⊔ Wf (xcol x) univ = ⊤ <;>
      by_cases hG' : Wf (Acol A) univ ⊔ Wf (xcol x') univ = ⊤
    · exact hy (eq_of_agree A x x' ag1 ag2 hG hG' y)
    · exact hG' (G_trans A x x' ag1 hG)
    · exact hG (G_trans A x' x (fun S hS => (ag1 S hS).symm) hG')
    · apply hy
      have e1 : (Mt A x y).det = 0 := by by_contra h; exact hG (span_of_det A x y h)
      have e2 : (Mt A x' y).det = 0 := by by_contra h; exact hG' (span_of_det A x' y h)
      rw [e1, e2]

end fin
end PEqualNP.Outside.L_meta_61170

theorem PEqualNP.Outside.L_meta_61170 :
letI : ∀ P : Prop, Decidable P := Classical.propDecidable
∀ n t : Nat,
  let I := Fin n
  let T := Fin t
  let J := I ⊕ T
  let F := ZMod 2
  let X := Matrix I T F
  let Y := Matrix T J F
  ∀ A : Matrix I I F,
    let obs : Matrix X Y F := Matrix.of (fun x y =>
      ((Finset.univ.filter (fun π : Equiv.Perm J => ∀ i : J,
        Sum.elim (fun u : I => Sum.elim (fun v : I => A u v ≠ 0)
          (fun v : T => x u v ≠ 0) (π i))
          (fun u : T => y u (π i) ≠ 0) i)).card : F))
    let r := A.rank
    let d := n-r
    let old := fun z : Y => Finset.univ.filter (fun j : I => ∀ i : T, z i (Sum.inl j) = 0)
    let ports := fun z : Y => Finset.univ.filter (fun j : T => ∀ i : T, z i (Sum.inr j) = 0)
    let space := fun K : Finset I =>
      Submodule.span F (Set.range (fun j : ↥K => fun i : I => A i j.val))
    let V := space Finset.univ
    ∀ P : Finset Y,
      (∀ z ∈ P, (∀ i : T, (Finset.univ.filter (fun j : J => z i j ≠ 0)).card = 1) ∧
        (∀ j : J, (Finset.univ.filter (fun i : T => z i j ≠ 0)).card ≤ 1)) →
      ∀ e u : Nat,
        ((∃ dec : (↥P → Option F) → Y → F, ∀ x : X, ∀ h : ↥P → Option F,
            (Finset.univ.filter (fun z : ↥P => h z = none)).card ≤ u →
            (Finset.univ.filter (fun z : ↥P => ∃ a : F,
              h z = some a ∧ a ≠ obs x z.val)).card ≤ e →
            ∀ y : Y, dec h y = obs x y) ↔
          ((0 < d → ∀ S : Finset T, S.card = d →
              2*e+u+1 ≤ (P.filter (fun z => ports z = S ∧ space (old z) = V)).card) ∧
           (∀ S : Finset T, S.card = d+1 → ∀ v : I → F, v ∈ V → v ≠ 0 →
              2*e+u+1 ≤ (P.filter (fun z => ports z = S ∧
                Module.finrank F (space (old z)) + 1 = r ∧ v ∉ space (old z))).card))) := by
  intro n t I T J F X Y A obs r d old ports space V P hP e u
  have hobs : ∀ x y, obs x y = (PEqualNP.Outside.L_meta_61170.Mt A x y).det := by
    intro x y
    simp only [obs, Matrix.of_apply]
    exact PEqualNP.Outside.L_meta_61170.obs_eq A x y _ _
  have hold : ∀ z : Y, old z = PEqualNP.Outside.L_meta_61170.oldS z := by
    intro z
    ext j
    simp only [old]
    rw [PEqualNP.Outside.L_meta_61170.mem_filter_s, PEqualNP.Outside.L_meta_61170.oldS,
      Finset.mem_filter]
  have hports : ∀ z : Y, ports z = PEqualNP.Outside.L_meta_61170.portsS z := by
    intro z
    ext j
    simp only [ports]
    rw [PEqualNP.Outside.L_meta_61170.mem_filter_s, PEqualNP.Outside.L_meta_61170.portsS,
      Finset.mem_filter]
  have hspace : ∀ K : Finset I, space K =
      PEqualNP.Outside.L_meta_61170.Wf (PEqualNP.Outside.L_meta_61170.Acol A) K := by
    intro K
    simp only [space, PEqualNP.Outside.L_meta_61170.Wf]
    rw [Set.image_eq_range]
    rfl
  have hV : V = PEqualNP.Outside.L_meta_61170.Wf (PEqualNP.Outside.L_meta_61170.Acol A)
      Finset.univ := hspace Finset.univ
  have hr : r = Module.finrank (ZMod 2)
      (PEqualNP.Outside.L_meta_61170.Wf (PEqualNP.Outside.L_meta_61170.Acol A) Finset.univ) := by
    simp only [r]
    rw [Matrix.rank, Matrix.range_mulVecLin, PEqualNP.Outside.L_meta_61170.Wf,
      Finset.coe_univ, Set.image_univ]
    rfl
  have hP' : ∀ z ∈ P, PEqualNP.Outside.L_meta_61170.IsMt z :=
    fun z hz => PEqualNP.Outside.L_meta_61170.isMt_of z _ _ (hP z hz).1 (hP z hz).2
  refine (PEqualNP.Outside.L_meta_61170.decode_iff P obs e u _ _).trans ?_
  refine PEqualNP.Outside.L_meta_61170.core_iff A P hP' obs hobs (2*e+u+1) r hr V hV
    (fun S z => ports z = S ∧ space (old z) = V) _ ?_
    (fun S v z => ports z = S ∧ Module.finrank F (space (old z)) + 1 = r ∧ v ∉ space (old z))
    _ ?_
  · intro S z _
    rw [hports, hold, hspace, hV]
  · intro S v z _
    rw [hports, hold, hspace, hr]
