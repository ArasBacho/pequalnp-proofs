import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_1951

abbrev Pin := Option Bool × Option Bool

def lw (x : ℕ) (fr : Bool) (v : Bool × Bool) : ℕ :=
  if v.1 = true ∧ v.2 = false then (if fr then 1 else 0)
  else (if v.1 then x else (if v.2 then x*x else x))

def wt (x : ℕ) (fr : Bool) (p : Pin) (v : Bool × Bool) : ℕ :=
  if (p.1 = none ∨ p.1 = some v.1) ∧ (p.2 = none ∨ p.2 = some v.2) then lw x fr v else 0

def Z (x : ℕ) (fr : Bool) (p : Pin) : ℕ := ∑ v, wt x fr p v

noncomputable def pr (x : ℕ) (fr : Bool) (p : Pin) (v : Bool × Bool) : ℝ :=
  (wt x fr p v : ℝ) / (Z x fr p : ℝ)

noncomputable def qq (x : ℕ) (p : Pin) : ℝ := pr x true p (true, false)

def lgl (p : Pin) : Prop := ¬ (p.1 = some true ∧ p.2 = some false)

lemma pr_nonneg (x : ℕ) (fr : Bool) (p : Pin) (v) : 0 ≤ pr x fr p v := by
  unfold pr; positivity

lemma pr_sum (x : ℕ) (hx : 0 < x) (fr : Bool) (p : Pin) (hp : lgl p) :
    ∑ v, pr x fr p v = 1 := by
  have hxr : (0:ℝ) < x := by exact_mod_cast hx
  have hx0 : x ≠ 0 := Nat.pos_iff_ne_zero.mp hx
  rcases p with ⟨_|_|_, _|_|_⟩ <;> cases fr <;>
    simp_all [lgl, pr, Z, wt, lw, Fintype.sum_prod_type] <;> (try field_simp) <;> ring

lemma pr_ev (x : ℕ) (p : Pin) : pr x false p (true, false) = 0 := by
  simp [pr, wt, lw]

lemma pr_flip (x : ℕ) (hx : 0 < x) (p : Pin) (hp : lgl p) (v : Bool × Bool)
    (hv : v ≠ (true, false)) : pr x true p v = (1 - qq x p) * pr x false p v := by
  have hxr : (0:ℝ) < x := by exact_mod_cast hx
  rcases v with ⟨_|_, _|_⟩ <;> simp at hv <;>
  rcases p with ⟨_|_|_, _|_|_⟩ <;>
    simp_all [lgl, qq, pr, Z, wt, lw, Fintype.sum_prod_type] <;> (try field_simp) <;> ring

lemma qq_nonneg (x : ℕ) (p : Pin) : 0 ≤ qq x p := pr_nonneg _ _ _ _

lemma qq_le (x : ℕ) (hx : 0 < x) (p : Pin) (hp : lgl p) :
    qq x p ≤ ((1 : ℝ) + (if p = (none, none) then 0 else 1) * x) / ((x:ℝ)+1)^2 := by
  have hxr : (0:ℝ) < x := by exact_mod_cast hx
  rcases p with ⟨_|_|_, _|_|_⟩ <;>
    simp_all [lgl, qq, pr, Z, wt, lw, Fintype.sum_prod_type] <;>
    first | positivity | (rw [inv_le_inv₀ (by positivity) (by positivity)]; nlinarith) | (apply le_of_eq; field_simp; ring)

lemma qq_half (x : ℕ) (hx : 0 < x) (p : Pin) (hp : lgl p) : qq x p ≤ 1/2 := by
  rcases p with ⟨_|_|_, _|_|_⟩ <;>
    simp_all [lgl, qq, pr, Z, wt, lw, Fintype.sum_prod_type] <;>
    (have hxr : (1:ℝ) ≤ x := by exact_mod_cast hx) <;>
    rw [inv_le_inv₀ (by positivity) (by positivity)] <;> nlinarith

lemma qq_none (x : ℕ) (hx : 0 < x) : qq x (none, none) = 1 / ((x:ℝ)+1)^2 := by
  have hxr : (0:ℝ) < x := by exact_mod_cast hx
  simp [qq, pr, Z, wt, lw, Fintype.sum_prod_type] <;> (try field_simp) <;> (try ring)

lemma qq_pin (x : ℕ) (hx : 0 < x) : qq x (some true, none) = 1 / ((x:ℝ)+1) := by
  have hxr : (0:ℝ) < x := by exact_mod_cast hx
  simp [qq, pr, Z, wt, lw, Fintype.sum_prod_type] <;> (try field_simp) <;> (try ring)

abbrev Row (k : ℕ) := Fin k → Bool × Bool
abbrev Tr (k n : ℕ) := Fin n → Row k
abbrev Pl (k n : ℕ) := Fin n → Tr k n → (Fin k → Pin)

noncomputable def rowP (x : ℕ) {k : ℕ} (F : Finset (Fin k)) (u : Fin k → Pin) (v : Row k) : ℝ :=
  ∏ i, pr x (decide (i ∈ F)) (u i) (v i)
noncomputable def PF (x : ℕ) {k n : ℕ} (F : Finset (Fin k)) (f : Pl k n) (t : Tr k n) : ℝ :=
  ∏ d, rowP x F (f d t) (t d)
noncomputable def aa (x : ℕ) {k n : ℕ} (f : Pl k n) (t : Tr k n) (i : Fin k) (fr : Bool) : ℝ :=
  ∏ d, pr x fr (f d t i) (t d i)
noncomputable def Pi (x : ℕ) {k n : ℕ} (f : Pl k n) (t : Tr k n) (i : Fin k) : ℝ :=
  ∏ d, (1 - qq x (f d t i))
def Leg {k n : ℕ} (f : Pl k n) : Prop := ∀ d t i, lgl (f d t i)

lemma sum_prod_pi {k : ℕ} {β : Type*} [Fintype β] (g : Fin k → β → ℝ) :
    ∑ v : Fin k → β, ∏ i, g i (v i) = ∏ i, ∑ p, g i p := by
  rw [Finset.prod_univ_sum (fun _ => Finset.univ) g, Fintype.piFinset_univ]

lemma rowP_sum (x : ℕ) (hx : 0 < x) {k : ℕ} (F : Finset (Fin k)) (u : Fin k → Pin)
    (hu : ∀ i, lgl (u i)) : ∑ v, rowP x F u v = 1 := by
  unfold rowP
  rw [sum_prod_pi (fun i p => pr x (decide (i ∈ F)) (u i) p)]
  exact Finset.prod_eq_one (fun i _ => pr_sum x hx _ _ (hu i))

lemma rowP_nonneg (x : ℕ) {k : ℕ} (F : Finset (Fin k)) (u) (v : Row k) : 0 ≤ rowP x F u v :=
  Finset.prod_nonneg (fun _ _ => pr_nonneg _ _ _ _)

lemma PF_nonneg (x : ℕ) {k n : ℕ} (F : Finset (Fin k)) (f : Pl k n) (t) : 0 ≤ PF x F f t :=
  Finset.prod_nonneg (fun _ _ => rowP_nonneg _ _ _ _)

lemma tot {β : Type*} [Fintype β] [Inhabited β] : ∀ (n : ℕ) (h : Fin n → (Fin n → β) → β → ℝ),
    (∀ d s t, (∀ j, j < d → s j = t j) → h d s = h d t) → (∀ d t, ∑ v, h d t v = 1) →
    ∑ t, ∏ d, h d t (t d) = 1 := by
  intro n
  induction n with
  | zero => intro h _ _; simp
  | succ n ih =>
    intro h hpre hsum
    rw [← (Fin.consEquiv (fun _ : Fin (n+1) => β)).sum_comp, Fintype.sum_prod_type]
    simp only [Fin.consEquiv_apply, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ]
    have h0 : ∀ v (s : Fin n → β), h 0 (Fin.cons v s) = h 0 (fun _ => v) :=
      fun v s => hpre 0 _ _ (fun j hj => absurd hj (Fin.not_lt_zero j))
    simp only [h0, ← Finset.mul_sum]
    have : ∀ v, ∑ s : Fin n → β, ∏ d : Fin n, h d.succ (Fin.cons v s) (s d) = 1 := by
      intro v
      apply ih (fun d s => h d.succ (Fin.cons v s))
      · intro d s t hst
        apply hpre
        intro j hj
        cases j using Fin.cases with
        | zero => rfl
        | succ j' =>
          simp only [Fin.cons_succ]
          exact hst j' (Fin.succ_lt_succ_iff.mp hj)
      · intro d t; exact hsum _ _
    simp only [this, mul_one]
    have e : ∀ v, h 0 (fun _ => v) = h 0 (fun _ => default) :=
      fun v => hpre 0 _ _ (fun j hj => absurd hj (Fin.not_lt_zero j))
    simp only [e]
    exact hsum 0 _

lemma PF_tot (x : ℕ) (hx : 0 < x) {k n : ℕ} (F : Finset (Fin k)) (f : Pl k n) (hf : Leg f)
    (hpre : ∀ d s t, (∀ j, j < d → s j = t j) → f d s = f d t) : ∑ t, PF x F f t = 1 := by
  unfold PF
  apply tot n (fun d t v => rowP x F (f d t) v)
  · intro d s t hst; simp only [hpre d s t hst]
  · intro d t; exact rowP_sum x hx F _ (hf d t)

lemma PF_eq (x : ℕ) {k n : ℕ} (F : Finset (Fin k)) (f : Pl k n) (t : Tr k n) :
    PF x F f t = ∏ i, aa x f t i (decide (i ∈ F)) := by
  unfold PF rowP aa; exact Finset.prod_comm

lemma fac_bounds (x : ℕ) (hx : 0 < x) (p : Pin) (hp : lgl p) :
    0 ≤ 1 - qq x p ∧ 1 - qq x p ≤ 1 := by
  have := qq_half x hx p hp; have := qq_nonneg x p; constructor <;> linarith

lemma factor_le (x : ℕ) (hx : 0 < x) (p : Pin) (hp : lgl p) (v : Bool × Bool) :
    (1 - qq x p) * pr x false p v ≤ pr x true p v := by
  by_cases hv : v = (true, false)
  · subst hv; rw [pr_ev, mul_zero]; exact pr_nonneg _ _ _ _
  · rw [pr_flip x hx p hp v hv]

lemma Pi_nonneg (x : ℕ) (hx : 0 < x) {k n : ℕ} (f : Pl k n) (hf : Leg f) (t) (i) :
    0 ≤ Pi x f t i := Finset.prod_nonneg (fun d _ => (fac_bounds x hx _ (hf d t i)).1)

lemma Pi_le_one (x : ℕ) (hx : 0 < x) {k n : ℕ} (f : Pl k n) (hf : Leg f) (t) (i) :
    Pi x f t i ≤ 1 := Finset.prod_le_one₀ (fun d _ => (fac_bounds x hx _ (hf d t i)).1)
  (fun d _ => (fac_bounds x hx _ (hf d t i)).2)

lemma aa_nonneg (x : ℕ) {k n : ℕ} (f : Pl k n) (t) (i) (fr) : 0 ≤ aa x f t i fr :=
  Finset.prod_nonneg (fun _ _ => pr_nonneg _ _ _ _)

lemma blk_le (x : ℕ) (hx : 0 < x) {k n : ℕ} (f : Pl k n) (hf : Leg f) (t) (i) :
    Pi x f t i * aa x f t i false ≤ aa x f t i true := by
  unfold Pi aa; rw [← Finset.prod_mul_distrib]
  apply Finset.prod_le_prod₀
  · intro d _; exact mul_nonneg (fac_bounds x hx _ (hf d t i)).1 (pr_nonneg _ _ _ _)
  · intro d _; exact factor_le x hx _ (hf d t i) _

lemma blk_eq (x : ℕ) (hx : 0 < x) {k n : ℕ} (f : Pl k n) (hf : Leg f) (t : Tr k n) (i)
    (hne : ∀ d, t d i ≠ (true, false)) :
    Pi x f t i * aa x f t i false = aa x f t i true := by
  unfold Pi aa; rw [← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro d _; rw [pr_flip x hx _ (hf d t i) _ (hne d)]

lemma noev_of (x : ℕ) {k n : ℕ} (f : Pl k n) (t : Tr k n) (i)
    (h : aa x f t i false ≠ 0) : ∀ d, t d i ≠ (true, false) := by
  intro d hd
  have := (Finset.prod_ne_zero_iff.mp h) d (Finset.mem_univ _)
  rw [hd, pr_ev] at this; exact this rfl

lemma flip_split (x : ℕ) {k n : ℕ} (f : Pl k n) (t : Tr k n) (i : Fin k) (G : Finset (Fin k))
    (hi : i ∉ G) :
    PF x G f t = aa x f t i false * ∏ j ∈ Finset.univ.erase i, aa x f t j (decide (j ∈ G)) ∧
    PF x (insert i G) f t =
      aa x f t i true * ∏ j ∈ Finset.univ.erase i, aa x f t j (decide (j ∈ G)) := by
  constructor
  · rw [PF_eq, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]; simp [hi]
  · rw [PF_eq, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
    simp only [Finset.mem_insert, true_or, decide_true]
    congr 1
    apply Finset.prod_congr rfl
    intro j hj
    have : j ≠ i := Finset.ne_of_mem_erase hj
    simp [this]

lemma flip_le (x : ℕ) (hx : 0 < x) {k n : ℕ} (f : Pl k n) (hf : Leg f) (t : Tr k n) (i : Fin k)
    (G : Finset (Fin k)) (hi : i ∉ G) :
    Pi x f t i * PF x G f t ≤ PF x (insert i G) f t := by
  obtain ⟨h1, h2⟩ := flip_split x f t i G hi
  rw [h1, h2, ← mul_assoc]
  apply mul_le_mul_of_nonneg_right (blk_le x hx f hf t i)
  exact Finset.prod_nonneg (fun _ _ => aa_nonneg _ _ _ _ _)

lemma flip_eq (x : ℕ) (hx : 0 < x) {k n : ℕ} (f : Pl k n) (hf : Leg f) (t : Tr k n) (i : Fin k)
    (G : Finset (Fin k)) (hi : i ∉ G) (hne : ∀ d, t d i ≠ (true, false)) :
    Pi x f t i * PF x G f t = PF x (insert i G) f t := by
  obtain ⟨h1, h2⟩ := flip_split x f t i G hi
  rw [h1, h2, ← mul_assoc, blk_eq x hx f hf t i hne]

lemma supp (x : ℕ) {k n : ℕ} (F : Finset (Fin k)) (f : Pl k n) (t) (h : PF x F f t ≠ 0)
    (i : Fin k) (hi : i ∉ F) : aa x f t i false ≠ 0 := by
  rw [PF_eq] at h
  have := (Finset.prod_ne_zero_iff.mp h) i (Finset.mem_univ _)
  simpa [hi] using this

lemma aa_dec (x : ℕ) {k n : ℕ} (f : Pl k n) (t) (i : Fin k) (F : Finset (Fin k)) :
    aa x f t i (decide (i ∈ F)) = if i ∈ F then aa x f t i true else aa x f t i false := by
  by_cases h : i ∈ F <;> simp [h]

lemma Mt_eq (x : ℕ) {k n : ℕ} (f : Pl k n) (t : Tr k n) :
    ∑ F, PF x F f t = ∏ i, (aa x f t i true + aa x f t i false) := by
  rw [Finset.prod_add, Finset.powerset_univ]
  apply Finset.sum_congr rfl
  intro F _
  rw [PF_eq]
  simp only [aa_dec]
  rw [Finset.prod_ite]
  congr 1
  · congr 1; ext j; simp
  · congr 1; ext j; simp

lemma ratio (x : ℕ) (hx : 0 < x) {k n : ℕ} (f : Pl k n) (hf : Leg f) (t : Tr k n)
    (G : Finset (Fin k)) :
    PF x G f t * ∏ i ∈ Finset.univ.filter (fun i => aa x f t i false ≠ 0), (1 + Pi x f t i) ≤
      ∑ F, PF x F f t := by
  rw [Mt_eq, Finset.prod_filter, PF_eq, ← Finset.prod_mul_distrib]
  apply Finset.prod_le_prod₀
  · intro i _
    apply mul_nonneg (aa_nonneg _ _ _ _ _)
    split_ifs
    · linarith [Pi_nonneg x hx f hf t i]
    · norm_num
  · intro i _
    have hT := aa_nonneg x f t i true
    have hF := aa_nonneg x f t i false
    have h0 := Pi_nonneg x hx f hf t i
    have h1 := Pi_le_one x hx f hf t i
    rw [aa_dec]
    by_cases h : aa x f t i false = 0
    · simp only [h, ne_eq, not_true_eq_false, ite_false, mul_one, add_zero]
      split_ifs <;> linarith
    · have e := blk_eq x hx f hf t i (noev_of x f t i h)
      simp only [ne_eq, h, not_false_eq_true, ite_true]
      split_ifs
      · rw [← e]; nlinarith
      · rw [← e]; nlinarith

lemma exp_le_fac (q : ℝ) (h0 : 0 ≤ q) (h1 : q ≤ 1/2) : Real.exp (-2*q) ≤ 1 - q := by
  have h := Real.add_one_le_exp (2*q)
  have hp : 0 < 2*q + 1 := by linarith
  have e : Real.exp (-2*q) = (Real.exp (2*q))⁻¹ := by rw [← Real.exp_neg]; ring_nf
  rw [e]
  calc (Real.exp (2*q))⁻¹ ≤ (2*q+1)⁻¹ := inv_anti₀ hp h
    _ = 1/(2*q+1) := by ring
    _ ≤ 1 - q := by rw [div_le_iff₀ hp]; nlinarith

lemma Pi_ge (x : ℕ) (hx : 0 < x) {k n : ℕ} (f : Pl k n) (hf : Leg f) (t) (i) :
    Real.exp (-2 * ∑ d, qq x (f d t i)) ≤ Pi x f t i := by
  rw [Finset.mul_sum, Real.exp_sum]
  apply Finset.prod_le_prod₀
  · intro d _; exact (Real.exp_pos _).le
  · intro d _; exact exp_le_fac _ (qq_nonneg _ _) (qq_half x hx _ (hf d t i))

def mycost {k : ℕ} (u : Fin k → Pin) : ℕ :=
  ∑ i, ((if (u i).1.isSome then 1 else 0) + (if (u i).2.isSome then 1 else 0))

lemma qsum_draw (x : ℕ) (hx : 0 < x) {k : ℕ} (b : ℕ) (u : Fin k → Pin) (hc : mycost u ≤ b)
    (hu : ∀ i, lgl (u i)) :
    ∑ i, qq x (u i) ≤ ((k:ℝ) + (min b k : ℕ) * x) / ((x:ℝ)+1)^2 := by
  set m : ℕ := ∑ i, (if u i = (none, none) then 0 else 1) with hm
  have hmk : m ≤ k := by
    calc m ≤ ∑ _i : Fin k, 1 := Finset.sum_le_sum (fun i _ => by split_ifs <;> norm_num)
      _ = k := by simp
  have hmb : m ≤ b := by
    refine le_trans (Finset.sum_le_sum (fun i _ => ?_)) hc
    rcases hui : u i with ⟨_|_, _|_⟩ <;> simp
  have hmin : m ≤ min b k := le_min hmb hmk
  calc ∑ i, qq x (u i) ≤ ∑ i, ((1:ℝ) + (if u i = (none, none) then 0 else 1) * x) / ((x:ℝ)+1)^2 :=
        Finset.sum_le_sum (fun i _ => qq_le x hx _ (hu i))
    _ = ((k:ℝ) + (m:ℝ) * x) / ((x:ℝ)+1)^2 := by
        rw [← Finset.sum_div, Finset.sum_add_distrib, ← Finset.sum_mul, hm]
        push_cast; simp
    _ ≤ ((k:ℝ) + (min b k : ℕ) * x) / ((x:ℝ)+1)^2 := by
        apply div_le_div_of_nonneg_right _ (by positivity)
        have : (m:ℝ) ≤ ((min b k : ℕ) : ℝ) := by exact_mod_cast hmin
        nlinarith [(Nat.cast_nonneg x : (0:ℝ) ≤ x)]

lemma jensen {ι : Type*} (s : Finset ι) (hs : s.Nonempty) (Q : ι → ℝ) :
    (s.card : ℝ) * Real.exp (-(∑ i ∈ s, Q i) / s.card) ≤ ∑ i ∈ s, Real.exp (-Q i) := by
  have hc : (0:ℝ) < s.card := by exact_mod_cast hs.card_pos
  have := (convexOn_exp).map_sum_le (t := s) (w := fun _ => 1 / (s.card:ℝ)) (p := fun i => -Q i)
    (fun _ _ => by positivity) (by simp; field_simp) (fun _ _ => Set.mem_univ _)
  simp only [smul_eq_mul, ← Finset.mul_sum] at this
  have e : 1 / (s.card:ℝ) * ∑ i ∈ s, -Q i = -(∑ i ∈ s, Q i) / s.card := by
    rw [Finset.sum_neg_distrib]; ring
  rw [e] at this
  calc (s.card : ℝ) * Real.exp (-(∑ i ∈ s, Q i) / s.card)
      ≤ (s.card : ℝ) * (1 / s.card * ∑ i ∈ s, Real.exp (-Q i)) :=
        mul_le_mul_of_nonneg_left this hc.le
    _ = _ := by field_simp

lemma one_add_le_prod {ι : Type*} [DecidableEq ι] (s : Finset ι) (a : ι → ℝ)
    (h : ∀ i ∈ s, 0 ≤ a i) : 1 + ∑ i ∈ s, a i ≤ ∏ i ∈ s, (1 + a i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s hj ih =>
    rw [Finset.sum_insert hj, Finset.prod_insert hj]
    have ih' := ih (fun i hi => h i (Finset.mem_insert_of_mem hi))
    have hjj := h j (Finset.mem_insert_self _ _)
    have hs : 0 ≤ ∑ i ∈ s, a i := Finset.sum_nonneg (fun i hi => h i (Finset.mem_insert_of_mem hi))
    nlinarith

lemma half_count (k : ℕ) :
    2 * (Finset.univ.filter (fun F : Finset (Fin k) => 2 * Fᶜ.card < k)).card ≤ 2^k := by
  set A := Finset.univ.filter (fun F : Finset (Fin k) => 2 * Fᶜ.card < k)
  have hinj : Function.Injective (fun F : Finset (Fin k) => Fᶜ) := compl_injective
  have hB : (A.image (fun F => Fᶜ)).card = A.card := Finset.card_image_of_injective _ hinj
  have hdis : Disjoint A (A.image (fun F => Fᶜ)) := by
    rw [Finset.disjoint_left]
    intro F hF hF'
    obtain ⟨G, hG, hGF⟩ := Finset.mem_image.mp hF'
    simp only [A, Finset.mem_filter, Finset.mem_univ, true_and] at hF hG
    subst hGF
    rw [compl_compl] at hF
    have := Finset.card_compl G
    simp only [Fintype.card_fin] at this
    have : G.card ≤ k := by simpa using Finset.card_le_univ G
    omega
  have := Finset.card_union_of_disjoint hdis
  have hle : (A ∪ A.image (fun F => Fᶜ)).card ≤ 2^k := by
    calc _ ≤ (Finset.univ : Finset (Finset (Fin k))).card := Finset.card_le_univ _
      _ = 2^k := by simp
  omega

set_option maxHeartbeats 1000000 in
lemma lower (x k n b c : ℕ) (hx : 0 < x) (hk : 0 < k) (hc : 2 ≤ c) (f : Pl k n) (hf : Leg f)
    (hcost : ∀ d t, mycost (f d t) ≤ b)
    (hpre : ∀ d s t, (∀ j, j < d → s j = t j) → f d s = f d t)
    (g : Tr k n → Finset (Fin k))
    (hsol : ∀ F, 1 - 1/(2:ℝ)^c ≤ ∑ t ∈ Finset.univ.filter (fun t => g t = F), PF x F f t) :
    k*(x+1)^2*(c + Nat.log2 k) ≤ 24*n*(k + min b k * x) := by
  set ε : ℝ := 1/(2:ℝ)^c with hε
  have h2c : (4:ℝ) ≤ 2^c := by
    calc (4:ℝ) = 2^2 := by norm_num
      _ ≤ 2^c := pow_le_pow_right₀ (by norm_num) hc
  have hε0 : 0 < ε := by positivity
  have hε4 : ε ≤ 1/4 := by
    rw [hε, div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  set Y : ℝ := n * (((k:ℝ) + (min b k : ℕ) * x) / ((x:ℝ)+1)^2) with hY
  have hQ : ∀ t, ∑ i, ∑ d, qq x (f d t i) ≤ Y := by
    intro t
    rw [Finset.sum_comm]
    calc ∑ d, ∑ i, qq x (f d t i) ≤ ∑ _d : Fin n, ((k:ℝ) + (min b k : ℕ) * x) / ((x:ℝ)+1)^2 :=
          Finset.sum_le_sum (fun d _ => qsum_draw x hx b _ (hcost d t) (hf d t))
      _ = Y := by simp [hY]
  have hQnn : ∀ t i, 0 ≤ ∑ d, qq x (f d t i) :=
    fun t i => Finset.sum_nonneg (fun d _ => qq_nonneg _ _)
  have hY0 : 0 ≤ Y := by rw [hY]; positivity
  have htot := fun F => PF_tot x hx F f hf hpre
  have hkr : (0:ℝ) < k := by exact_mod_cast hk
  have hcardU : (Finset.univ : Finset (Fin k)).card = k := by simp

  have hPi1 : ∀ t, (k:ℝ) * Real.exp (-(2*Y)/k) ≤ ∑ i, Pi x f t i := by
    intro t
    have hne : (Finset.univ : Finset (Fin k)).Nonempty := Finset.univ_nonempty_iff.mpr ⟨⟨0, hk⟩⟩
    have j := jensen Finset.univ hne (fun i => 2 * ∑ d, qq x (f d t i))
    rw [hcardU] at j
    have hs : ∑ i, 2 * ∑ d, qq x (f d t i) ≤ 2 * Y := by
      rw [← Finset.mul_sum]; linarith [hQ t]
    calc (k:ℝ) * Real.exp (-(2*Y)/k) ≤ (k:ℝ) * Real.exp (-(∑ i, 2 * ∑ d, qq x (f d t i))/k) := by
          apply mul_le_mul_of_nonneg_left _ hkr.le
          apply Real.exp_le_exp.mpr
          apply div_le_div_of_nonneg_right _ hkr.le
          linarith
      _ ≤ _ := j
      _ ≤ ∑ i, Pi x f t i := by
          apply Finset.sum_le_sum; intro i _
          have := Pi_ge x hx f hf t i
          rwa [neg_mul] at this
  have hR1 : (1 - ε) * Real.exp (-(2*Y)/k) ≤ ε := by
    have hi : ∀ i : Fin k,
        ∑ t ∈ Finset.univ.filter (fun t => g t = ∅), PF x {i} f t ≤ ε := by
      intro i
      have h1 := htot {i}
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun t => g t = {i})] at h1
      have h2 := hsol {i}
      have h3 : ∑ t ∈ Finset.univ.filter (fun t => g t = ∅), PF x {i} f t ≤
          ∑ t ∈ Finset.univ.filter (fun t => ¬ g t = {i}), PF x {i} f t := by
        apply Finset.sum_le_sum_of_subset_of_nonneg
        · intro t ht
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht ⊢
          rw [ht]; exact (Finset.singleton_ne_empty i).symm
        · intro t _ _; exact PF_nonneg _ _ _ _
      linarith
    have h0 := hsol ∅
    have hE : 0 ≤ Real.exp (-(2*Y)/k) := (Real.exp_pos _).le
    have key : (k:ℝ) * ((1 - ε) * Real.exp (-(2*Y)/k)) ≤ (k:ℝ) * ε := by
      calc (k:ℝ) * ((1 - ε) * Real.exp (-(2*Y)/k))
          = (1 - ε) * ((k:ℝ) * Real.exp (-(2*Y)/k)) := by ring
        _ ≤ (∑ t ∈ Finset.univ.filter (fun t => g t = ∅), PF x ∅ f t) *
              ((k:ℝ) * Real.exp (-(2*Y)/k)) :=
            mul_le_mul_of_nonneg_right h0 (by positivity)
        _ = ∑ t ∈ Finset.univ.filter (fun t => g t = ∅),
              PF x ∅ f t * ((k:ℝ) * Real.exp (-(2*Y)/k)) := Finset.sum_mul _ _ _
        _ ≤ ∑ t ∈ Finset.univ.filter (fun t => g t = ∅), PF x ∅ f t * ∑ i, Pi x f t i :=
            Finset.sum_le_sum (fun t _ => mul_le_mul_of_nonneg_left (hPi1 t) (PF_nonneg _ _ _ _))
        _ = ∑ i, ∑ t ∈ Finset.univ.filter (fun t => g t = ∅), Pi x f t i * PF x ∅ f t := by
            rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro t _
            rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro i _; ring
        _ ≤ ∑ i : Fin k, ∑ t ∈ Finset.univ.filter (fun t => g t = ∅), PF x {i} f t := by
            apply Finset.sum_le_sum; intro i _
            apply Finset.sum_le_sum; intro t _
            have := flip_le x hx f hf t i ∅ (Finset.notMem_empty i)
            simpa using this
        _ ≤ ∑ _i : Fin k, ε := Finset.sum_le_sum (fun i _ => hi i)
        _ = (k:ℝ) * ε := by simp
    exact le_of_mul_le_mul_left key hkr

  set U := fun t : Tr k n => Finset.univ.filter (fun i => aa x f t i false ≠ 0) with hU
  set σ : ℝ := (k/2) * Real.exp (-(4*Y)/k) with hσ
  have hσ0 : 0 ≤ σ := by positivity
  have hM : ∀ t, PF x (g t) f t * (1 + if k ≤ 2 * (U t).card then σ else 0) ≤
      ∑ F, PF x F f t := by
    intro t
    have r := ratio x hx f hf t (g t)
    have hPF := PF_nonneg x (g t) f t
    have hpos : ∀ i ∈ U t, 0 ≤ Pi x f t i := fun i _ => Pi_nonneg x hx f hf t i
    have hprod := one_add_le_prod (U t) (fun i => Pi x f t i) hpos
    have hsum0 : 0 ≤ ∑ i ∈ U t, Pi x f t i := Finset.sum_nonneg hpos
    split_ifs with hl
    · have hcpos : 0 < (U t).card := by omega
      have hne : (U t).Nonempty := Finset.card_pos.mp hcpos
      have hcr : (0:ℝ) < (U t).card := by exact_mod_cast hcpos
      have hkc : (k:ℝ) ≤ 2 * (U t).card := by exact_mod_cast hl
      have j := jensen (U t) hne (fun i => 2 * ∑ d, qq x (f d t i))
      have hsub : ∑ i ∈ U t, ∑ d, qq x (f d t i) ≤ Y :=
        le_trans (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
          (fun i _ _ => hQnn t i)) (hQ t)
      have hsub2 : ∑ i ∈ U t, 2 * ∑ d, qq x (f d t i) ≤ 2 * Y := by
        rw [← Finset.mul_sum]; linarith
      have hsig : σ ≤ ∑ i ∈ U t, Pi x f t i := by
        calc σ ≤ ((U t).card : ℝ) * Real.exp (-(∑ i ∈ U t, 2 * ∑ d, qq x (f d t i)) / (U t).card) := by
              rw [hσ]
              apply mul_le_mul (by linarith) _ (Real.exp_pos _).le hcr.le
              apply Real.exp_le_exp.mpr
              rw [neg_div, neg_div, neg_le_neg_iff, div_le_div_iff₀ hcr hkr]
              have hs0 : 0 ≤ ∑ i ∈ U t, 2 * ∑ d, qq x (f d t i) :=
                Finset.sum_nonneg (fun i _ => by linarith [hQnn t i])
              nlinarith
          _ ≤ _ := j
          _ ≤ ∑ i ∈ U t, Pi x f t i := by
              apply Finset.sum_le_sum; intro i _
              have := Pi_ge x hx f hf t i
              rwa [neg_mul] at this
      calc PF x (g t) f t * (1 + σ) ≤ PF x (g t) f t * ∏ i ∈ U t, (1 + Pi x f t i) :=
            mul_le_mul_of_nonneg_left (by linarith) hPF
        _ ≤ _ := r
    · calc PF x (g t) f t * (1 + 0) ≤ PF x (g t) f t * ∏ i ∈ U t, (1 + Pi x f t i) :=
            mul_le_mul_of_nonneg_left (by linarith) hPF
        _ ≤ _ := r
  have hW : ∑ t, ∑ F, PF x F f t = (2:ℝ)^k := by
    rw [Finset.sum_comm]; simp [htot]
  have hS : (2:ℝ)^k * (1 - ε) ≤ ∑ t, PF x (g t) f t := by
    calc (2:ℝ)^k * (1 - ε) = ∑ _F : Finset (Fin k), (1 - ε) := by simp; ring
      _ ≤ ∑ F : Finset (Fin k), ∑ t ∈ Finset.univ.filter (fun t => g t = F), PF x F f t :=
          Finset.sum_le_sum (fun F _ => hsol F)
      _ = ∑ F : Finset (Fin k), ∑ t ∈ Finset.univ.filter (fun t => g t = F), PF x (g t) f t := by
          apply Finset.sum_congr rfl; intro F _
          apply Finset.sum_congr rfl; intro t ht
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht; rw [ht]
      _ = ∑ t, PF x (g t) f t := Finset.sum_fiberwise _ _ _
  have hsmall : 2 * ∑ t ∈ Finset.univ.filter (fun t => ¬ k ≤ 2 * (U t).card), ∑ F, PF x F f t
      ≤ (2:ℝ)^k := by
    rw [Finset.sum_comm]
    have : ∀ F : Finset (Fin k),
        ∑ t ∈ Finset.univ.filter (fun t => ¬ k ≤ 2 * (U t).card), PF x F f t ≤
          if 2 * Fᶜ.card < k then 1 else 0 := by
      intro F
      split_ifs with hF
      · rw [← htot F]
        exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          (fun t _ _ => PF_nonneg _ _ _ _)
      · apply le_of_eq
        apply Finset.sum_eq_zero
        intro t ht
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht
        by_contra hne
        have hsub : Fᶜ ⊆ U t := by
          intro i hi
          rw [Finset.mem_compl] at hi
          simp only [hU, Finset.mem_filter, Finset.mem_univ, true_and]
          exact supp x F f t hne i hi
        have := Finset.card_le_card hsub
        omega
    calc 2 * ∑ F : Finset (Fin k), ∑ t ∈ Finset.univ.filter (fun t => ¬ k ≤ 2 * (U t).card),
          PF x F f t ≤ 2 * ∑ F : Finset (Fin k), (if 2 * Fᶜ.card < k then (1:ℝ) else 0) := by
          linarith [Finset.sum_le_sum (fun F (_ : F ∈ Finset.univ) => this F)]
      _ = 2 * ((Finset.univ.filter (fun F : Finset (Fin k) => 2 * Fᶜ.card < k)).card : ℝ) := by
          rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const]; simp
      _ ≤ (2:ℝ)^k := by exact_mod_cast half_count k
  have hR2 : σ ≤ 1 := by
    set S := ∑ t, PF x (g t) f t
    set Sl := ∑ t ∈ Finset.univ.filter (fun t => k ≤ 2 * (U t).card), PF x (g t) f t
    set Ss := ∑ t ∈ Finset.univ.filter (fun t => ¬ k ≤ 2 * (U t).card), PF x (g t) f t
    have hsplit : Sl + Ss = S := Finset.sum_filter_add_sum_filter_not _ _ _
    have hSs : Ss ≤ ∑ t ∈ Finset.univ.filter (fun t => ¬ k ≤ 2 * (U t).card), ∑ F, PF x F f t := by
      apply Finset.sum_le_sum; intro t ht
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht
      have := hM t; simp only [ht, if_false, add_zero, mul_one] at this; exact this
    have hlhs : ∑ t, PF x (g t) f t * (1 + if k ≤ 2 * (U t).card then σ else 0) = S + σ * Sl := by
      simp only [mul_add, mul_one, Finset.sum_add_distrib, mul_ite, mul_zero]
      rw [← Finset.sum_filter, Finset.mul_sum]
      congr 1; apply Finset.sum_congr rfl; intro t _; ring
    have htotal : S + σ * Sl ≤ (2:ℝ)^k := by
      rw [← hlhs, ← hW]; exact Finset.sum_le_sum (fun t _ => hM t)
    have hW0 : (0:ℝ) < 2^k := by positivity
    have hSl : (2:ℝ)^k / 4 ≤ Sl := by nlinarith
    by_contra hcon
    have hcon' := not_le.mp hcon
    nlinarith

  by_contra hcon0
  have hcon := not_le.mp hcon0
  set lam := Nat.log2 k
  have hklam : 2^lam ≤ k := Nat.log2_self_le (by omega)
  have hBr : (0:ℝ) < ((x:ℝ)+1)^2 := by positivity
  set Xr : ℝ := Y / k with hXr
  have hconr : 24 * Xr < (c:ℝ) + lam := by
    have h' : ((24*n*(k + min b k * x) : ℕ) : ℝ) < ((k*(x+1)^2*(c + lam) : ℕ) : ℝ) := by
      exact_mod_cast hcon
    push_cast at h'
    have hD : (0:ℝ) < k * ((x:ℝ)+1)^2 := by positivity
    have key : 24 * Xr * (k * ((x:ℝ)+1)^2) = 24 * n * (k + (min b k : ℕ) * x) := by
      rw [hXr, hY]; field_simp
    push_cast at key
    have : 24 * Xr * (k * ((x:ℝ)+1)^2) < ((c:ℝ) + lam) * (k * ((x:ℝ)+1)^2) := by
      rw [key]; linarith
    exact lt_of_mul_lt_mul_right this hD.le
  have hA2 : (2:ℝ)^c - 1 ≤ Real.exp (2 * Xr) := by
    have e : Real.exp (-(2*Y)/k) = (Real.exp (2 * Xr))⁻¹ := by
      rw [← Real.exp_neg, hXr]; ring_nf
    rw [e] at hR1
    have hp := Real.exp_pos (2 * Xr)
    rw [← div_eq_mul_inv, div_le_iff₀ hp, hε] at hR1
    have h2 : (0:ℝ) < 2^c := by positivity
    have : ((1:ℝ) - 1 / 2 ^ c) * 2^c = 2^c - 1 := by field_simp
    nlinarith [mul_le_mul_of_nonneg_left hR1 h2.le]
  have hA4 : (k:ℝ) / 2 ≤ Real.exp (4 * Xr) := by
    have e : Real.exp (-(4*Y)/k) = (Real.exp (4 * Xr))⁻¹ := by
      rw [← Real.exp_neg, hXr]; ring_nf
    rw [hσ, e, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)] at hR2
    linarith
  have h24 : Real.exp (24 * Xr) = Real.exp (2 * Xr) ^ 8 * Real.exp (4 * Xr) ^ 2 := by
    rw [← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_add]; congr 1; push_cast; ring
  have hL : Real.exp (24 * Xr) < (3:ℝ)^c * 3^lam := by
    calc Real.exp (24 * Xr) < Real.exp ((c:ℝ) + lam) := Real.exp_lt_exp.mpr hconr
      _ = Real.exp 1 ^ (c + lam) := by rw [← Real.exp_nat_mul]; push_cast; ring_nf
      _ ≤ (3:ℝ) ^ (c + lam) := by
          apply pow_le_pow_left₀ (Real.exp_pos _).le
          have := Real.exp_one_lt_d9; linarith
      _ = (3:ℝ)^c * 3^lam := pow_add _ _ _
  obtain ⟨c', rfl⟩ : ∃ c', c = c' + 2 := ⟨c - 2, by omega⟩
  have hc1 : (3:ℝ) * 2^c' ≤ (2:ℝ)^(c'+2) - 1 := by
    have : (1:ℝ) ≤ 2^c' := one_le_pow₀ (by norm_num)
    rw [pow_add]; nlinarith
  have hc2 : (36:ℝ) * 3^c' ≤ ((2:ℝ)^(c'+2) - 1)^8 := by
    calc (36:ℝ) * 3^c' ≤ 6561 * 256^c' := by
          have : (3:ℝ)^c' ≤ 256^c' := pow_le_pow_left₀ (by norm_num) (by norm_num) _
          nlinarith [pow_pos (by norm_num : (0:ℝ) < 3) c']
      _ = (3 * 2^c')^8 := by rw [mul_pow, ← pow_mul, mul_comm c' 8, pow_mul]; norm_num
      _ ≤ _ := pow_le_pow_left₀ (by positivity) hc1 _
  have hk2 : (3:ℝ)^lam ≤ (k:ℝ)^2 := by
    have : ((2^lam : ℕ) : ℝ) ≤ k := by exact_mod_cast hklam
    push_cast at this
    calc (3:ℝ)^lam ≤ 4^lam := pow_le_pow_left₀ (by norm_num) (by norm_num) _
      _ = ((2:ℝ)^lam)^2 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
      _ ≤ (k:ℝ)^2 := pow_le_pow_left₀ (by positivity) this _
  have h0 : (0:ℝ) ≤ (2:ℝ)^(c'+2) - 1 := le_trans (by positivity) hc1
  have hE2 := pow_le_pow_left₀ h0 hA2 8
  have hE4 := pow_le_pow_left₀ (by positivity) hA4 2
  rw [h24] at hL
  have hm := mul_le_mul hc2 hk2 (by positivity) (pow_nonneg h0 8)
  have hfin : (3:ℝ)^(c'+2) * 3^lam ≤ ((2:ℝ)^(c'+2) - 1)^8 * ((k:ℝ)/2)^2 := by
    rw [pow_add, div_pow]; linarith
  have hm2 := mul_le_mul hE2 hE4 (by positivity) (by positivity)
  linarith

lemma div_step (y m k : ℕ) (hk : 0 < k) (hm : m ≤ k) :
    (y + m) / k = y / k + (if y / k < (y + m) / k then 1 else 0) := by
  have h1 : (y + m) / k ≤ (y + k) / k := Nat.div_le_div_right (by omega)
  have h2 : (y + k) / k = y / k + 1 := Nat.add_div_right y hk
  have h3 : y / k ≤ (y + m) / k := Nat.div_le_div_right (by omega)
  split_ifs <;> omega

lemma cnt_range (m k i : ℕ) (hk : 0 < k) (hm : m ≤ k) (hi : i < k) : ∀ n : ℕ,
    ∑ d ∈ Finset.range n, (if (d*m + i)/k < (d*m + m + i)/k then 1 else 0) = (n*m + i)/k := by
  intro n
  induction n with
  | zero => simp [Nat.div_eq_of_lt hi]
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    have := div_step (n*m + i) m k hk hm
    rw [show n*m + i + m = (n+1)*m + i by ring] at this
    rw [show n*m + m + i = (n+1)*m + i by ring]
    omega

lemma pinned_iff (z m k : ℕ) (hk : 0 < k) (hm : m ≤ k) :
    z / k < (z + m) / k → k - m ≤ z % k := by
  intro h
  have e : z + m = k * (z / k) + (z % k + m) := by
    have := Nat.div_add_mod z k; omega
  rw [e, Nat.mul_add_div hk] at h
  have : 1 ≤ (z % k + m) / k := by omega
  have := (Nat.le_div_iff_mul_le hk).mp this
  omega

lemma cost_le (y m k : ℕ) (hk : 0 < k) (hm : m ≤ k) :
    (Finset.univ.filter (fun i : Fin k => (y + i.val)/k < (y + m + i.val)/k)).card ≤ m := by
  have hsub : ∀ i ∈ Finset.univ.filter (fun i : Fin k => (y + i.val)/k < (y + m + i.val)/k),
      (fun i : Fin k => (y + i.val) % k) i ∈ Finset.Ico (k - m) k := by
    intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
    rw [show y + m + i.val = (y + i.val) + m by ring] at hi
    have := pinned_iff (y + i.val) m k hk hm hi
    simp only [Finset.mem_Ico]
    exact ⟨this, Nat.mod_lt _ hk⟩
  have hinj : Set.InjOn (fun i : Fin k => (y + i.val) % k)
      (Finset.univ.filter (fun i : Fin k => (y + i.val)/k < (y + m + i.val)/k)) := by
    intro i _ j _ hij
    simp only at hij
    have := Nat.ModEq.add_left_cancel' y hij
    unfold Nat.ModEq at this
    rw [Nat.mod_eq_of_lt i.isLt, Nat.mod_eq_of_lt j.isLt] at this
    exact Fin.ext this
  have := Finset.card_le_card_of_injOn _ hsub hinj
  simp only [Nat.card_Ico] at this
  omega

set_option maxHeartbeats 1000000 in
lemma upper (x k n b c : ℕ) (hx : 0 < x) (hk : 0 < k) (hc : 2 ≤ c)
    (h : 4*k*(x+1)^2*(c + Nat.log2 k) ≤ n*(k + min b k * x)) :
    ∃ pins : Fin n → Fin k → Pin, (∀ d, mycost (pins d) ≤ b ∧ ∀ i, lgl (pins d i)) ∧
    ∃ g : Tr k n → Finset (Fin k), ∀ F, 1 - 1/(2:ℝ)^c ≤
      ∑ t ∈ Finset.univ.filter (fun t => g t = F), PF x F (fun d _ => pins d) t := by
  set m := min b k with hmdef
  have hmk : m ≤ k := min_le_right _ _
  have hmb : m ≤ b := min_le_left _ _
  let pinned : ℕ → ℕ → Prop := fun d i => (d*m + i)/k < (d*m + m + i)/k
  let pins : Fin n → Fin k → Pin := fun d i =>
    if pinned d.val i.val then (some true, none) else (none, none)
  have hlgl : ∀ d i, lgl (pins d i) := by
    intro d i; simp only [pins]; split_ifs <;> simp [lgl]
  refine ⟨pins, fun d => ⟨?_, hlgl d⟩, ?_⟩
  ·
    unfold mycost
    calc ∑ i, ((if (pins d i).1.isSome then 1 else 0) + (if (pins d i).2.isSome then 1 else 0))
        = ∑ i : Fin k, (if pinned d.val i.val then 1 else 0) := by
          apply Finset.sum_congr rfl; intro i _
          by_cases hp : pinned d.val i.val <;> simp [pins, hp]
      _ = (Finset.univ.filter (fun i : Fin k => pinned d.val i.val)).card := by
          rw [Finset.card_filter]
      _ ≤ m := cost_le (d.val * m) m k hk hmk
      _ ≤ b := hmb
  set f : Pl k n := fun d _ => pins d with hfdef
  have hf : Leg f := fun d t i => hlgl d i
  have hpre : ∀ d s t, (∀ j, j < d → s j = t j) → f d s = f d t := fun _ _ _ _ => rfl
  have htot := fun F => PF_tot x hx F f hf hpre
  let g : Tr k n → Finset (Fin k) := fun t => Finset.univ.filter (fun i => ∃ d, t d i = (true, false))
  refine ⟨g, fun F => ?_⟩
  set ε : ℝ := 1/(2:ℝ)^c with hε
  set Pc : Fin k → ℝ := fun i => ∏ d, (1 - qq x (pins d i)) with hPc
  have hPcPi : ∀ t i, Pi x f t i = Pc i := fun t i => rfl

  have hfail : ∑ t ∈ Finset.univ.filter (fun t => ¬ g t = F), PF x F f t ≤ ∑ i ∈ F, Pc i := by
    calc ∑ t ∈ Finset.univ.filter (fun t => ¬ g t = F), PF x F f t
        ≤ ∑ t ∈ Finset.univ.filter (fun t => ¬ g t = F),
            ∑ i ∈ F, (if ∀ d, t d i ≠ (true, false) then PF x F f t else 0) := by
          apply Finset.sum_le_sum; intro t ht
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht
          by_cases h0 : PF x F f t = 0
          · rw [h0]; exact Finset.sum_nonneg (fun i _ => by split_ifs <;> simp)
          · have hsub : g t ⊆ F := by
              intro i hi
              by_contra hiF
              have := noev_of x f t i (supp x F f t h0 i hiF)
              simp only [g, Finset.mem_filter, Finset.mem_univ, true_and] at hi
              obtain ⟨d, hd⟩ := hi
              exact this d hd
            obtain ⟨i, hiF, hig⟩ := Finset.exists_of_ssubset (Finset.ssubset_iff_subset_ne.mpr ⟨hsub, ht⟩)
            have hne : ∀ d, t d i ≠ (true, false) := by
              intro d hd; apply hig
              simp only [g, Finset.mem_filter, Finset.mem_univ, true_and]; exact ⟨d, hd⟩
            have := Finset.single_le_sum
              (f := fun i => (if ∀ d, t d i ≠ (true, false) then PF x F f t else 0))
              (fun j _ => by split_ifs <;> simp [PF_nonneg]) hiF
            simpa [hne] using this
      _ ≤ ∑ t, ∑ i ∈ F, (if ∀ d, t d i ≠ (true, false) then PF x F f t else 0) := by
          apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          intro t _ _; exact Finset.sum_nonneg (fun i _ => by split_ifs <;> simp [PF_nonneg])
      _ = ∑ i ∈ F, ∑ t, (if ∀ d, t d i ≠ (true, false) then PF x F f t else 0) := Finset.sum_comm
      _ ≤ ∑ i ∈ F, Pc i := by
          apply Finset.sum_le_sum; intro i hi
          have hiE : i ∉ F.erase i := Finset.notMem_erase i F
          calc ∑ t, (if ∀ d, t d i ≠ (true, false) then PF x F f t else 0)
              ≤ ∑ t, Pc i * PF x (F.erase i) f t := by
                apply Finset.sum_le_sum; intro t _
                split_ifs with hne
                · have := flip_eq x hx f hf t i (F.erase i) hiE hne
                  rw [Finset.insert_erase hi] at this
                  rw [← this, hPcPi]
                · exact mul_nonneg (by rw [← hPcPi t]; exact Pi_nonneg x hx f hf t i)
                    (PF_nonneg _ _ _ _)
            _ = Pc i := by rw [← Finset.mul_sum, htot, mul_one]

  set lam := Nat.log2 k
  set L := c + lam
  have hPcle : ∀ i, Pc i ≤ Real.exp (1 - 4 * (L:ℝ)) := by
    intro i
    set cnt := (Finset.univ.filter (fun d : Fin n => pinned d.val i.val)).card with hcnt
    have hcnt' : cnt = (n*m + i.val)/k := by
      rw [hcnt, Finset.card_filter, Fin.sum_univ_eq_sum_range (fun d => if pinned d i.val then 1 else 0) n]
      exact cnt_range m k i.val hk hmk i.isLt n
    have hq : ∑ d, qq x (pins d i) = ((n:ℝ) + cnt * x) / ((x:ℝ)+1)^2 := by
      have hxr : (0:ℝ) < x := by exact_mod_cast hx
      have e : ∀ d : Fin n, qq x (pins d i) =
          ((1:ℝ) + (if pinned d.val i.val then 1 else 0) * x) / ((x:ℝ)+1)^2 := by
        intro d; simp only [pins]
        split_ifs
        · rw [qq_pin x hx]; field_simp; ring
        · rw [qq_none x hx]; simp
      simp only [e]
      rw [← Finset.sum_div, Finset.sum_add_distrib, ← Finset.sum_mul]
      congr 2
      · simp
      · rw [hcnt, Finset.card_filter]; push_cast; rfl

    have hnat : 4*(x+1)^2*L ≤ n + cnt * x + (x+1)^2 := by
      have hd : n*m < k * (n*m/k + 1) := Nat.lt_mul_div_succ (n*m) hk
      have hc1 : n*m/k ≤ cnt := by rw [hcnt']; exact Nat.div_le_div_right (by omega)
      have hx2 : x ≤ (x+1)^2 := by nlinarith
      have : k * (4*(x+1)^2*L) ≤ k * (n + cnt * x + (x+1)^2) := by
        have h1 : k * (n*m/k + 1) ≤ k * (cnt + 1) := Nat.mul_le_mul_left _ (by omega)
        have h2 : n*m*x ≤ k*(cnt+1)*x := Nat.mul_le_mul_right _ (by nlinarith)
        nlinarith
      exact Nat.le_of_mul_le_mul_left this hk
    have hreal : 4 * (L:ℝ) - 1 ≤ ((n:ℝ) + cnt * x) / ((x:ℝ)+1)^2 := by
      have : ((4*(x+1)^2*L : ℕ) : ℝ) ≤ ((n + cnt * x + (x+1)^2 : ℕ) : ℝ) := by exact_mod_cast hnat
      push_cast at this
      rw [le_div_iff₀ (by positivity)]; nlinarith
    calc Pc i ≤ ∏ d, Real.exp (-qq x (pins d i)) := by
          apply Finset.prod_le_prod₀
          · intro d _; exact (fac_bounds x hx _ (hlgl d i)).1
          · intro d _; exact Real.one_sub_le_exp_neg _
      _ = Real.exp (-∑ d, qq x (pins d i)) := by rw [← Real.exp_sum, Finset.sum_neg_distrib]
      _ ≤ Real.exp (1 - 4 * (L:ℝ)) := by
          apply Real.exp_le_exp.mpr; rw [hq]; linarith
  have hsumPc : ∑ i ∈ F, Pc i ≤ ε := by
    have hcard : (F.card : ℝ) ≤ k := by exact_mod_cast (by simpa using Finset.card_le_univ F)
    have hk2 : k < 2^(lam+1) := Nat.lt_log2_self
    have hN : (2:ℝ)^(4*L - 1) ≤ Real.exp (4 * (L:ℝ) - 1) := by
      have e : (4 * (L:ℝ) - 1) = ((4*L - 1 : ℕ) : ℝ) * 1 := by
        have : 1 ≤ 4*L := by omega
        push_cast [this]; ring
      rw [e, Real.exp_nat_mul]
      apply pow_le_pow_left₀ (by norm_num)
      have := Real.add_one_le_exp 1; linarith
    have hpow : (k:ℝ) * 2^c ≤ 2^(4*L - 1) := by
      have : k * 2^c ≤ 2^(4*L-1) := by
        calc k * 2^c ≤ 2^(lam+1) * 2^c := Nat.mul_le_mul_right _ hk2.le
          _ = 2^(lam+1+c) := by ring
          _ ≤ 2^(4*L-1) := Nat.pow_le_pow_right (by norm_num) (by omega)
      exact_mod_cast this
    have hE : Real.exp (1 - 4 * (L:ℝ)) = (Real.exp (4 * (L:ℝ) - 1))⁻¹ := by
      rw [← Real.exp_neg]; ring_nf
    calc ∑ i ∈ F, Pc i ≤ ∑ _i ∈ F, Real.exp (1 - 4 * (L:ℝ)) := Finset.sum_le_sum (fun i _ => hPcle i)
      _ = F.card * Real.exp (1 - 4 * (L:ℝ)) := by simp
      _ ≤ k * Real.exp (1 - 4 * (L:ℝ)) := mul_le_mul_of_nonneg_right hcard (Real.exp_pos _).le
      _ ≤ ε := by
          rw [hE, hε, ← div_eq_mul_inv, div_le_div_iff₀ (Real.exp_pos _) (by positivity)]
          linarith
  have hsplit := Finset.sum_filter_add_sum_filter_not Finset.univ (fun t => g t = F) (PF x F f)
  rw [htot F] at hsplit
  linarith

lemma cL1 (r : ℕ) [DecidablePred (fun x : Finset (Fin r) × Finset (Fin r) => x.2 = ∅)] :
    (Finset.univ.filter (fun x : Finset (Fin r) × Finset (Fin r) => x.2 = ∅)).card = 2^r := by
  rw [show Finset.univ.filter (fun x : Finset (Fin r) × Finset (Fin r) => x.2 = ∅) =
    Finset.univ ×ˢ {∅} by ext ⟨a, b⟩; simp [eq_comm]]
  simp

lemma cL2 (r : ℕ) [DecidablePred (fun x : Finset (Fin r) × Finset (Fin r) => x.1 = Finset.univ ∧ x.2 = ∅)] :
    (Finset.univ.filter (fun x : Finset (Fin r) × Finset (Fin r) =>
      x.1 = Finset.univ ∧ x.2 = ∅)).card = 1 := by
  rw [show Finset.univ.filter (fun x : Finset (Fin r) × Finset (Fin r) =>
      x.1 = Finset.univ ∧ x.2 = ∅) = {(Finset.univ, ∅)} by ext ⟨a, b⟩; simp]
  simp

lemma cL3 (r : ℕ) [DecidablePred (fun x : Finset (Fin r) × Finset (Fin r) => x.1 = Finset.univ)] :
    (Finset.univ.filter (fun x : Finset (Fin r) × Finset (Fin r) => x.1 = Finset.univ)).card = 2^r := by
  rw [show Finset.univ.filter (fun x : Finset (Fin r) × Finset (Fin r) => x.1 = Finset.univ) =
    {Finset.univ} ×ˢ Finset.univ by ext ⟨a, b⟩; simp [eq_comm]]
  simp

end PEqualNP.Outside.L_lib_1951

theorem PEqualNP.Outside.L_lib_1951 :
letI : ∀ P : Prop, Decidable P := Classical.propDecidable
∀ k r b n c : Nat, 0 < k → 2 ≤ c →
let I := Fin k
let Leaf := Finset (Fin r)
let Pair := Bool × Bool
let Row := I → Pair
let Probe := I → (Option Bool × Option Bool)
let Trace := Fin n → Row
let localWeight := fun (free : Bool) (v : Pair) =>
  ((Finset.univ : Finset (Leaf × Leaf)).filter (fun S =>
    (v.1 = true → S.1 = Finset.univ) ∧ (v.2 = false → S.2 = ∅) ∧
    (free = false → (v.1 = true → v.2 = true)))).card
let cost : Probe → Nat := fun u => Finset.univ.sum (fun i : I =>
  (if (u i).1.isSome then 1 else 0) + (if (u i).2.isSome then 1 else 0))
let legal := fun u : Probe => cost u ≤ b ∧
  ∀ i, ¬((u i).1 = some true ∧ (u i).2 = some false)
let w := fun (free : Bool) (pins : Option Bool × Option Bool) (v : Pair) =>
  if (pins.1 = none ∨ pins.1 = some v.1) ∧ (pins.2 = none ∨ pins.2 = some v.2)
  then localWeight free v else 0
let P := fun (F : Finset I) (u : Probe) (v : Row) =>
  Finset.univ.prod (fun i : I =>
    ((w (decide (i ∈ F)) (u i) (v i) : Nat) : ℚ) /
    ((Finset.univ.sum (w (decide (i ∈ F)) (u i)) : Nat) : ℚ))
let Plan := Fin n → Trace → Probe
let solves := fun (f : Plan) (g : Trace → Finset I) =>
  ∀ F : Finset I, 1 - 1/(2 : ℚ)^c ≤
    ((Finset.univ : Finset Trace).filter (fun t => g t = F)).sum
      (fun t => Finset.univ.prod (fun i => P F (f i t) (t i)))
let usable := fun f : Plan => (∀ i t, legal (f i t)) ∧
  (∀ (i : Fin n) (s t : Trace), (∀ j : Fin n, j < i → s j = t j) → f i s = f i t)
let T := 2^r + 1
let B := k + min b k * (T-1)
let L := c + Nat.log2 k
((∃ f g, usable f ∧ solves f g) → k*T^2*L ≤ 24*n*B) ∧
(4*k*T^2*L ≤ n*B → ∃ pins : Fin n → Probe, (∀ i, legal (pins i)) ∧
  ∃ g : Trace → Finset I, solves (fun i _ => pins i) g) := by
  open PEqualNP.Outside.L_lib_1951 in
  intro k r b n c hk hc I Leaf Pair Row Probe Trace localWeight cost legal w P Plan solves usable T B L
  have hx : 0 < 2^r := by positivity
  have hlw : ∀ fr v, localWeight fr v = lw (2^r) fr v := by
    intro fr v
    rcases v with ⟨_|_, _|_⟩ <;> cases fr <;> simp [localWeight, lw] <;>
      first | exact cL1 r | exact cL2 r | exact cL3 r | simp [Leaf]
  have hw : ∀ fr p v, w fr p v = wt (2^r) fr p v := by
    intro fr p v
    simp only [w, wt, hlw]
    try (split_ifs <;> simp_all)
  have hPr : ∀ (F : Finset I) (u : Probe) (v : Row), ((P F u v : ℚ) : ℝ) = rowP (2^r) F u v := by
    intro F u v
    simp only [P, rowP, Rat.cast_prod, Rat.cast_div, Rat.cast_natCast]
    apply Finset.prod_congr rfl; intro i _
    by_cases hi : i ∈ F <;> simp [hi, hw, pr, Z, Nat.cast_sum] <;> rfl
  have hcost : ∀ u : Probe, cost u = mycost u := by
    intro u; simp only [cost, mycost]; apply Finset.sum_congr rfl; intro i _
    cases h1 : (u i).1 <;> cases h2 : (u i).2 <;> simp
  have hlegal : ∀ u, legal u ↔ mycost u ≤ b ∧ ∀ i, lgl (u i) := by
    intro u; simp only [legal, hcost, lgl]
  have hx1 : T - 1 = 2^r := by simp [T]
  constructor
  · rintro ⟨f, g, ⟨hleg, hpre⟩, hsol⟩
    have hsol' : ∀ F, 1 - 1/(2:ℝ)^c ≤
        ∑ t ∈ Finset.univ.filter (fun t => g t = F), PF (2^r) F f t := by
      intro F
      have h1 := hsol F
      have h2 := (Rat.cast_le (K := ℝ)).mpr h1
      push_cast at h2
      convert h2 using 1
      apply Finset.sum_congr (by ext; simp)
      intro t _
      simp only [PF, hPr]
    have := lower (2^r) k n b c hx hk hc f (fun d t i => ((hlegal _).mp (hleg d t)).2 i)
      (fun d t => ((hlegal _).mp (hleg d t)).1) hpre g hsol'
    show k*T^2*L ≤ 24*n*B
    simp only [B, hx1]
    exact this
  · intro hnb
    simp only [B, hx1] at hnb
    obtain ⟨pins, hpl, g, hg⟩ := upper (2^r) k n b c hx hk hc hnb
    refine ⟨pins, fun d => (hlegal _).mpr (hpl d), g, fun F => ?_⟩
    have := hg F
    rw [← Rat.cast_le (K := ℝ)]
    push_cast
    convert this using 1
    apply Finset.sum_congr (by ext; simp)
    intro t _
    simp only [PF, hPr]
