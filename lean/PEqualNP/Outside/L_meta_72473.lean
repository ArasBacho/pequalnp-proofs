import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_72473
open PEqualNP.CircuitLowerBounds

def stp (w : List Bool) (g : Gate) : List Bool :=
  w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]

theorem wires_eq (C : Circuit) (x : List Bool) : C.wires x = C.gates.foldl stp x := rfl

theorem getD_stp (w : List Bool) (g : Gate) (i : ℕ) :
    (stp w g).getD i false = if i < w.length then w.getD i false else
      if i = w.length then g.op.eval (g.inputs.map fun i => w.getD i false) else false := by
  unfold stp
  split_ifs with h1 h2
  · rw [List.getD_append _ _ _ _ h1]
  · subst h2; simp
  · rw [List.getD_eq_default]; simp; omega

theorem len_foldl (gs : List Gate) (x : List Bool) :
    (gs.foldl stp x).length = x.length + gs.length := by
  induction gs generalizing x with
  | nil => simp
  | cons g gs ih => simp only [List.foldl_cons, ih, stp, List.length_append, List.length_cons,
      List.length_nil]; omega

theorem getD_foldl_lt (gs : List Gate) (x : List Bool) (i : ℕ) (h : i < x.length) :
    (gs.foldl stp x).getD i false = x.getD i false := by
  induction gs generalizing x with
  | nil => rfl
  | cons g gs ih =>
    rw [List.foldl_cons, ih _ (by simp [stp]; omega), getD_stp, if_pos h]

def LeB (x y : List Bool) : Prop :=
  x.length = y.length ∧ ∀ i, x.getD i false = true → y.getD i false = true

theorem op_mono (g : Gate) (hg : g.op = GateOp.and ∨ g.op = GateOp.or) (f1 f2 : ℕ → Bool)
    (h : ∀ i, f1 i = true → f2 i = true) :
    g.op.eval (g.inputs.map f1) = true → g.op.eval (g.inputs.map f2) = true := by
  rcases hg with hg | hg <;> rw [hg] <;> simp [GateOp.eval]
  · intro H a ha; exact h _ (H a ha)
  · intro a ha H; exact ⟨a, ha, h _ H⟩

theorem foldl_mono (gs : List Gate) (hg : ∀ g ∈ gs, g.op = GateOp.and ∨ g.op = GateOp.or)
    (x y : List Bool) (h : LeB x y) : LeB (gs.foldl stp x) (gs.foldl stp y) := by
  induction gs generalizing x y with
  | nil => exact h
  | cons g gs ih =>
    apply ih (fun g' hg' => hg g' (List.mem_cons_of_mem _ hg'))
    refine ⟨by simp [stp, h.1], fun i hi => ?_⟩
    rw [getD_stp] at hi ⊢
    rw [← h.1]
    split_ifs at hi ⊢ with h1 h2
    · exact h.2 i hi
    · exact op_mono g (hg g (List.mem_cons_self ..)) _ _ h.2 hi

theorem eval_mono (D : Circuit) (hD : PEqualNP.MetaComplexity.Monotone2 D) (x y : List Bool)
    (h : LeB x y) (hx : D.eval x = true) : D.eval y = true := by
  have hg : ∀ g ∈ D.gates, g.op = GateOp.and ∨ g.op = GateOp.or := by
    intro g hg
    have := (hD g hg).1
    simpa using this
  exact (foldl_mono D.gates hg x y h).2 _ hx


def dg : Gate := ⟨GateOp.and, []⟩

theorem getD_wires_gate (gs : List Gate) (x : List Bool) (j : ℕ) (hj : j < gs.length) :
    (gs.foldl stp x).getD (x.length + j) false =
      (gs.getD j dg).op.eval ((gs.getD j dg).inputs.map fun i =>
        if i < x.length + j then (gs.foldl stp x).getD i false else false) := by
  have hsplit : gs = gs.take j ++ (gs.getD j dg) :: gs.drop (j+1) := by
    rw [List.getD_eq_getElem _ _ hj]
    simp
  set w := (gs.take j).foldl stp x with hw
  have hwl : w.length = x.length + j := by
    rw [hw, len_foldl]; simp; omega
  have hfull : gs.foldl stp x = (gs.drop (j+1)).foldl stp (stp w (gs.getD j dg)) := by
    conv_lhs => rw [hsplit]
    rw [List.foldl_append, List.foldl_cons]
  clear_value w
  rw [hfull, getD_foldl_lt _ _ _ (by simp [stp]; omega), getD_stp, if_neg (by omega),
    if_pos hwl.symm]
  congr 1
  apply List.map_congr_left
  intro i _
  split_ifs with hi
  · rw [getD_foldl_lt _ _ _ (by simp [stp]; omega), getD_stp, if_pos (by omega)]
  · rw [List.getD_eq_default]; omega

def rd (gs : List Gate) (N : ℕ) (a c : ℕ) : Prop :=
  ∃ j, j < gs.length ∧ c = N + j ∧ a ∈ (gs.getD j dg).inputs ∧ a < N + j

theorem agree (gs : List Gate) (x y : List Bool) (N : ℕ) (hx : x.length = N) (hy : y.length = N)
    (o : ℕ) (hag : ∀ i < N, Relation.ReflTransGen (rd gs N) i o → x.getD i false = y.getD i false) :
    ∀ a, a < N + gs.length → Relation.ReflTransGen (rd gs N) a o →
      (gs.foldl stp x).getD a false = (gs.foldl stp y).getD a false := by
  intro a
  induction a using Nat.strong_induction_on with
  | _ a ih =>
  intro ha hr
  by_cases haN : a < N
  · rw [getD_foldl_lt _ _ _ (by omega), getD_foldl_lt _ _ _ (by omega)]
    exact hag a haN hr
  · obtain ⟨j, rfl⟩ : ∃ j, a = N + j := ⟨a - N, by omega⟩
    have hj : j < gs.length := by omega
    have e1 := getD_wires_gate gs x j hj
    have e2 := getD_wires_gate gs y j hj
    rw [hx] at e1; rw [hy] at e2
    rw [e1, e2]
    congr 1
    apply List.map_congr_left
    intro i hi
    split_ifs with hlt
    · exact ih i hlt (by omega) (Relation.ReflTransGen.head ⟨j, hj, rfl, hi, hlt⟩ hr)
    · rfl

theorem cone_count (gs : List Gate) (N : ℕ) (hg : ∀ g ∈ gs, g.inputs.length ≤ 2) (o : ℕ)
    (ho : o < N + gs.length) (inst : DecidablePred (fun i => Relation.ReflTransGen (rd gs N) i o)) :
    ((Finset.range N).filter (fun i => Relation.ReflTransGen (rd gs N) i o)).card
      ≤ gs.length + 1 := by
  classical
  set C := (Finset.range (N + gs.length)).filter (fun i => Relation.ReflTransGen (rd gs N) i o)
  set G := (Finset.range gs.length).filter (fun j => Relation.ReflTransGen (rd gs N) (N + j) o)
  have hsub : C.erase o ⊆ G.biUnion (fun j => (gs.getD j dg).inputs.toFinset) := by
    intro a ha
    rw [Finset.mem_erase] at ha
    obtain ⟨hne, hC⟩ := ha
    rw [Finset.mem_filter] at hC
    obtain ⟨c, hac, hco⟩ := (Relation.ReflTransGen.cases_head hC.2).resolve_left hne
    obtain ⟨j, hj, rfl, hin, _⟩ := hac
    rw [Finset.mem_biUnion]
    exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hj, hco⟩, List.mem_toFinset.mpr hin⟩
  have h1 : (C.erase o).card ≤ 2 * G.card := by
    refine (Finset.card_le_card hsub).trans (Finset.card_biUnion_le.trans ?_)
    rw [mul_comm, ← smul_eq_mul, ← Finset.sum_const]
    apply Finset.sum_le_sum
    intro j hj
    refine (List.toFinset_card_le _).trans ?_
    have hjl : j < gs.length := Finset.mem_range.mp (Finset.mem_filter.mp hj).1
    rw [List.getD_eq_getElem _ _ hjl]
    exact hg _ (List.getElem_mem _)
  have hoC : o ∈ C := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ho, Relation.ReflTransGen.refl⟩
  have h2 : (C.erase o).card + 1 = C.card := Finset.card_erase_add_one hoC
  have h3 : C.filter (fun i => N ≤ i) = G.image (fun j => N + j) := by
    ext a
    simp only [C, G, Finset.mem_filter, Finset.mem_image, Finset.mem_range]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩
      exact ⟨a - N, ⟨by omega, by rwa [Nat.add_sub_cancel' h3]⟩, by omega⟩
    · rintro ⟨j, ⟨h1, h2⟩, rfl⟩
      exact ⟨⟨by omega, h2⟩, by omega⟩
  have h4 : (C.filter (fun i => N ≤ i)).card = G.card := by
    rw [h3, Finset.card_image_of_injective _ (fun a b h => by simpa using h)]
  have h5 := Finset.card_filter_add_card_filter_not (s := C) (fun i => N ≤ i)
  have h6 : (Finset.range N).filter (fun i => Relation.ReflTransGen (rd gs N) i o) =
      C.filter (fun i => ¬ N ≤ i) := by
    ext a; simp only [C, Finset.mem_filter, Finset.mem_range]; constructor
    · rintro ⟨h1, h2⟩; exact ⟨⟨by omega, h2⟩, by omega⟩
    · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨by omega, h2⟩
  have hG : G.card ≤ gs.length := by
    simpa using Finset.card_filter_le (Finset.range gs.length) _
  rw [h6]
  omega


def co (N z : ℕ) : List (Bool × ℕ) → ℕ
  | [] => z
  | _ :: R => N + R.length

def cg (N z : ℕ) : List (Bool × ℕ) → List Gate
  | [] => []
  | it :: R => cg N z R ++ [⟨if it.1 then GateOp.and else GateOp.or, [co N z R, it.2]⟩]

def cv (f : ℕ → Bool) (z : ℕ) : List (Bool × ℕ) → Bool
  | [] => f z
  | it :: R => if it.1 then (cv f z R && f it.2) else (cv f z R || f it.2)

theorem cg_length (N z : ℕ) (R : List (Bool × ℕ)) : (cg N z R).length = R.length := by
  induction R with
  | nil => rfl
  | cons it R ih => simp [cg, ih]

theorem cg_mono (N z : ℕ) (R : List (Bool × ℕ)) :
    PEqualNP.MetaComplexity.Monotone2 ⟨cg N z R, co N z R⟩ := by
  intro g hg
  induction R with
  | nil => simp [cg] at hg
  | cons it R ih =>
    simp only [cg, List.mem_append, List.mem_singleton] at hg
    rcases hg with hg | rfl
    · exact ih hg
    · refine ⟨?_, by simp⟩
      split_ifs <;> simp

theorem cg_eval (x : List Bool) (N z : ℕ) (hx : x.length = N) (hz : z < N)
    (R : List (Bool × ℕ)) (hR : ∀ it ∈ R, it.2 < N) :
    ((cg N z R).foldl stp x).getD (co N z R) false = cv (fun i => x.getD i false) z R := by
  induction R with
  | nil => simp [cg, co, cv]
  | cons it R ih =>
    have ih' := ih (fun it' h => hR it' (List.mem_cons_of_mem _ h))
    have hlen : ((cg N z R).foldl stp x).length = N + R.length := by
      rw [len_foldl, cg_length, hx]
    simp only [cg, cv, List.foldl_append, List.foldl_cons, List.foldl_nil]
    rw [show co N z (it :: R) = N + R.length from rfl, getD_stp, if_neg (by omega), if_pos hlen.symm]
    have h2 : ((cg N z R).foldl stp x).getD it.2 false = x.getD it.2 false :=
      getD_foldl_lt _ _ _ (by rw [hx]; exact hR it (List.mem_cons_self ..))
    split_ifs with h <;>
      simp only [GateOp.eval, List.map_cons, List.map_nil, List.all_cons, List.all_nil,
        List.any_cons, List.any_nil, id, Bool.and_true, Bool.or_false] <;> rw [ih', h2]

theorem chain_eval (x : List Bool) (N z : ℕ) (hx : x.length = N) (hz : z < N)
    (R : List (Bool × ℕ)) (hR : ∀ it ∈ R, it.2 < N) :
    Circuit.eval ⟨cg N z R, co N z R⟩ x = cv (fun i => x.getD i false) z R :=
  cg_eval x N z hx hz R hR

theorem cv_or {n : ℕ} (f : ℕ → Bool) (z : ℕ) (L : List (Fin n)) :
    cv f z (L.map (fun i : Fin n => (false, i.val))) = true ↔ f z = true ∨ ∃ i ∈ L, f i.val = true := by
  induction L with
  | nil => simp [cv]
  | cons a L ih =>
    simp only [List.map_cons, cv, Bool.false_eq_true, if_false, Bool.or_eq_true, ih,
      List.mem_cons]
    constructor
    · rintro ((h | ⟨i, hi, h⟩) | h)
      · exact Or.inl h
      · exact Or.inr ⟨i, Or.inr hi, h⟩
      · exact Or.inr ⟨a, Or.inl rfl, h⟩
    · rintro (h | ⟨i, (rfl | hi), h⟩)
      · exact Or.inl (Or.inl h)
      · exact Or.inr h
      · exact Or.inl (Or.inr ⟨i, hi, h⟩)

theorem cv_and {n : ℕ} (f : ℕ → Bool) (z : ℕ) (L : List (Fin n)) :
    cv f z (L.map (fun i : Fin n => (true, i.val))) = true ↔ f z = true ∧ ∀ i ∈ L, f i.val = true := by
  induction L with
  | nil => simp [cv]
  | cons a L ih =>
    simp only [List.map_cons, cv, if_true, Bool.and_eq_true, ih, List.mem_cons]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩
      exact ⟨h1, fun i hi => hi.elim (fun h => h ▸ h3) (h2 i)⟩
    · rintro ⟨h1, h2⟩
      exact ⟨⟨h1, fun i hi => h2 i (Or.inr hi)⟩, h2 a (Or.inl rfl)⟩


section core
variable {n : ℕ} [DecidableEq (Fin n)]

def Setup (u v : Fin n) (B : Finset (Finset (Fin n))) : Prop :=
  u ≠ v ∧ B.Nonempty ∧ (∀ b ∈ B, b.Nonempty) ∧ (∀ a ∈ B, ∀ b ∈ B, a ≠ b → Disjoint a b) ∧
    B.biUnion id = Finset.univ \ {u, v}

def Inp (B : Finset (Finset (Fin n))) (inp : Finset (Fin n) → List Bool) : Prop :=
  ∀ X, (inp X).length = n + 1 ∧ (∀ i : Fin n, (inp X).getD i false = true ↔ i ∈ X) ∧
    ((inp X).getD n false = true ↔ ∃ b ∈ B, Disjoint X b)

def Cor (u v : Fin n) (inp : Finset (Fin n) → List Bool) (D : Circuit) (X : Finset (Fin n)) :
    Prop := (D.eval (inp X) = true ↔ u ∈ X ∧ v ∈ X)

def Bk (u v : Fin n) (B : Finset (Finset (Fin n))) (X : Finset (Fin n)) : Prop :=
  X = {u, v} ∨ ({u, v} ⊆ X ∧ ∀ b ∈ B, (X ∩ b).card = 1) ∨
    ∃ p ∈ ({u, v} : Finset (Fin n)), X = Finset.univ.erase p ∨ ∃ b ∈ B, X = Finset.univ.erase p \ b

theorem leB_of (x y : List Bool) (hx : x.length = n + 1) (hy : y.length = n + 1)
    (h1 : ∀ i : Fin n, x.getD i false = true → y.getD i false = true)
    (h2 : x.getD n false = true → y.getD n false = true) : LeB x y := by
  refine ⟨by rw [hx, hy], fun i hi => ?_⟩
  rcases lt_trichotomy i n with h | rfl | h
  · exact h1 ⟨i, h⟩ hi
  · exact h2 hi
  · rw [List.getD_eq_default _ _ (by omega)] at hi; exact absurd hi (by simp)

theorem mem_cov {u v : Fin n} {B : Finset (Finset (Fin n))} (hS : Setup u v B) (i : Fin n) :
    (∃ b ∈ B, i ∈ b) ↔ i ≠ u ∧ i ≠ v := by
  have := congrArg (fun s => i ∈ s) hS.2.2.2.2
  simp only [Finset.mem_biUnion, id, Finset.mem_sdiff, Finset.mem_univ, true_and,
    Finset.mem_insert, Finset.mem_singleton, not_or, eq_iff_iff] at this
  exact this

theorem blk_ne {u v : Fin n} {B : Finset (Finset (Fin n))} (hS : Setup u v B) {b : Finset (Fin n)}
    (hb : b ∈ B) {i : Fin n} (hi : i ∈ b) : i ≠ u ∧ i ≠ v :=
  (mem_cov hS i).1 ⟨b, hb, hi⟩

theorem blk_eq {u v : Fin n} {B : Finset (Finset (Fin n))} (hS : Setup u v B)
    {a b : Finset (Fin n)} (ha : a ∈ B) (hb : b ∈ B) {i : Fin n} (hia : i ∈ a) (hib : i ∈ b) :
    a = b := by
  by_contra h
  exact Finset.disjoint_left.mp (hS.2.2.2.1 a ha b hb h) hia hib

theorem suff {u v : Fin n} {B : Finset (Finset (Fin n))} (hS : Setup u v B)
    {inp : Finset (Fin n) → List Bool} (hI : Inp B inp) (D : Circuit)
    (hD : PEqualNP.MetaComplexity.Monotone2 D) (hbank : ∀ X, Bk u v B X → Cor u v inp D X) :
    ∀ X, Cor u v inp D X := by
  intro X
  unfold Cor
  by_cases h : u ∈ X ∧ v ∈ X
  · simp only [h, and_self, iff_true]
    by_cases hf : ∃ b ∈ B, Disjoint X b
    · have h0 := (hbank {u, v} (Or.inl rfl)).2 (by simp)
      refine eval_mono D hD _ _ (leB_of _ _ (hI _).1 (hI _).1 (fun i hi => ?_) (fun _ => ?_)) h0
      · rw [(hI _).2.1] at hi ⊢
        simp only [Finset.mem_insert, Finset.mem_singleton] at hi
        rcases hi with rfl | rfl
        · exact h.1
        · exact h.2
      · exact (hI X).2.2.2 hf
    · simp only [not_exists, not_and] at hf
      have hne : ∀ b ∈ B, ∃ r, r ∈ X ∧ r ∈ b := by
        intro b hb
        obtain ⟨r, hr⟩ := Finset.not_disjoint_iff.mp (hf b hb)
        exact ⟨r, hr.1, hr.2⟩
      have : Nonempty (Fin n) := ⟨u⟩
      choose! r hr using hne
      set T : Finset (Fin n) := {u, v} ∪ B.image r with hT
      have hTb : ∀ b ∈ B, T ∩ b = {r b} := by
        intro b hb
        ext i
        simp only [hT, Finset.mem_inter, Finset.mem_union, Finset.mem_insert,
          Finset.mem_singleton, Finset.mem_image]
        constructor
        · rintro ⟨(rfl | rfl) | ⟨b', hb', rfl⟩, hib⟩
          · exact absurd rfl (blk_ne hS hb hib).1
          · exact absurd rfl (blk_ne hS hb hib).2
          · rw [blk_eq hS hb' hb (hr b' hb').2 hib]
        · rintro rfl
          exact ⟨Or.inr ⟨b, hb, rfl⟩, (hr b hb).2⟩
      have hTbk : Bk u v B T := by
        refine Or.inr (Or.inl ⟨Finset.subset_union_left, fun b hb => by rw [hTb b hb]; simp⟩)
      have h0 := (hbank T hTbk).2 (by simp [hT])
      have hfT : ¬ ∃ b ∈ B, Disjoint T b := by
        rintro ⟨b, hb, hd⟩
        have : r b ∈ T ∩ b := by rw [hTb b hb]; simp
        rw [Finset.mem_inter] at this
        exact Finset.disjoint_left.mp hd this.1 this.2
      refine eval_mono D hD _ _ (leB_of _ _ (hI _).1 (hI _).1 (fun i hi => ?_) (fun hh => ?_)) h0
      · rw [(hI _).2.1] at hi ⊢
        simp only [hT, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton,
          Finset.mem_image] at hi
        rcases hi with (rfl | rfl) | ⟨b, hb, rfl⟩
        · exact h.1
        · exact h.2
        · exact (hr b hb).1
      · exact absurd ((hI T).2.2.1 hh) hfT
  · simp only [h, iff_false]
    intro hev
    have hp : ∃ p ∈ ({u, v} : Finset (Fin n)), p ∉ X := by
      by_cases hu : u ∈ X
      · exact ⟨v, by simp, fun hv => h ⟨hu, hv⟩⟩
      · exact ⟨u, by simp, hu⟩
    obtain ⟨p, hpe, hpX⟩ := hp
    have hpu : p = u ∨ p = v := by simpa using hpe
    by_cases hf : ∃ b ∈ B, Disjoint X b
    · obtain ⟨b, hb, hd⟩ := hf
      set Y := Finset.univ.erase p \ b
      have hY := hbank Y (Or.inr (Or.inr ⟨p, hpe, Or.inr ⟨b, hb, rfl⟩⟩))
      have hpY : p ∉ Y := by simp [Y]
      have := eval_mono D hD (inp X) (inp Y) (leB_of _ _ (hI X).1 (hI Y).1 (fun i hi => ?_) (fun _ => ?_)) hev
      · have := hY.1 this
        rcases hpu with rfl | rfl
        · exact hpY this.1
        · exact hpY this.2
      · rw [(hI _).2.1] at hi ⊢
        simp only [Y, Finset.mem_sdiff, Finset.mem_erase, Finset.mem_univ, and_true]
        exact ⟨fun hh => hpX (hh ▸ hi), Finset.disjoint_left.mp hd hi⟩
      · exact (hI Y).2.2.2 ⟨b, hb, Finset.sdiff_disjoint⟩
    · set Y := Finset.univ.erase p
      have hY := hbank Y (Or.inr (Or.inr ⟨p, hpe, Or.inl rfl⟩))
      have hpY : p ∉ Y := by simp [Y]
      have := eval_mono D hD (inp X) (inp Y) (leB_of _ _ (hI X).1 (hI Y).1 (fun i hi => ?_) (fun hh => ?_)) hev
      · have := hY.1 this
        rcases hpu with rfl | rfl
        · exact hpY this.1
        · exact hpY this.2
      · rw [(hI _).2.1] at hi ⊢
        simp only [Y, Finset.mem_erase, Finset.mem_univ, and_true]
        exact fun hh => hpX (hh ▸ hi)
      · exact absurd ((hI X).2.2.1 hh) hf


theorem chain_ev {B : Finset (Finset (Fin n))} {inp : Finset (Fin n) → List Bool} (hI : Inp B inp)
    (z : ℕ) (hz : z ≤ n) (R : List (Bool × ℕ)) (hR : ∀ it ∈ R, it.2 ≤ n) (Y : Finset (Fin n)) :
    Circuit.eval ⟨cg (n+1) z R, co (n+1) z R⟩ (inp Y) = cv (fun i => (inp Y).getD i false) z R :=
  chain_eval _ _ _ (hI Y).1 (by omega) R (fun it h => by have := hR it h; omega)

theorem card_S {u v : Fin n} (huv : u ≠ v) : (Finset.univ \ {u, v} : Finset (Fin n)).card = n - 2 := by
  rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin,
    Finset.card_pair huv]

theorem mem_S {u v i : Fin n} : i ∈ (Finset.univ \ {u, v} : Finset (Fin n)) ↔ i ≠ u ∧ i ≠ v := by
  simp

theorem flip_e {u v : Fin n} {B : Finset (Finset (Fin n))} (hS : Setup u v B)
    {inp : Finset (Fin n) → List Bool} (hI : Inp B inp) :
    ∃ D : Circuit, PEqualNP.MetaComplexity.Monotone2 D ∧ D.size ≤ n - 1 ∧
      (∀ Y, Y ≠ {u, v} → Cor u v inp D Y) ∧ ¬ Cor u v inp D {u, v} := by
  obtain ⟨b, hb⟩ := hS.2.1
  obtain ⟨s0, hs0⟩ := hS.2.2.1 b hb
  have hs0S : s0 ∈ (Finset.univ \ {u, v} : Finset (Fin n)) := mem_S.2 (blk_ne hS hb hs0)
  set R : List (Bool × ℕ) := [(true, v.val), (true, u.val)] ++
    ((Finset.univ \ {u, v}).erase s0).toList.map (fun i : Fin n => (false, i.val)) with hR
  have hev : ∀ Y, Circuit.eval ⟨cg (n+1) s0.val R, co (n+1) s0.val R⟩ (inp Y) = true ↔
      (∃ i, i ∈ Y ∧ i ≠ u ∧ i ≠ v) ∧ u ∈ Y ∧ v ∈ Y := by
    intro Y
    rw [chain_ev hI _ (by omega) R (by
      intro it hit
      simp only [hR, List.cons_append, List.nil_append, List.mem_cons, List.mem_map] at hit
      rcases hit with rfl | rfl | ⟨i, _, rfl⟩ <;> simp <;> omega)]
    simp only [hR, List.cons_append, List.nil_append, cv, if_true, Bool.and_eq_true, cv_or, Finset.mem_toList,
      (hI Y).2.1, Finset.mem_erase, mem_S]
    constructor
    · rintro ⟨⟨h | ⟨i, ⟨_, hi⟩, h⟩, hu⟩, hv⟩
      · exact ⟨⟨s0, h, mem_S.1 hs0S⟩, hu, hv⟩
      · exact ⟨⟨i, h, hi⟩, hu, hv⟩
    · rintro ⟨⟨i, hiY, hi⟩, hu, hv⟩
      refine ⟨⟨?_, hu⟩, hv⟩
      by_cases h : i = s0
      · exact Or.inl (h ▸ hiY)
      · exact Or.inr ⟨i, ⟨h, hi⟩, hiY⟩
  refine ⟨⟨cg (n+1) s0.val R, co (n+1) s0.val R⟩, cg_mono _ _ _, ?_, ?_, ?_⟩
  · show (cg (n+1) s0.val R).length ≤ n - 1
    rw [cg_length, hR, List.length_append, List.length_map, Finset.length_toList,
      Finset.card_erase_of_mem hs0S, card_S hS.1]
    simp
    have := Finset.card_le_univ ({u, v, s0} : Finset (Fin n))
    rw [Finset.card_insert_of_notMem (by simp [hS.1, (blk_ne hS hb hs0).1.symm]),
      Finset.card_pair (blk_ne hS hb hs0).2.symm, Fintype.card_fin] at this
    omega
  · intro Y hY
    unfold Cor
    rw [hev]
    constructor
    · exact fun h => h.2
    · rintro ⟨hu, hv⟩
      refine ⟨?_, hu, hv⟩
      by_contra hno
      apply hY
      ext i
      simp only [Finset.mem_insert, Finset.mem_singleton]
      constructor
      · intro hi
        by_contra hh
        push_neg at hh
        exact hno ⟨i, hi, hh⟩
      · rintro (rfl | rfl)
        · exact hu
        · exact hv
  · unfold Cor
    rw [hev]
    simp


theorem allS {u v s0 : Fin n} (Y : Finset (Fin n)) (h1 : s0 ≠ u) (h2 : s0 ≠ v) :
    (s0 ∈ Y ∧ ∀ i : Fin n, i ≠ s0 ∧ i ≠ u ∧ i ≠ v → i ∈ Y) ↔ (∀ i, i ≠ u → i ≠ v → i ∈ Y) := by
  constructor
  · rintro ⟨h0, h⟩ i hu hv
    by_cases hi : i = s0
    · exact hi ▸ h0
    · exact h i ⟨hi, hu, hv⟩
  · intro h
    exact ⟨h s0 h1 h2, fun i hi => h i hi.2.1 hi.2.2⟩

theorem n_ge {u v : Fin n} {B : Finset (Finset (Fin n))} (hS : Setup u v B) : 3 ≤ n := by
  obtain ⟨b, hb⟩ := hS.2.1
  obtain ⟨s0, hs0⟩ := hS.2.2.1 b hb
  have := Finset.card_le_univ ({u, v, s0} : Finset (Fin n))
  rw [Finset.card_insert_of_notMem (by simp [hS.1, (blk_ne hS hb hs0).1.symm]),
    Finset.card_pair (blk_ne hS hb hs0).2.symm, Fintype.card_fin] at this
  omega

theorem flip_vp {u v : Fin n} {B : Finset (Finset (Fin n))} (hS : Setup u v B)
    {inp : Finset (Fin n) → List Bool} (hI : Inp B inp) (p q : Fin n)
    (hpq : (p = u ∧ q = v) ∨ (p = v ∧ q = u)) :
    ∃ D : Circuit, PEqualNP.MetaComplexity.Monotone2 D ∧ D.size ≤ n - 1 ∧
      (∀ Y, Y ≠ Finset.univ.erase p → Cor u v inp D Y) ∧ ¬ Cor u v inp D (Finset.univ.erase p) := by
  obtain ⟨b, hb⟩ := hS.2.1
  obtain ⟨s0, hs0⟩ := hS.2.2.1 b hb
  have hs0S : s0 ∈ (Finset.univ \ {u, v} : Finset (Fin n)) := mem_S.2 (blk_ne hS hb hs0)
  have hn := n_ge hS
  have huvpq : ∀ Y : Finset (Fin n), (u ∈ Y ∧ v ∈ Y ↔ p ∈ Y ∧ q ∈ Y) := by
    intro Y; rcases hpq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> tauto
  have hpq' : p ≠ q := by rcases hpq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> [exact hS.1; exact hS.1.symm]
  have hne : ∀ i : Fin n, i ≠ u → i ≠ v → i ≠ p ∧ i ≠ q := by
    intro i h1 h2; rcases hpq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> tauto
  have hne' : ∀ i : Fin n, i ≠ p → i ≠ q → i ≠ u ∧ i ≠ v := by
    intro i h1 h2; rcases hpq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> tauto
  set R : List (Bool × ℕ) := [(true, q.val), (false, p.val)] ++
    ((Finset.univ \ {u, v}).erase s0).toList.map (fun i : Fin n => (true, i.val)) with hR
  have hev : ∀ Y, Circuit.eval ⟨cg (n+1) s0.val R, co (n+1) s0.val R⟩ (inp Y) = true ↔
      ((∀ i, i ≠ u → i ≠ v → i ∈ Y) ∨ p ∈ Y) ∧ q ∈ Y := by
    intro Y
    rw [chain_ev hI _ (by omega) R (by
      intro it hit
      simp only [hR, List.cons_append, List.nil_append, List.mem_cons, List.mem_map] at hit
      rcases hit with rfl | rfl | ⟨i, _, rfl⟩ <;> simp <;> omega)]
    simp only [hR, List.cons_append, List.nil_append, cv, if_true, Bool.false_eq_true, if_false,
      Bool.and_eq_true, Bool.or_eq_true, cv_and, Finset.mem_toList, (hI Y).2.1, Finset.mem_erase,
      mem_S]
    rw [allS Y (mem_S.1 hs0S).1 (mem_S.1 hs0S).2]
  refine ⟨⟨cg (n+1) s0.val R, co (n+1) s0.val R⟩, cg_mono _ _ _, ?_, ?_, ?_⟩
  · show (cg (n+1) s0.val R).length ≤ n - 1
    rw [cg_length, hR, List.length_append, List.length_map, Finset.length_toList,
      Finset.card_erase_of_mem hs0S, card_S hS.1]
    simp
    omega
  · intro Y hY
    unfold Cor
    rw [hev, huvpq]
    constructor
    · rintro ⟨h | h, hq⟩
      · refine ⟨?_, hq⟩
        by_contra hp
        apply hY
        ext i
        simp only [Finset.mem_erase, Finset.mem_univ, and_true]
        constructor
        · rintro hi rfl; exact hp hi
        · intro hip
          by_cases hiq : i = q
          · exact hiq ▸ hq
          · exact h i (hne' i hip hiq).1 (hne' i hip hiq).2
      · exact ⟨h, hq⟩
    · rintro ⟨hp, hq⟩
      exact ⟨Or.inr hp, hq⟩
  · unfold Cor
    rw [hev, huvpq]
    intro h
    have := h.1 ⟨Or.inl (fun i hu hv => by
      simp only [Finset.mem_erase, Finset.mem_univ, and_true]; exact (hne i hu hv).1),
      by simp only [Finset.mem_erase, Finset.mem_univ, and_true]; exact Ne.symm hpq'⟩
    simp at this


theorem flip_vpb {u v : Fin n} {B : Finset (Finset (Fin n))} (hS : Setup u v B)
    {inp : Finset (Fin n) → List Bool} (hI : Inp B inp) (p q : Fin n)
    (hpq : (p = u ∧ q = v) ∨ (p = v ∧ q = u)) (b : Finset (Fin n)) (hb : b ∈ B) :
    ∃ D : Circuit, PEqualNP.MetaComplexity.Monotone2 D ∧ D.size ≤ n - 1 ∧
      (∀ Y, Y ≠ Finset.univ.erase p \ b → Cor u v inp D Y) ∧
        ¬ Cor u v inp D (Finset.univ.erase p \ b) := by
  have hn := n_ge hS
  have huvpq : ∀ Y : Finset (Fin n), (u ∈ Y ∧ v ∈ Y ↔ p ∈ Y ∧ q ∈ Y) := by
    intro Y; rcases hpq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> tauto
  have hpq' : p ≠ q := by rcases hpq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> [exact hS.1; exact hS.1.symm]
  have hne : ∀ i : Fin n, i ≠ u → i ≠ v → i ≠ p ∧ i ≠ q := by
    intro i h1 h2; rcases hpq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> tauto
  have hne' : ∀ i : Fin n, i ≠ p → i ≠ q → i ≠ u ∧ i ≠ v := by
    intro i h1 h2; rcases hpq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> tauto
  have hbS : b ⊆ Finset.univ \ {u, v} := fun i hi => mem_S.2 (blk_ne hS hb hi)
  set R : List (Bool × ℕ) := [(true, q.val), (false, p.val)] ++
    ((Finset.univ \ {u, v}) \ b).toList.map (fun i : Fin n => (true, i.val)) with hR
  have hev : ∀ Y, Circuit.eval ⟨cg (n+1) n R, co (n+1) n R⟩ (inp Y) = true ↔
      (((∃ b' ∈ B, Disjoint Y b') ∧ ∀ i, i ≠ u → i ≠ v → i ∉ b → i ∈ Y) ∨ p ∈ Y) ∧ q ∈ Y := by
    intro Y
    rw [chain_ev hI _ le_rfl R (by
      intro it hit
      simp only [hR, List.cons_append, List.nil_append, List.mem_cons, List.mem_map] at hit
      rcases hit with rfl | rfl | ⟨i, _, rfl⟩ <;> simp <;> omega)]
    simp only [hR, List.cons_append, List.nil_append, cv, if_true, Bool.false_eq_true, if_false,
      Bool.and_eq_true, Bool.or_eq_true, cv_and, Finset.mem_toList, (hI Y).2.1, (hI Y).2.2,
      Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton,
      not_or]
    constructor
    · rintro ⟨h | h, hq⟩
      · exact ⟨Or.inl ⟨h.1, fun i hu hv hb => h.2 i ⟨⟨hu, hv⟩, hb⟩⟩, hq⟩
      · exact ⟨Or.inr h, hq⟩
    · rintro ⟨h | h, hq⟩
      · exact ⟨Or.inl ⟨h.1, fun i hi => h.2 i hi.1.1 hi.1.2 hi.2⟩, hq⟩
      · exact ⟨Or.inr h, hq⟩
  have hX : ∀ Y : Finset (Fin n), (Y = Finset.univ.erase p \ b ↔
      ((∃ b' ∈ B, Disjoint Y b') ∧ (∀ i, i ≠ u → i ≠ v → i ∉ b → i ∈ Y)) ∧ p ∉ Y ∧ q ∈ Y) := by
    intro Y
    constructor
    · rintro rfl
      refine ⟨⟨⟨b, hb, Finset.sdiff_disjoint⟩, fun i hu hv hib => ?_⟩, by simp, ?_⟩
      · simp only [Finset.mem_sdiff, Finset.mem_erase, Finset.mem_univ, and_true]
        exact ⟨(hne i hu hv).1, hib⟩
      · simp only [Finset.mem_sdiff, Finset.mem_erase, Finset.mem_univ, and_true]
        refine ⟨Ne.symm hpq', fun hqb => ?_⟩
        have := blk_ne hS hb hqb
        rcases hpq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact this.2 rfl
        · exact this.1 rfl
    · rintro ⟨⟨⟨b', hb', hd⟩, h⟩, hp, hq⟩
      have hbb : b' = b := by
        by_contra hne2
        obtain ⟨j, hj⟩ := hS.2.2.1 b' hb'
        have hjb : j ∉ b := Finset.disjoint_left.mp (hS.2.2.2.1 b' hb' b hb hne2) hj
        exact Finset.disjoint_left.mp hd (h j (blk_ne hS hb' hj).1 (blk_ne hS hb' hj).2 hjb) hj
      subst hbb
      ext i
      simp only [Finset.mem_sdiff, Finset.mem_erase, Finset.mem_univ, and_true]
      constructor
      · intro hi
        exact ⟨fun h' => hp (h' ▸ hi), Finset.disjoint_left.mp hd hi⟩
      · rintro ⟨hip, hib⟩
        by_cases hiq : i = q
        · exact hiq ▸ hq
        · exact h i (hne' i hip hiq).1 (hne' i hip hiq).2 hib
  refine ⟨⟨cg (n+1) n R, co (n+1) n R⟩, cg_mono _ _ _, ?_, ?_, ?_⟩
  · show (cg (n+1) n R).length ≤ n - 1
    rw [cg_length, hR, List.length_append, List.length_map, Finset.length_toList,
      Finset.card_sdiff_of_subset hbS, card_S hS.1]
    have h1 := Finset.card_pos.2 (hS.2.2.1 b hb)
    have h2 := Finset.card_le_card hbS
    rw [card_S hS.1] at h2
    simp
    omega
  · intro Y hY
    unfold Cor
    rw [hev, huvpq]
    constructor
    · rintro ⟨h | h, hq⟩
      · refine ⟨?_, hq⟩
        by_contra hp
        exact hY ((hX Y).2 ⟨h, hp, hq⟩)
      · exact ⟨h, hq⟩
    · rintro ⟨hp, hq⟩
      exact ⟨Or.inr hp, hq⟩
  · unfold Cor
    rw [hev, huvpq]
    intro h
    obtain ⟨h1, h2, h3⟩ := (hX _).1 rfl
    exact h2 (h.1 ⟨Or.inl h1, h3⟩).1

theorem flip_T {u v : Fin n} {B : Finset (Finset (Fin n))} (hS : Setup u v B)
    {inp : Finset (Fin n) → List Bool} (hI : Inp B inp) (T : Finset (Fin n))
    (hT1 : {u, v} ⊆ T) (hT2 : ∀ b ∈ B, (T ∩ b).card = 1) :
    ∃ D : Circuit, PEqualNP.MetaComplexity.Monotone2 D ∧ D.size ≤ n - 1 ∧
      (∀ Y, Y ≠ T → Cor u v inp D Y) ∧ ¬ Cor u v inp D T := by
  have hn := n_ge hS
  have huT : u ∈ T := hT1 (by simp)
  have hvT : v ∈ T := hT1 (by simp)
  set R : List (Bool × ℕ) := [(true, v.val), (true, u.val)] ++
    (Finset.univ \ T).toList.map (fun i : Fin n => (false, i.val)) with hR
  have hev : ∀ Y, Circuit.eval ⟨cg (n+1) n R, co (n+1) n R⟩ (inp Y) = true ↔
      ((∃ b' ∈ B, Disjoint Y b') ∨ ∃ i, i ∉ T ∧ i ∈ Y) ∧ u ∈ Y ∧ v ∈ Y := by
    intro Y
    rw [chain_ev hI _ le_rfl R (by
      intro it hit
      simp only [hR, List.cons_append, List.nil_append, List.mem_cons, List.mem_map] at hit
      rcases hit with rfl | rfl | ⟨i, _, rfl⟩ <;> simp <;> omega)]
    simp only [hR, List.cons_append, List.nil_append, cv, if_true,
      Bool.and_eq_true, cv_or, Finset.mem_toList, (hI Y).2.1, (hI Y).2.2,
      Finset.mem_sdiff, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨⟨h, hu⟩, hv⟩
      exact ⟨h.imp id (fun ⟨i, h1, h2⟩ => ⟨i, h1, h2⟩), hu, hv⟩
    · rintro ⟨h, hu, hv⟩
      exact ⟨⟨h.imp id (fun ⟨i, h1, h2⟩ => ⟨i, h1, h2⟩), hu⟩, hv⟩
  have hfT : ¬ ∃ b' ∈ B, Disjoint T b' := by
    rintro ⟨b, hb, hd⟩
    have := hT2 b hb
    rw [Finset.disjoint_iff_inter_eq_empty.mp hd] at this
    simp at this
  refine ⟨⟨cg (n+1) n R, co (n+1) n R⟩, cg_mono _ _ _, ?_, ?_, ?_⟩
  · show (cg (n+1) n R).length ≤ n - 1
    rw [cg_length, hR, List.length_append, List.length_map, Finset.length_toList,
      Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin]
    obtain ⟨b, hb⟩ := hS.2.1
    obtain ⟨r, hr⟩ := Finset.card_pos.1 (by rw [hT2 b hb]; omega : 0 < (T ∩ b).card)
    rw [Finset.mem_inter] at hr
    have h3 : ({u, v, r} : Finset (Fin n)) ⊆ T := by
      intro i hi
      simp only [Finset.mem_insert, Finset.mem_singleton] at hi
      rcases hi with rfl | rfl | rfl
      · exact huT
      · exact hvT
      · exact hr.1
    have h4 := Finset.card_le_card h3
    rw [Finset.card_insert_of_notMem (by simp [hS.1, (blk_ne hS hb hr.2).1.symm]),
      Finset.card_pair (blk_ne hS hb hr.2).2.symm] at h4
    have h5 := Finset.card_le_univ T
    rw [Fintype.card_fin] at h5
    simp
    omega
  · intro Y hY
    unfold Cor
    rw [hev]
    constructor
    · exact fun h => h.2
    · rintro ⟨hu, hv⟩
      refine ⟨?_, hu, hv⟩
      by_contra hno
      simp only [not_or, not_exists, not_and, not_not] at hno
      obtain ⟨hf, hsub⟩ := hno
      apply hY
      apply Finset.Subset.antisymm
      · intro i hi
        by_contra hiT
        exact hsub i hiT hi
      · intro i hi
        by_cases he : i = u ∨ i = v
        · rcases he with rfl | rfl
          · exact hu
          · exact hv
        · push_neg at he
          obtain ⟨b, hb, hib⟩ := (mem_cov hS i).2 he
          obtain ⟨y, hyY, hyb⟩ := Finset.not_disjoint_iff.mp (hf b hb)
          have hyT : y ∈ T := by
            by_contra hyT; exact hsub y hyT hyY
          have : i = y := Finset.card_le_one.1 (le_of_eq (hT2 b hb)) i
            (Finset.mem_inter.2 ⟨hi, hib⟩) y (Finset.mem_inter.2 ⟨hyT, hyb⟩)
          exact this ▸ hyY
  · unfold Cor
    rw [hev]
    intro h
    have := h.2 ⟨huT, hvT⟩
    rcases this.1 with h1 | ⟨i, h1, h2⟩
    · exact hfT h1
    · exact h1 h2


def mk (X : Finset (Fin n)) (c : Bool) : List Bool :=
  List.ofFn (fun i : Fin n => decide (i ∈ X)) ++ [c]

theorem mk_len (X : Finset (Fin n)) (c : Bool) : (mk X c).length = n + 1 := by simp [mk]

theorem mk_getD (X : Finset (Fin n)) (c : Bool) (j : ℕ) :
    (mk X c).getD j false = if h : j < n then decide (⟨j, h⟩ ∈ X) else if j = n then c else false := by
  unfold mk
  split_ifs with h1 h2
  · rw [List.getD_append _ _ _ _ (by simpa using h1)]
    simp [List.getD_eq_getElem?_getD, h1]
  · subst h2; simp
  · rw [List.getD_eq_default]; simp; omega

theorem mk_fin (X : Finset (Fin n)) (c : Bool) (i : Fin n) :
    (mk X c).getD i false = true ↔ i ∈ X := by
  rw [mk_getD, dif_pos i.2]; simp

theorem mk_flag (X : Finset (Fin n)) (c : Bool) : (mk X c).getD n false = c := by
  rw [mk_getD, dif_neg (lt_irrefl n), if_pos rfl]

theorem sens (D : Circuit) (x y : List Bool) (N : ℕ) (hx : x.length = N) (hy : y.length = N)
    (i : ℕ) (hdiff : ∀ j < N, j ≠ i → x.getD j false = y.getD j false)
    (hne : D.eval x ≠ D.eval y) (ho : D.output < N + D.gates.length) :
    Relation.ReflTransGen (rd D.gates N) i D.output := by
  by_contra hi
  apply hne
  have := agree D.gates x y N hx hy D.output (fun j hj hr => hdiff j hj (fun h => hi (h ▸ hr)))
    D.output ho Relation.ReflTransGen.refl
  simpa [Circuit.eval, wires_eq] using this

theorem lower {u v : Fin n} {B : Finset (Finset (Fin n))} (hS : Setup u v B)
    {inp : Finset (Fin n) → List Bool} (hI : Inp B inp) (D : Circuit)
    (hD : PEqualNP.MetaComplexity.Monotone2 D) (hok : ∀ Y, Y ≠ {u, v} → Cor u v inp D Y)
    (hbad : ¬ Cor u v inp D {u, v}) : n - 1 ≤ D.size := by
  classical
  have hn := n_ge hS
  have he : D.eval (inp {u, v}) ≠ true := by
    intro h; apply hbad; unfold Cor; simp [h]
  have hfe : ∃ b ∈ B, Disjoint ({u, v} : Finset (Fin n)) b := by
    obtain ⟨b, hb⟩ := hS.2.1
    refine ⟨b, hb, Finset.disjoint_left.2 fun i hi hib => ?_⟩
    have := blk_ne hS hb hib
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi
    rcases hi with rfl | rfl
    · exact this.1 rfl
    · exact this.2 rfl
  have hfU : ∀ X : Finset (Fin n), (∀ b ∈ B, ∀ i ∈ b, i ∈ X) → ¬ ∃ b ∈ B, Disjoint X b := by
    rintro X hX ⟨b, hb, hd⟩
    obtain ⟨i, hi⟩ := hS.2.2.1 b hb
    exact Finset.disjoint_left.mp hd (hX b hb i hi) hi
  have hcard : ({u, v} : Finset (Fin n)).card = 2 := Finset.card_pair hS.1
  have hUne : (Finset.univ : Finset (Fin n)) ≠ {u, v} := by
    intro h; have := Finset.card_univ (α := Fin n); rw [h, hcard, Fintype.card_fin] at this; omega
  have hV : D.eval (inp Finset.univ) = true := ((hok _ hUne).2 (by simp))
  have ho : D.output < (n + 1) + D.gates.length := by
    by_contra h
    rw [Circuit.eval, wires_eq, List.getD_eq_default _ _ (by rw [len_foldl, (hI _).1]; omega)] at hV
    exact absurd hV (by simp)
  have hall : ∀ i : Fin n, Relation.ReflTransGen (rd D.gates (n+1)) i D.output := by
    intro i
    by_cases hie : i = u ∨ i = v
    · have hEr : (Finset.univ.erase i) ≠ {u, v} := by
        intro h
        have : i ∈ ({u, v} : Finset (Fin n)) := by rcases hie with rfl | rfl <;> simp
        rw [← h] at this; simp at this
      refine sens D (mk (Finset.univ.erase i) false) (mk Finset.univ false) (n+1) (mk_len _ _)
        (mk_len _ _) i (fun j hj hji => ?_) ?_ ho
      · rw [mk_getD, mk_getD]
        split_ifs with h1 <;> simp
        intro h; apply hji; have := congrArg Fin.val h; simp at this; omega
      · have h1 : D.eval (mk Finset.univ false) = true :=
          eval_mono D hD _ _ (leB_of _ _ (hI _).1 (mk_len _ _) (fun j _ => by rw [mk_fin]; simp)
            (fun h => absurd ((hI _).2.2.1 h) (hfU _ (fun _ _ _ _ => Finset.mem_univ _)))) hV
        have h0 : D.eval (mk (Finset.univ.erase i) false) ≠ true := by
          intro h
          have := eval_mono D hD _ _ (leB_of _ _ (mk_len _ _) (hI (Finset.univ.erase i)).1
            (fun j hj => by rw [mk_fin] at hj; rw [(hI _).2.1]; exact hj)
            (fun h => by rw [mk_flag] at h; exact absurd h (by simp))) h
          have := ((hok _ hEr).1 this)
          rcases hie with rfl | rfl
          · simp at this
          · simp at this
        rw [h1]; simpa using h0
    · push_neg at hie
      have hins : insert i ({u, v} : Finset (Fin n)) ≠ {u, v} := by
        intro h
        have : i ∈ ({u, v} : Finset (Fin n)) := by rw [← h]; simp
        simp at this; tauto
      refine sens D (mk {u, v} true) (mk (insert i {u, v}) true) (n+1) (mk_len _ _)
        (mk_len _ _) i (fun j hj hji => ?_) ?_ ho
      · rw [mk_getD, mk_getD]
        split_ifs with h1 h2
        · simp only [Finset.mem_insert]
          have : (⟨j, h1⟩ : Fin n) ≠ i := fun h => by
            apply hji; have := congrArg Fin.val h; simp at this; omega
          simp [this]
        · rfl
        · rfl
      · have h1 : D.eval (mk (insert i {u, v}) true) = true :=
          eval_mono D hD _ _ (leB_of _ _ (hI _).1 (mk_len _ _)
            (fun j hj => by rw [mk_fin]; rw [(hI _).2.1] at hj; exact hj)
            (fun _ => by rw [mk_flag])) ((hok _ hins).2 (by simp))
        have h0 : D.eval (mk {u, v} true) ≠ true := by
          intro h
          exact he (eval_mono D hD _ _ (leB_of _ _ (mk_len _ _) (hI _).1
            (fun j hj => by rw [mk_fin] at hj; rw [(hI _).2.1]; exact hj)
            (fun _ => (hI _).2.2.2 hfe)) h)
        rw [h1]; simpa using h0
  have hsub : Finset.range n ⊆ (Finset.range (n+1)).filter
      (fun i => Relation.ReflTransGen (rd D.gates (n+1)) i D.output) := by
    intro i hi
    rw [Finset.mem_range] at hi
    exact Finset.mem_filter.2 ⟨Finset.mem_range.2 (by omega), hall ⟨i, hi⟩⟩
  have hc := cone_count D.gates (n+1) (fun g hg => (hD g hg).2) D.output ho (fun _ => Classical.propDecidable _)
  have := (Finset.card_le_card hsub).trans (le_of_eq_of_le (by congr) hc)
  rw [Finset.card_range] at this
  show n - 1 ≤ D.gates.length
  omega


def phi (u v : Fin n) (B : Finset (Finset (Fin n))) (f : ∀ b ∈ B, Fin n) : Finset (Fin n) :=
  {u, v} ∪ B.attach.image (fun b => f b.1 b.2)

theorem phi_inter {u v : Fin n} {B : Finset (Finset (Fin n))} (hS : Setup u v B)
    (f : ∀ b ∈ B, Fin n) (hf : ∀ b hb, f b hb ∈ b) (b : Finset (Fin n)) (hb : b ∈ B) :
    phi u v B f ∩ b = {f b hb} := by
  ext i
  simp only [phi, Finset.mem_inter, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton,
    Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists]
  constructor
  · rintro ⟨(rfl | rfl) | ⟨b', hb', rfl⟩, hib⟩
    · exact absurd rfl (blk_ne hS hb hib).1
    · exact absurd rfl (blk_ne hS hb hib).2
    · have := blk_eq hS hb' hb (hf b' hb') hib
      subst this; rfl
  · rintro rfl
    exact ⟨Or.inr ⟨b, hb, rfl⟩, hf b hb⟩

theorem trans_card {u v : Fin n} {B : Finset (Finset (Fin n))} (hS : Setup u v B) :
    ((Finset.univ : Finset (Finset (Fin n))).filter
      (fun X => {u, v} ⊆ X ∧ ∀ b ∈ B, (X ∩ b).card = 1)).card = B.prod (fun b => b.card) := by
  rw [← Finset.card_pi]
  symm
  apply Finset.card_bij (fun f _ => phi u v B f)
  · intro f hf
    rw [Finset.mem_pi] at hf
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨Finset.subset_union_left, fun b hb => ?_⟩
    rw [phi_inter hS f hf b hb]; simp
  · intro f hf g hg hfg
    rw [Finset.mem_pi] at hf hg
    funext b hb
    have := phi_inter hS g hg b hb
    rw [← hfg, phi_inter hS f hf b hb] at this
    simpa using this
  · intro X hX
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hX
    have h1 : ∀ b ∈ B, ∃ a, X ∩ b = {a} := fun b hb => Finset.card_eq_one.1 (hX.2 b hb)
    let f : ∀ b ∈ B, Fin n := fun b hb => (h1 b hb).choose
    have hf : ∀ b hb, X ∩ b = {f b hb} := fun b hb => (h1 b hb).choose_spec
    have hf' : ∀ b hb, f b hb ∈ b ∧ f b hb ∈ X := by
      intro b hb
      have : f b hb ∈ X ∩ b := by rw [hf b hb]; simp
      rw [Finset.mem_inter] at this
      exact ⟨this.2, this.1⟩
    refine ⟨f, Finset.mem_pi.2 (fun b hb => (hf' b hb).1), ?_⟩
    apply Finset.Subset.antisymm
    · intro i hi
      simp only [phi, Finset.mem_union, Finset.mem_image, Finset.mem_attach, true_and,
        Subtype.exists] at hi
      rcases hi with hi | ⟨b, hb, rfl⟩
      · exact hX.1 hi
      · exact (hf' b hb).2
    · intro i hi
      by_cases he : i = u ∨ i = v
      · simp only [phi, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
        exact Or.inl he
      · simp only [not_or] at he
        obtain ⟨b, hb, hib⟩ := (mem_cov hS i).2 he
        have : i ∈ X ∩ b := Finset.mem_inter.2 ⟨hi, hib⟩
        rw [hf b hb, Finset.mem_singleton] at this
        simp only [phi, Finset.mem_union, Finset.mem_image, Finset.mem_attach, true_and,
          Subtype.exists]
        exact Or.inr ⟨b, hb, this.symm⟩


theorem bank_card {u v : Fin n} {B : Finset (Finset (Fin n))} (hS : Setup u v B)
    (bank : Finset (Finset (Fin n))) (hbank : ∀ X, X ∈ bank ↔ Bk u v B X) :
    bank.card = B.prod (fun b => b.card) + 2 * B.card + 3 := by
  set A2 := (Finset.univ : Finset (Finset (Fin n))).filter
      (fun X => {u, v} ⊆ X ∧ ∀ b ∈ B, (X ∩ b).card = 1) with hA2
  set A4 := ((({u, v} : Finset (Fin n)) ×ˢ B)).image
      (fun pb => Finset.univ.erase pb.1 \ pb.2) with hA4
  have hpb : ∀ p ∈ ({u, v} : Finset (Fin n)), ∀ b ∈ B, p ∉ b := by
    intro p hp b hb hpb
    have := blk_ne hS hb hpb
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl
    · exact this.1 rfl
    · exact this.2 rfl
  have heq : bank = ({{u, v}} ∪ A2) ∪ ({Finset.univ.erase u, Finset.univ.erase v} ∪ A4) := by
    ext X
    rw [hbank]
    simp only [Bk, hA2, hA4, Finset.mem_union, Finset.mem_singleton, Finset.mem_filter,
      Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_image, Finset.mem_product,
      Prod.exists, exists_eq_or_imp, exists_eq_left]
    constructor
    · rintro (h | h | (h | ⟨b, hb, h⟩) | (h | ⟨b, hb, h⟩))
      · exact Or.inl (Or.inl h)
      · exact Or.inl (Or.inr h)
      · exact Or.inr (Or.inl (Or.inl h))
      · exact Or.inr (Or.inr ⟨u, b, ⟨Or.inl rfl, hb⟩, h.symm⟩)
      · exact Or.inr (Or.inl (Or.inr h))
      · exact Or.inr (Or.inr ⟨v, b, ⟨Or.inr rfl, hb⟩, h.symm⟩)
    · rintro ((h | h) | (h | h) | ⟨p, b, ⟨hp | hp, hb⟩, h⟩)
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (Or.inl (Or.inl h)))
      · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
      · subst hp; exact Or.inr (Or.inr (Or.inl (Or.inr ⟨b, hb, h.symm⟩)))
      · subst hp; exact Or.inr (Or.inr (Or.inr (Or.inr ⟨b, hb, h.symm⟩)))
  have hL : ∀ X ∈ ({{u, v}} ∪ A2 : Finset (Finset (Fin n))), u ∈ X ∧ v ∈ X := by
    intro X hX
    simp only [hA2, Finset.mem_union, Finset.mem_singleton, Finset.mem_filter, Finset.mem_univ,
      true_and] at hX
    rcases hX with rfl | ⟨h, _⟩
    · simp
    · exact ⟨h (by simp), h (by simp)⟩
  have hR : ∀ X ∈ ({Finset.univ.erase u, Finset.univ.erase v} ∪ A4 : Finset (Finset (Fin n))),
      ¬ (u ∈ X ∧ v ∈ X) := by
    intro X hX
    simp only [hA4, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, Finset.mem_image,
      Finset.mem_product, Prod.exists] at hX
    rcases hX with (rfl | rfl) | ⟨p, b, ⟨hp, hb⟩, rfl⟩
    · simp
    · simp
    · rcases hp with rfl | rfl <;> simp
  have hd1 : Disjoint ({{u, v}} ∪ A2 : Finset (Finset (Fin n)))
      ({Finset.univ.erase u, Finset.univ.erase v} ∪ A4) :=
    Finset.disjoint_left.2 fun X h1 h2 => hR X h2 (hL X h1)
  have hd2 : Disjoint ({{u, v}} : Finset (Finset (Fin n))) A2 := by
    rw [Finset.disjoint_singleton_left]
    intro h
    simp only [hA2, Finset.mem_filter, Finset.mem_univ, true_and] at h
    obtain ⟨b, hb⟩ := hS.2.1
    have := h.2 b hb
    rw [Finset.card_eq_one] at this
    obtain ⟨a, ha⟩ := this
    have : a ∈ ({u, v} : Finset (Fin n)) ∩ b := by rw [ha]; simp
    rw [Finset.mem_inter] at this
    exact hpb a this.1 b hb this.2
  have hne : (Finset.univ.erase u : Finset (Fin n)) ≠ Finset.univ.erase v := by
    intro h
    have : v ∈ (Finset.univ.erase u : Finset (Fin n)) := by simp [Ne.symm hS.1]
    rw [h] at this; simp at this
  have hd3 : Disjoint ({Finset.univ.erase u, Finset.univ.erase v} : Finset (Finset (Fin n))) A4 := by
    rw [Finset.disjoint_left]
    intro X hX hX4
    simp only [hA4, Finset.mem_image, Finset.mem_product, Prod.exists] at hX4
    obtain ⟨p, b, ⟨hp, hb⟩, hXe⟩ := hX4
    obtain ⟨i, hi⟩ := hS.2.2.1 b hb
    have hi1 : i ∉ X := by rw [← hXe]; simp [hi]
    have hi2 : i ∈ X := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hX
      rcases hX with rfl | rfl
      · simp [(blk_ne hS hb hi).1]
      · simp [(blk_ne hS hb hi).2]
    exact hi1 hi2
  have hc4 : A4.card = 2 * B.card := by
    rw [hA4, Finset.card_image_of_injOn, Finset.card_product, Finset.card_pair hS.1]
    rintro ⟨p, b⟩ h1 ⟨p', b'⟩ h2 h
    simp only [Finset.coe_product, Set.mem_prod, Finset.mem_coe] at h1 h2
    simp only at h
    have hpp : p = p' := by
      by_contra hne'
      have : p ∈ Finset.univ.erase p' \ b' := by
        simp [hne', hpb p h1.1 b' h2.2]
      rw [← h] at this; simp at this
    subst hpp
    have hbb : ∀ i, i ∈ b → i ∈ b' := by
      intro i hi
      by_contra hib
      have : i ∈ Finset.univ.erase p \ b' := by
        simp only [Finset.mem_sdiff, Finset.mem_erase, Finset.mem_univ, and_true]
        exact ⟨fun h' => hpb p h1.1 b h1.2 (h' ▸ hi), hib⟩
      rw [← h] at this; simp [hi] at this
    have hbb' : ∀ i, i ∈ b' → i ∈ b := by
      intro i hi
      by_contra hib
      have : i ∈ Finset.univ.erase p \ b := by
        simp only [Finset.mem_sdiff, Finset.mem_erase, Finset.mem_univ, and_true]
        exact ⟨fun h' => hpb p h2.1 b' h2.2 (h' ▸ hi), hib⟩
      rw [h] at this; simp [hi] at this
    rw [Finset.Subset.antisymm hbb hbb']
  rw [heq, Finset.card_union_of_disjoint hd1, Finset.card_union_of_disjoint hd2,
    Finset.card_union_of_disjoint hd3, hc4, Finset.card_pair hne, Finset.card_singleton, hA2,
    trans_card hS]
  ring


theorem flip_all {u v : Fin n} {B : Finset (Finset (Fin n))} (hS : Setup u v B)
    {inp : Finset (Fin n) → List Bool} (hI : Inp B inp) (X : Finset (Fin n)) (hX : Bk u v B X) :
    ∃ D : Circuit, PEqualNP.MetaComplexity.Monotone2 D ∧ D.size ≤ n - 1 ∧
      (∀ Y, Y ≠ X → Cor u v inp D Y) ∧ ¬ Cor u v inp D X := by
  rcases hX with rfl | ⟨h1, h2⟩ | ⟨p, hp, h⟩
  · exact flip_e hS hI
  · exact flip_T hS hI X h1 h2
  · have hpq : ∃ q, (p = u ∧ q = v) ∨ (p = v ∧ q = u) := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl
      · exact ⟨v, Or.inl ⟨rfl, rfl⟩⟩
      · exact ⟨u, Or.inr ⟨rfl, rfl⟩⟩
    obtain ⟨q, hpq⟩ := hpq
    rcases h with rfl | ⟨b, hb, rfl⟩
    · exact flip_vp hS hI p q hpq
    · exact flip_vpb hS hI p q hpq b hb

theorem bool_iff (a : Bool) (P : Prop) [Decidable P] : a = decide P ↔ (a = true ↔ P) := by
  cases a <;> simp

end core

end PEqualNP.Outside.L_meta_72473

open PEqualNP.Outside.L_meta_72473

theorem PEqualNP.Outside.L_meta_72473 :
letI : ∀ P : Prop, Decidable P := Classical.propDecidable
∀ n : Nat,
  let I := Fin n
  let W := Finset I
  let V := (Finset.univ : W)
  ∀ (u v : I) (B : Finset W), u ≠ v → B.Nonempty →
    (∀ b ∈ B, b.Nonempty) → (∀ a ∈ B, ∀ b ∈ B, a ≠ b → Disjoint a b) →
    let e : W := {u,v}
    B.biUnion id = V \ e →
    let label := fun X : W => decide (e ⊆ X)
    let H := fun X : W => decide (∀ b ∈ B, ¬ Disjoint X b)
    let raw := fun X : W => List.ofFn (fun i : I => decide (i ∈ X))
    let read := fun (D : PEqualNP.CircuitLowerBounds.Circuit) (X : W) =>
      D.eval (raw X ++ [!(H X)])
    let bank := (Finset.univ : Finset W).filter (fun X =>
      X = e ∨ (e ⊆ X ∧ ∀ b ∈ B, (X ∩ b).card = 1) ∨
      ∃ p ∈ e, X = V.erase p ∨ ∃ b ∈ B, X = V.erase p \ b)
    bank.card = (B.prod (fun b => b.card)) + 2*B.card + 3 ∧
    ∀ budget : Nat,
      ((∀ Q : Finset W,
        ((∀ D : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.Monotone2 D →
          D.size ≤ budget → (∀ X ∈ Q, read D X = label X) →
          ∀ X : W, read D X = label X) ↔ bank ⊆ Q)) ↔ n-1 ≤ budget) := by
  intro n I W V u v B huv hB hbne hdisj e hcov label H raw read bank
  letI : DecidableEq (Fin n) := fun a b => Classical.propDecidable (a = b)
  have hS : Setup u v B := ⟨huv, hB, hbne, hdisj, hcov⟩
  have hraw : ∀ X, raw X ++ [!(H X)] = mk X (!(H X)) := by
    intro X
    simp only [raw, mk]
    congr 2
    funext i
    exact decide_eq_decide.2 Iff.rfl
  have hI : Inp B (fun X => raw X ++ [!(H X)]) := by
    intro X
    simp only
    rw [hraw]
    refine ⟨mk_len _ _, mk_fin _ _, ?_⟩
    rw [mk_flag]
    simp only [H, Bool.not_eq_true', decide_eq_false_iff_not, not_forall, not_not, exists_prop]
    exact Iff.rfl
  have hread : ∀ D X, read D X = label X ↔ Cor u v (fun X => raw X ++ [!(H X)]) D X := by
    intro D X
    simp only [read, label]
    rw [bool_iff]
    unfold Cor
    rw [Finset.insert_subset_iff, Finset.singleton_subset_iff]
  have hbk : ∀ X, X ∈ bank ↔ Bk u v B X := by
    intro X
    simp only [bank, Finset.mem_filter, Finset.mem_univ, true_and]
    exact Iff.rfl
  refine ⟨bank_card hS bank hbk, fun budget => ?_⟩
  constructor
  · intro hall
    by_contra hlt
    have hQ := (hall (Finset.univ.erase e)).1 (by
      intro D hD hsz hcor X
      by_contra hX
      by_cases hXe : X = e
      · subst hXe
        have := lower hS hI D hD (fun Y hY => (hread D Y).1 (hcor Y (by
          simp only [Finset.mem_erase, Finset.mem_univ, and_true]; exact hY)))
          (fun h => hX ((hread D _).2 h))
        omega
      · exact hX (hcor X (by simp [hXe])))
    have he : e ∈ bank := (hbk e).2 (Or.inl rfl)
    have := hQ he
    simp at this
  · intro hle Q
    constructor
    · intro hcert X hXb
      by_contra hXQ
      obtain ⟨D, hD, hsz, hok, hbad⟩ := flip_all hS hI X ((hbk X).1 hXb)
      exact hbad ((hread D X).1 (hcert D hD (by omega)
        (fun Y hY => (hread D Y).2 (hok Y (fun h => hXQ (h ▸ hY)))) X))
    · intro hsub D hD _ hcor X
      exact (hread D X).2 (suff hS hI D hD
        (fun Y hY => (hread D Y).1 (hcor Y (hsub ((hbk Y).2 hY)))) X)
