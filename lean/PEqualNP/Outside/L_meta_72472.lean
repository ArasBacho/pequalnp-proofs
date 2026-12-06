import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_72472
open PEqualNP.CircuitLowerBounds

def step (w : List Bool) (g : Gate) : List Bool :=
  w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]

lemma wires_eq (C : Circuit) (x : List Bool) : C.wires x = C.gates.foldl step x := rfl

lemma foldl_step_length (gs : List Gate) (w : List Bool) :
    (gs.foldl step w).length = w.length + gs.length := by
  induction gs generalizing w with
  | nil => simp
  | cons g gs ih => simp only [List.foldl, ih, step, List.length_append, List.length_cons,
      List.length_nil]; omega

lemma foldl_step_append (gs hs : List Gate) (w : List Bool) :
    (gs ++ hs).foldl step w = hs.foldl step (gs.foldl step w) := List.foldl_append

lemma foldl_step_prefix (gs : List Gate) (w : List Bool) : ∃ t, gs.foldl step w = w ++ t := by
  induction gs generalizing w with
  | nil => exact ⟨[], by simp⟩
  | cons g gs ih =>
    obtain ⟨t, ht⟩ := ih (step w g)
    exact ⟨[g.op.eval (g.inputs.map fun i => w.getD i false)] ++ t, by
      rw [List.foldl_cons, ht, step, List.append_assoc]⟩

lemma getD_prefix (gs : List Gate) (w : List Bool) (i : ℕ) (hi : i < w.length) :
    (gs.foldl step w).getD i false = w.getD i false := by
  obtain ⟨t, ht⟩ := foldl_step_prefix gs w
  rw [ht, List.getD_append _ _ _ _ hi]

lemma getD_oob (w : List Bool) (i : ℕ) (hi : w.length ≤ i) : w.getD i false = false := by
  grind

def fsh (n i : ℕ) : ℕ := if i < n then i else i + 1
def liftG (n : ℕ) (g : Gate) : Gate := ⟨g.op, g.inputs.map (fsh n)⟩
def liftC (n : ℕ) (C : Circuit) : Circuit := ⟨C.gates.map (liftG n), fsh n C.output⟩
def ins (n : ℕ) (b : Bool) (w : List Bool) : List Bool := w.take n ++ [b] ++ w.drop n

lemma ins_getD (n : ℕ) (b : Bool) (w : List Bool) (i : ℕ) (hw : n ≤ w.length) :
    (ins n b w).getD (fsh n i) false = w.getD i false := by
  unfold ins fsh
  split_ifs with h
  · rw [List.append_assoc, List.getD_append _ _ _ _ (by simp; omega)]
    simp only [List.getD_eq_getElem?_getD, List.getElem?_take]
    simp [h]
  · rw [List.getD_append_right _ _ _ _ (by simp; omega)]
    simp only [List.length_append, List.length_take, List.length_cons, List.length_nil]
    rw [show i + 1 - (min n w.length + (0 + 1)) = i - n by omega]
    simp only [List.getD_eq_getElem?_getD, List.getElem?_drop]
    rw [show n + (i - n) = i by omega]

lemma ins_snoc (n : ℕ) (b : Bool) (w : List Bool) (v : Bool) (hw : n ≤ w.length) :
    ins n b (w ++ [v]) = ins n b w ++ [v] := by
  unfold ins
  rw [List.take_append_of_le_length hw, List.drop_append_of_le_length hw]
  simp

lemma foldl_lift (n : ℕ) (b : Bool) (gs : List Gate) (w : List Bool) (hw : n ≤ w.length) :
    (gs.map (liftG n)).foldl step (ins n b w) = ins n b (gs.foldl step w) := by
  induction gs generalizing w with
  | nil => rfl
  | cons g gs ih =>
    simp only [List.map_cons, List.foldl_cons]
    have : step (ins n b w) (liftG n g) = ins n b (step w g) := by
      unfold step liftG
      rw [ins_snoc _ _ _ _ hw]
      simp only [List.map_map]
      congr 3
      apply List.map_congr_left
      intro i _
      exact ins_getD n b w i hw
    rw [this]
    apply ih
    simp [step]; omega

lemma ins_self (x : List Bool) (b : Bool) : ins x.length b x = x ++ [b] := by
  simp [ins]

lemma wires_lift (C : Circuit) (x : List Bool) (b : Bool) :
    (liftC x.length C).gates.foldl step (x ++ [b]) = ins x.length b (C.gates.foldl step x) := by
  rw [← ins_self x b]
  exact foldl_lift _ _ _ _ le_rfl

lemma eval_lift (C : Circuit) (x : List Bool) (b : Bool) :
    (liftC x.length C).eval (x ++ [b]) = C.eval x := by
  unfold Circuit.eval
  rw [wires_eq, wires_eq, wires_lift]
  show (ins x.length b _).getD (fsh x.length C.output) false = _
  rw [ins_getD]
  rw [foldl_step_length]; omega

def LeW (u v : List Bool) : Prop :=
  u.length = v.length ∧ ∀ i, u.getD i false = true → v.getD i false = true

def IsMono (g : Gate) : Prop := g.op = GateOp.and ∨ g.op = GateOp.or

lemma step_mono (g : Gate) (hg : IsMono g) (u v : List Bool) (h : LeW u v) :
    LeW (step u g) (step v g) := by
  obtain ⟨hl, hv⟩ := h
  have key : g.op.eval (g.inputs.map fun i => u.getD i false) = true →
      g.op.eval (g.inputs.map fun i => v.getD i false) = true := by
    rcases hg with hg | hg <;> rw [hg] <;> simp only [GateOp.eval, List.all_eq_true,
      List.any_eq_true, List.mem_map, id] <;> intro H
    · rintro _ ⟨i, hi, rfl⟩
      exact hv i (H _ ⟨i, hi, rfl⟩)
    · obtain ⟨_, ⟨i, hi, rfl⟩, h2⟩ := H
      exact ⟨_, ⟨i, hi, rfl⟩, hv i h2⟩
  refine ⟨by simp [step, hl], ?_⟩
  intro i hi
  unfold step at *
  rcases lt_trichotomy i u.length with h1 | h1 | h1
  · rw [List.getD_append _ _ _ _ h1] at hi
    rw [List.getD_append _ _ _ _ (by omega)]
    exact hv i hi
  · rw [List.getD_append_right _ _ _ _ (by omega)] at hi
    rw [List.getD_append_right _ _ _ _ (by omega)]
    subst h1
    rw [hl, Nat.sub_self] at *
    simp only [List.getD_cons_zero] at *
    exact key (by simpa [hl] using hi)
  · rw [List.getD_append_right _ _ _ _ (by omega)] at hi
    simp only [List.getD_eq_getElem?_getD, List.getElem?_cons] at hi
    grind

lemma foldl_mono (gs : List Gate) (hg : ∀ g ∈ gs, IsMono g) (u v : List Bool) (h : LeW u v) :
    LeW (gs.foldl step u) (gs.foldl step v) := by
  induction gs generalizing u v with
  | nil => exact h
  | cons g gs ih =>
    exact ih (fun g' hg' => hg g' (by simp [hg'])) _ _
      (step_mono g (hg g (by simp)) u v h)

lemma eval_mono (C : Circuit) (hC : PEqualNP.MetaComplexity.Monotone2 C) (u v : List Bool)
    (h : LeW u v) : C.eval u = true → C.eval v = true := by
  unfold Circuit.eval
  rw [wires_eq, wires_eq]
  apply (foldl_mono C.gates _ u v h).2
  intro g hg
  have := (hC g hg).1
  simpa [IsMono] using this

def chain (op : GateOp) (L : ℕ) : List Gate → ℕ → List ℕ → List Gate × ℕ
  | gs, acc, [] => (gs, acc)
  | gs, acc, r :: rs => chain op L (gs ++ [⟨op, [acc, r]⟩]) (L + gs.length) rs

lemma chain_spec (op : GateOp) (y : List Bool) (rest : List ℕ) (hr : ∀ r ∈ rest, r < y.length) :
    ∀ gs acc, acc < y.length + gs.length →
    ∃ hs, (chain op y.length gs acc rest).1 = gs ++ hs ∧ hs.length = rest.length ∧
      (∀ h ∈ hs, h.op = op ∧ h.inputs.length = 2) ∧
      (chain op y.length gs acc rest).2 < y.length + (gs ++ hs).length ∧
      ((gs ++ hs).foldl step y).getD (chain op y.length gs acc rest).2 false =
        (rest.map fun r => y.getD r false).foldl (fun a v => op.eval [a, v])
          ((gs.foldl step y).getD acc false) := by
  induction rest with
  | nil =>
    intro gs acc hacc
    exact ⟨[], by simp [chain], rfl, by simp, by simpa [chain] using hacc, by simp [chain]⟩
  | cons r rs ih =>
    intro gs acc hacc
    have hr' : ∀ r ∈ rs, r < y.length := fun r' h => hr r' (by simp [h])
    obtain ⟨hs, h1, h2, h3, h4, h5⟩ := ih hr' (gs ++ [⟨op, [acc, r]⟩]) (y.length + gs.length)
      (by simp)
    refine ⟨⟨op, [acc, r]⟩ :: hs, ?_, by simp [h2], ?_, ?_, ?_⟩
    · simp only [chain]; rw [h1]; simp
    · intro h hh
      simp only [List.mem_cons] at hh
      rcases hh with rfl | hh
      · simp
      · exact h3 h hh
    · simp only [chain]; simp only [List.length_append, List.length_cons, List.length_nil] at h4
      simp only [List.length_append, List.length_cons]; omega
    · simp only [chain]
      have e : gs ++ ⟨op, [acc, r]⟩ :: hs = gs ++ [⟨op, [acc, r]⟩] ++ hs := by simp
      rw [e, h5]
      simp only [List.map_cons, List.foldl_cons]
      congr 1
      rw [foldl_step_append]
      simp only [List.foldl_cons, List.foldl_nil, step]
      rw [List.getD_append_right _ _ _ _ (by rw [foldl_step_length])]
      rw [foldl_step_length, Nat.sub_self]
      simp only [List.getD_cons_zero, List.map_cons, List.map_nil]
      rw [getD_prefix _ _ r (hr r (by simp))]

def ext (n : ℕ) (C : Circuit) (op1 op2 : GateOp) (l0 : ℕ) (rest : List ℕ) : Circuit :=
  let p := chain op1 (n + 1) (liftC n C).gates l0 rest
  let c := fsh n C.output
  let c' := if c < n + 1 + C.gates.length then c else n + 1 + p.1.length
  ⟨p.1 ++ [⟨op2, [c', p.2]⟩], n + 1 + p.1.length⟩

lemma ext_spec (n : ℕ) (C : Circuit) (hC : PEqualNP.MetaComplexity.Monotone2 C)
    (op1 op2 : GateOp) (h1 : op1 = GateOp.and ∨ op1 = GateOp.or)
    (h2 : op2 = GateOp.and ∨ op2 = GateOp.or) (l0 : ℕ) (rest : List ℕ)
    (hl0 : l0 < n + 1) (hr : ∀ r ∈ rest, r < n + 1) :
    PEqualNP.MetaComplexity.Monotone2 (ext n C op1 op2 l0 rest) ∧
    (ext n C op1 op2 l0 rest).size = C.size + (rest.length + 1) ∧
    ∀ x : List Bool, x.length = n → ∀ b : Bool,
      (ext n C op1 op2 l0 rest).eval (x ++ [b]) =
        op2.eval [C.eval x, (rest.map fun r => (x ++ [b]).getD r false).foldl
          (fun a v => op1.eval [a, v]) ((x ++ [b]).getD l0 false)] := by
  have base : ∀ y : List Bool, y.length = n + 1 →
      ∃ hs, (chain op1 (n + 1) (liftC n C).gates l0 rest).1 = (liftC n C).gates ++ hs ∧
      hs.length = rest.length ∧
      (∀ h ∈ hs, h.op = op1 ∧ h.inputs.length = 2) ∧
      (chain op1 (n + 1) (liftC n C).gates l0 rest).2 < n + 1 + ((liftC n C).gates ++ hs).length ∧
      (((liftC n C).gates ++ hs).foldl step y).getD
          (chain op1 (n + 1) (liftC n C).gates l0 rest).2 false =
        (rest.map fun r => y.getD r false).foldl (fun a v => op1.eval [a, v])
          (((liftC n C).gates.foldl step y).getD l0 false) := by
    intro y hy
    have := chain_spec op1 y rest (by rw [hy]; exact hr) (liftC n C).gates l0 (by omega)
    rw [hy] at this
    exact this
  obtain ⟨hs, e1, e2, e3, e4, -⟩ := base (List.replicate (n + 1) false) (by simp)
  have hm : ∀ g ∈ (liftC n C).gates, g.op ∈ ({GateOp.and, GateOp.or} : Set GateOp) ∧
      g.inputs.length ≤ 2 := by
    intro g hg
    simp only [liftC, List.mem_map] at hg
    obtain ⟨g0, hg0, rfl⟩ := hg
    simpa [liftG] using hC g0 hg0
  refine ⟨?_, ?_, ?_⟩
  · intro g hg
    simp only [ext, e1, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with (hg | hg) | rfl
    · exact hm g hg
    · obtain ⟨a, b⟩ := e3 g hg
      refine ⟨?_, by omega⟩
      rcases h1 with h | h <;> simp [a, h]
    · rcases h2 with h | h <;> simp [h]
  · simp only [ext, Circuit.size, List.length_append, List.length_singleton]
    rw [e1, List.length_append, e2]; simp [liftC]; omega
  · intro x hx b
    obtain ⟨hs', f1, -, -, -, f5⟩ := base (x ++ [b]) (by simp [hx])
    have hhs : hs' = hs := by rw [e1] at f1; exact (List.append_cancel_left f1).symm
    subst hhs
    have hl : (liftC n C).gates.length = C.gates.length := by simp [liftC]
    have hfl := foldl_step_length (liftC n C).gates (x ++ [b])
    simp only [List.length_append, List.length_cons, List.length_nil, hx, hl] at hfl
    unfold Circuit.eval ext
    simp only []
    rw [wires_eq, e1, foldl_step_append]
    simp only [List.foldl_cons, List.foldl_nil, step]
    rw [List.getD_append_right _ _ _ _ (by rw [foldl_step_length]; simp [hx]),
      foldl_step_length]
    simp only [List.length_append, List.length_cons, List.length_nil, hx, Nat.sub_self,
      List.getD_cons_zero, List.map_cons, List.map_nil]
    rw [f5]
    congr 2
    · have hev := eval_lift C x b
      rw [hx] at hev
      unfold Circuit.eval at hev
      rw [← hev, wires_eq]
      split_ifs with hc
      · rw [foldl_step_append, getD_prefix _ _ _ (by simp only [liftC] at hfl ⊢; omega)]
        rfl
      · rw [getD_oob _ _ (by rw [foldl_step_length]; simp [hx])]
        rw [getD_oob _ _ (by simp only [liftC] at hfl hc ⊢; omega)]
    · congr 1
      rw [getD_prefix _ _ _ (by simp [hx]; omega)]

lemma foldl_or (vs : List Bool) (a0 : Bool) :
    vs.foldl (fun a v => GateOp.or.eval [a, v]) a0 = (a0 || vs.any id) := by
  induction vs generalizing a0 with
  | nil => simp
  | cons v vs ih => rw [List.foldl_cons, ih]; simp [GateOp.eval, Bool.or_assoc]

lemma foldl_and (vs : List Bool) (a0 : Bool) :
    vs.foldl (fun a v => GateOp.and.eval [a, v]) a0 = (a0 && vs.all id) := by
  induction vs generalizing a0 with
  | nil => simp
  | cons v vs ih => rw [List.foldl_cons, ih]; simp [GateOp.eval, Bool.and_assoc]

lemma exists_min {n : ℕ} (F : Finset (Finset (Fin n))) (Y : Finset (Fin n)) (hY : Y ∈ F) :
    ∃ X ∈ F, X ⊆ Y ∧ ∀ Z ∈ F, Z ⊆ X → Z = X := by
  classical
  obtain ⟨X, hX, hmin⟩ := (F.filter (· ⊆ Y)).exists_min_image Finset.card
    ⟨Y, Finset.mem_filter.2 ⟨hY, subset_rfl⟩⟩
  rw [Finset.mem_filter] at hX
  refine ⟨X, hX.1, hX.2, fun Z hZ hZX => ?_⟩
  exact Finset.eq_of_subset_of_card_le hZX
    (hmin Z (Finset.mem_filter.2 ⟨hZ, hZX.trans hX.2⟩))

lemma exists_max {n : ℕ} (F : Finset (Finset (Fin n))) (Y : Finset (Fin n)) (hY : Y ∈ F) :
    ∃ X ∈ F, Y ⊆ X ∧ ∀ Z ∈ F, X ⊆ Z → X = Z := by
  classical
  obtain ⟨X, hX, hmax⟩ := (F.filter (Y ⊆ ·)).exists_max_image Finset.card
    ⟨Y, Finset.mem_filter.2 ⟨hY, subset_rfl⟩⟩
  rw [Finset.mem_filter] at hX
  refine ⟨X, hX.1, hX.2, fun Z hZ hXZ => ?_⟩
  exact (Finset.eq_of_subset_of_card_le hXZ
    (hmax Z (Finset.mem_filter.2 ⟨hZ, hX.2.trans hXZ⟩)))

lemma raw_getD {n : ℕ} (f : Fin n → Bool) (t : Bool) (j : ℕ) :
    (List.ofFn f ++ [t]).getD j false =
      if h : j < n then f ⟨j, h⟩ else if j = n then t else false := by
  split_ifs with h h'
  · rw [List.getD_append _ _ _ _ (by simpa using h)]
    simp [List.getD_eq_getElem?_getD, h]
  · subst h'
    rw [List.getD_append_right _ _ _ _ (by simp)]
    simp
  · rw [List.getD_append_right _ _ _ _ (by simp; omega)]
    simp only [List.length_ofFn, List.getD_eq_getElem?_getD, List.getElem?_cons]
    grind

lemma raw_le {n : ℕ} (f g : Fin n → Bool) (t t' : Bool)
    (h : ∀ i, f i = true → g i = true) (ht : t = true → t' = true) :
    LeW (List.ofFn f ++ [t]) (List.ofFn g ++ [t']) := by
  refine ⟨by simp, fun j hj => ?_⟩
  rw [raw_getD] at hj ⊢
  split_ifs at hj ⊢ with h1 h2
  · exact h _ hj
  · exact ht hj

lemma raw_fin {n : ℕ} (f : Fin n → Bool) (t : Bool) (i : Fin n) :
    (List.ofFn f ++ [t]).getD i.val false = f i := by
  rw [raw_getD, dif_pos i.isLt]

lemma raw_last {n : ℕ} (f : Fin n → Bool) (t : Bool) :
    (List.ofFn f ++ [t]).getD n false = t := by
  rw [raw_getD, dif_neg (lt_irrefl n), if_pos rfl]

lemma mem_union' {α : Type} (inst : DecidableEq α) (s t : Finset α) (x : α) :
    x ∈ @max _ (@Finset.instMax _ inst) s t ↔ x ∈ s ∨ x ∈ t := Finset.mem_union

lemma const_true (x : List Bool) :
    (Circuit.mk [⟨GateOp.and, []⟩] x.length).eval x = true := by
  simp [Circuit.eval, Circuit.wires, GateOp.eval]

lemma const_false (x : List Bool) :
    (Circuit.mk [] x.length).eval x = false := by
  simp [Circuit.eval, Circuit.wires]

end PEqualNP.Outside.L_meta_72472

open PEqualNP.CircuitLowerBounds
open PEqualNP.Outside.L_meta_72472

theorem PEqualNP.Outside.L_meta_72472 :
letI : ∀ P : Prop, Decidable P := Classical.propDecidable
∀ n : Nat,
  let W := Finset (Fin n)
  let all := (Finset.univ : Finset W)
  let minF := fun (F : Finset W) =>
    F.filter (fun X => ∀ Y ∈ F, Y ⊆ X → Y = X)
  let maxF := fun (F : Finset W) =>
    F.filter (fun X => ∀ Y ∈ F, X ⊆ Y → X = Y)
  ∀ (E : Finset W) (H : W → Bool),
    (∀ e ∈ E, e.card = 2) →
    (∀ X Y : W, X ⊆ Y → H X = true → H Y = true) →
    let raw := fun X : W => List.ofFn (fun i : Fin n => decide (i ∈ X))
    let label := fun X : W => decide (∃ e ∈ E, e ⊆ X)
    let M := minF (all.filter (fun X => H X = true))
    let Z := maxF (all.filter (fun X => H X = false))
    let I := maxF (all.filter (fun X => label X = false))
    let P := (E.filter (fun e => H e = false)) ∪
      minF (E.biUnion (fun e => M.image (fun m => e ∪ m)))
    let N := (I.filter (fun x => H x = true)) ∪
      maxF (I.biUnion (fun x => Z.image (fun z => x ∩ z)))
    let read := fun (D : PEqualNP.CircuitLowerBounds.Circuit) (X : W) =>
      D.eval (raw X ++ [!(H X)])
    ∀ C : PEqualNP.CircuitLowerBounds.Circuit,
      PEqualNP.MetaComplexity.Monotone2 C → (∀ X : W, C.eval (raw X) = label X) →
      ∀ Q : Finset W,
        (P ∪ N ⊆ Q → ∀ D : PEqualNP.CircuitLowerBounds.Circuit,
          PEqualNP.MetaComplexity.Monotone2 D → (∀ X ∈ Q, read D X = label X) →
          ∀ X : W, read D X = label X) ∧
        ∀ X ∈ P ∪ N, ∃ D : PEqualNP.CircuitLowerBounds.Circuit,
          PEqualNP.MetaComplexity.Monotone2 D ∧
          D.size ≤ C.size + max 1 (if label X then
            n - X.card + (if H X then 1 else 0) else
            X.card + (if H X then 0 else 1)) ∧
          ∀ Y : W, read D Y = if Y = X then !(label Y) else label Y := by
  intro n W all minF maxF E H hE hH raw label M Z I P N read C hC hCl Q
  have hlab : ∀ Y, label Y = true ↔ ∃ e ∈ E, e ⊆ Y := fun Y => by simp [label]
  have memM : ∀ m, m ∈ M ↔ H m = true ∧ ∀ Y, H Y = true → Y ⊆ m → Y = m := by
    intro m; simp [M, minF, all]
  have memZ : ∀ m, m ∈ Z ↔ H m = false ∧ ∀ Y, H Y = false → m ⊆ Y → m = Y := by
    intro m; simp [Z, maxF, all]
  have memI : ∀ m, m ∈ I ↔ label m = false ∧ ∀ Y, label Y = false → m ⊆ Y → m = Y := by
    intro m; simp only [I, maxF, all, Finset.mem_filter, Finset.mem_univ, true_and]
  have memP : ∀ X, X ∈ P ↔ (X ∈ E ∧ H X = false) ∨
      ((∃ e ∈ E, ∃ m ∈ M, e ∪ m = X) ∧ ∀ Y, (∃ e ∈ E, ∃ m ∈ M, e ∪ m = Y) → Y ⊆ X → Y = X) := by
    intro X; simp only [P, minF, Finset.mem_union, Finset.mem_filter, Finset.mem_biUnion,
      Finset.mem_image]
    convert Iff.rfl
  have memN : ∀ X, X ∈ N ↔ (X ∈ I ∧ H X = true) ∨
      ((∃ x ∈ I, ∃ z ∈ Z, x ∩ z = X) ∧ ∀ Y, (∃ x ∈ I, ∃ z ∈ Z, x ∩ z = Y) → X ⊆ Y → X = Y) := by
    intro X; simp only [N, maxF, Finset.mem_union, Finset.mem_filter, Finset.mem_biUnion,
      Finset.mem_image]
    convert Iff.rfl
  have labmono : ∀ Y Y' : W, Y ⊆ Y' → label Y = true → label Y' = true := by
    intro Y Y' h hY
    obtain ⟨e, he, heY⟩ := (hlab Y).1 hY
    exact (hlab Y').2 ⟨e, he, heY.trans h⟩
  have labF : ∀ Y Y' : W, Y ⊆ Y' → label Y' = false → label Y = false := by
    intro Y Y' h hY
    cases hy : label Y
    · rfl
    · rw [labmono Y Y' h hy] at hY; exact hY
  have HF : ∀ Y Y' : W, Y ⊆ Y' → H Y' = false → H Y = false := by
    intro Y Y' h hY
    cases hy : H Y
    · rfl
    · rw [hH Y Y' h hy] at hY; exact hY
  have getM : ∀ Y, H Y = true → ∃ m ∈ M, m ⊆ Y := by
    intro Y hY
    obtain ⟨m, hm, hmY, hmin⟩ := exists_min (all.filter (fun X => H X = true)) Y (by simp [all, hY])
    refine ⟨m, (memM m).2 ⟨by simpa [all] using hm, fun Y' hY' h' => hmin Y' (by simp [all, hY']) h'⟩, hmY⟩
  have getI : ∀ Y, label Y = false → ∃ x ∈ I, Y ⊆ x := by
    intro Y hY
    obtain ⟨m, hm, hmY, hmax⟩ := exists_max (all.filter (fun X => label X = false)) Y
      (by simp [all, hY])
    refine ⟨m, (memI m).2 ⟨by simpa [all] using hm, fun Y' hY' h' => hmax Y' (by simp [all, hY']) h'⟩, hmY⟩
  have getZ : ∀ Y, H Y = false → ∃ z ∈ Z, Y ⊆ z := by
    intro Y hY
    obtain ⟨m, hm, hmY, hmax⟩ := exists_max (all.filter (fun X => H X = false)) Y
      (by simp [all, hY])
    refine ⟨m, (memZ m).2 ⟨by simpa [all] using hm, fun Y' hY' h' => hmax Y' (by simp [all, hY']) h'⟩, hmY⟩

  have Pstar : ∀ X ∈ P, label X = true ∧ ∀ Y, label Y = true → Y ⊆ X →
      (H X = true → H Y = true) → Y = X := by
    intro X hX
    rcases (memP X).1 hX with ⟨hXE, hHX⟩ | ⟨⟨e, he, m, hm, rfl⟩, hmin⟩
    · refine ⟨(hlab X).2 ⟨X, hXE, subset_rfl⟩, fun Y hY hYX _ => ?_⟩
      obtain ⟨e', he', he'Y⟩ := (hlab Y).1 hY
      have : e' = X := Finset.eq_of_subset_of_card_le (he'Y.trans hYX)
        (by rw [hE X hXE, hE e' he'])
      subst this
      exact Finset.Subset.antisymm hYX he'Y
    · have hHX : H (e ∪ m) = true := hH m _ Finset.subset_union_right ((memM m).1 hm).1
      refine ⟨(hlab _).2 ⟨e, he, Finset.subset_union_left⟩, fun Y hY hYX hHY => ?_⟩
      obtain ⟨e', he', he'Y⟩ := (hlab Y).1 hY
      obtain ⟨m', hm', hm'Y⟩ := getM Y (hHY hHX)
      have hU := hmin (e' ∪ m') ⟨e', he', m', hm', rfl⟩ ((Finset.union_subset he'Y hm'Y).trans hYX)
      apply Finset.Subset.antisymm hYX
      rw [← hU]; exact Finset.union_subset he'Y hm'Y
  have Nstar : ∀ X ∈ N, label X = false ∧ ∀ Y, label Y = false → X ⊆ Y →
      (H X = false → H Y = false) → X = Y := by
    intro X hX
    rcases (memN X).1 hX with ⟨hXI, hHX⟩ | ⟨⟨x, hx, z, hz, rfl⟩, hmax⟩
    · exact ⟨((memI X).1 hXI).1, fun Y hY hXY _ => ((memI X).1 hXI).2 Y hY hXY⟩
    · have hHX : H (x ∩ z) = false := HF _ z Finset.inter_subset_right ((memZ z).1 hz).1
      refine ⟨labF _ x Finset.inter_subset_left ((memI x).1 hx).1, fun Y hY hXY hHY => ?_⟩
      obtain ⟨x', hx', hYx'⟩ := getI Y hY
      obtain ⟨z', hz', hYz'⟩ := getZ Y (hHY hHX)
      have hU := hmax (x' ∩ z') ⟨x', hx', z', hz', rfl⟩ (hXY.trans (Finset.subset_inter hYx' hYz'))
      apply Finset.Subset.antisymm hXY
      rw [hU]; exact Finset.subset_inter hYx' hYz'
  have Pcov : ∀ Y, label Y = true → ∃ X ∈ P, X ⊆ Y ∧ H X = H Y := by
    intro Y hY
    obtain ⟨e, he, heY⟩ := (hlab Y).1 hY
    cases hHY : H Y
    · exact ⟨e, (memP e).2 (Or.inl ⟨he, HF e Y heY hHY⟩), heY, HF e Y heY hHY⟩
    · obtain ⟨m, hm, hmY⟩ := getM Y hHY
      obtain ⟨X, hX, hXem, hmin⟩ := exists_min (E.biUnion (fun e => M.image (fun m => e ∪ m)))
        (e ∪ m) (by simp only [Finset.mem_biUnion, Finset.mem_image]; exact ⟨e, he, m, hm, rfl⟩)
      have hX' : ∃ e ∈ E, ∃ m ∈ M, e ∪ m = X := by
        simpa only [Finset.mem_biUnion, Finset.mem_image] using hX
      refine ⟨X, (memP X).2 (Or.inr ⟨hX', fun Y' hY' h' => hmin Y' (by
        simp only [Finset.mem_biUnion, Finset.mem_image]; exact hY') h'⟩),
        hXem.trans (Finset.union_subset heY hmY), ?_⟩
      obtain ⟨e'', -, m'', hm'', rfl⟩ := hX'
      exact hH m'' _ Finset.subset_union_right ((memM m'').1 hm'').1
  have Ncov : ∀ Y, label Y = false → ∃ X ∈ N, Y ⊆ X ∧ H X = H Y := by
    intro Y hY
    obtain ⟨x, hx, hYx⟩ := getI Y hY
    cases hHY : H Y
    · obtain ⟨z, hz, hYz⟩ := getZ Y hHY
      obtain ⟨X, hX, hXem, hmax⟩ := exists_max (I.biUnion (fun x => Z.image (fun z => x ∩ z)))
        (x ∩ z) (by simp only [Finset.mem_biUnion, Finset.mem_image]; exact ⟨x, hx, z, hz, rfl⟩)
      have hX' : ∃ x ∈ I, ∃ z ∈ Z, x ∩ z = X := by
        simpa only [Finset.mem_biUnion, Finset.mem_image] using hX
      refine ⟨X, (memN X).2 (Or.inr ⟨hX', fun Y' hY' h' => hmax Y' (by
        simp only [Finset.mem_biUnion, Finset.mem_image]; exact hY') h'⟩),
        (Finset.subset_inter hYx hYz).trans hXem, ?_⟩
      obtain ⟨x'', -, z'', hz'', rfl⟩ := hX'
      exact HF _ z'' Finset.inter_subset_right ((memZ z'').1 hz'').1
    · exact ⟨x, (memN x).2 (Or.inl ⟨hx, hH Y x hYx hHY⟩), hYx, hH Y x hYx hHY⟩
  have rawlen : ∀ Y, (raw Y).length = n := fun Y => by simp [raw]
  refine ⟨fun hQ D hD hagree Y => ?_, fun X hX => ?_⟩
  · cases hl : label Y
    · obtain ⟨X, hXN, hYX, hHX⟩ := Ncov Y hl
      have hrX : read D X = false := by
        rw [hagree X (hQ ((mem_union' _ _ _ _).2 (Or.inr hXN)))]; exact (Nstar X hXN).1
      cases hrY : read D Y
      · rfl
      · have key : read D X = true := eval_mono D hD _ _
          (raw_le _ _ (!H Y) (!H X) (fun i hi => by
            simp only [decide_eq_true_eq] at hi ⊢; exact hYX hi) (by rw [hHX]; exact id)) hrY
        rw [hrX] at key; exact absurd key (by simp)
    · obtain ⟨X, hXP, hXY, hHX⟩ := Pcov Y hl
      have hrX : read D X = true := by
        rw [hagree X (hQ ((mem_union' _ _ _ _).2 (Or.inl hXP)))]; exact (Pstar X hXP).1
      exact eval_mono D hD _ _
          (raw_le _ _ (!H X) (!H Y) (fun i hi => by
            simp only [decide_eq_true_eq] at hi ⊢; exact hXY hi) (by rw [hHX]; exact id)) hrX
  rcases (mem_union' _ _ _ _).1 hX with hXP | hXN
  · obtain ⟨hlX, hPs⟩ := Pstar X hXP
    have keyY : ∀ Y, Y ≠ X → label Y = true →
        (∃ i, i ∉ X ∧ i ∈ Y) ∨ (H X = true ∧ H Y = false) := by
      intro Y hYX hY
      by_contra hc
      apply hYX
      apply hPs Y hY (fun i hi => by by_contra h; exact hc (Or.inl ⟨i, h, hi⟩))
      intro h
      cases hy : H Y
      · exact absurd (Or.inr ⟨h, hy⟩) hc
      · rfl
    obtain ⟨Lt, hLt⟩ : ∃ Lt : List ℕ, Lt = (Xᶜ.toList.map Fin.val) ++
        (if H X = true then [n] else []) := ⟨_, rfl⟩
    have hval : ∀ Y, (Lt.map fun r => (raw Y ++ [!H Y]).getD r false).any id = true ↔
        (∃ i, i ∉ X ∧ i ∈ Y) ∨ (H X = true ∧ H Y = false) := by
      intro Y
      rw [hLt]
      have hcm : ∀ i : Fin n, i ∈ Xᶜ ↔ i ∉ X := fun i => Finset.mem_compl
      cases hHX : H X <;> simp [raw, raw_fin, raw_last, hcm]
    have hbnd : ∀ r ∈ Lt, r < n + 1 := by
      intro r hr
      rw [hLt] at hr
      cases hHX : H X <;> simp [hHX] at hr
      · obtain ⟨a, -, rfl⟩ := hr; omega
      · rcases hr with ⟨a, -, rfl⟩ | rfl <;> omega
    rcases Lt with _ | ⟨l0, rest⟩
    · refine ⟨Circuit.mk [] (n + 1), fun g hg => by simp at hg, by simp [Circuit.size], ?_⟩
      intro Y
      have h0 : (Circuit.mk [] (n + 1)).eval (raw Y ++ [!H Y]) = false := by
        have := const_false (raw Y ++ [!H Y]); simpa [rawlen] using this
      show (Circuit.mk [] (n + 1)).eval (raw Y ++ [!H Y]) = _
      rw [h0]
      split_ifs with hYX
      · rw [hYX, hlX]; rfl
      · cases hY : label Y
        · rfl
        · have := (hval Y).2 (keyY Y hYX hY); simp at this
    · obtain ⟨m1, m2, m3⟩ := ext_spec n C hC GateOp.or GateOp.and (Or.inr rfl) (Or.inl rfl) l0 rest
        (hbnd l0 (by simp)) (fun r hr => hbnd r (by simp [hr]))
      refine ⟨_, m1, ?_, ?_⟩
      · rw [m2]
        have hc : Xᶜ.card = n - X.card := by rw [Finset.card_compl, Fintype.card_fin]
        have hl2 : (l0 :: rest).length = Xᶜ.card + (if H X = true then 1 else 0) := by
          rw [hLt]; split_ifs <;> simp
        simp only [List.length_cons] at hl2
        rw [if_pos hlX]
        split_ifs at hl2 ⊢ <;> omega
      · intro Y
        show (ext n C GateOp.or GateOp.and l0 rest).eval (raw Y ++ [!H Y]) = _
        rw [m3 (raw Y) (rawlen Y), foldl_or, hCl Y]
        have hv := hval Y
        simp only [List.map_cons, List.any_cons, id] at hv
        split_ifs with hYX
        · subst hYX
          rw [hlX]
          cases hb : ((raw Y ++ [!H Y]).getD l0 false || (List.map (fun r => (raw Y ++ [!H Y]).getD r false) rest).any id)
          · rfl
          · rw [hv] at hb
            rcases hb with ⟨i, h1, h2⟩ | ⟨h1, h2⟩
            · exact absurd h2 h1
            · rw [h1] at h2; exact absurd h2 (by simp)
        · cases hY : label Y
          · rfl
          · have := (hv).2 (keyY Y hYX hY)
            simp only [GateOp.eval, List.all_cons, List.all_nil, id, Bool.and_true]
            simpa using this
  · obtain ⟨hlX, hNs⟩ := Nstar X hXN
    have keyY : ∀ Y, Y ≠ X → label Y = false →
        ¬ ((∀ i, i ∈ X → i ∈ Y) ∧ (H X = false → H Y = false)) := by
      intro Y hYX hY hc
      exact hYX (hNs Y hY (fun i hi => hc.1 i hi) hc.2).symm
    obtain ⟨Lt, hLt⟩ : ∃ Lt : List ℕ, Lt = (X.toList.map Fin.val) ++
        (if H X = true then [] else [n]) := ⟨_, rfl⟩
    have hval : ∀ Y, (Lt.map fun r => (raw Y ++ [!H Y]).getD r false).all id = true ↔
        (∀ i, i ∈ X → i ∈ Y) ∧ (H X = false → H Y = false) := by
      intro Y
      rw [hLt]
      cases hHX : H X <;> simp [raw, raw_fin, raw_last]
    have hbnd : ∀ r ∈ Lt, r < n + 1 := by
      intro r hr
      rw [hLt] at hr
      cases hHX : H X <;> simp [hHX] at hr
      · rcases hr with ⟨a, -, rfl⟩ | rfl <;> omega
      · obtain ⟨a, -, rfl⟩ := hr; omega
    rcases Lt with _ | ⟨l0, rest⟩
    · refine ⟨Circuit.mk [⟨GateOp.and, []⟩] (n + 1), fun g hg => by simp at hg; simp [hg],
        by simp only [Circuit.size, List.length_singleton]
           exact le_add_left (le_max_left _ _), ?_⟩
      intro Y
      have h0 : (Circuit.mk [⟨GateOp.and, []⟩] (n + 1)).eval (raw Y ++ [!H Y]) = true := by
        have := const_true (raw Y ++ [!H Y]); simpa [rawlen] using this
      show (Circuit.mk [⟨GateOp.and, []⟩] (n + 1)).eval (raw Y ++ [!H Y]) = _
      rw [h0]
      split_ifs with hYX
      · rw [hYX, hlX]; rfl
      · cases hY : label Y
        · exact absurd ((hval Y).1 (by simp)) (keyY Y hYX hY)
        · rfl
    · obtain ⟨m1, m2, m3⟩ := ext_spec n C hC GateOp.and GateOp.or (Or.inl rfl) (Or.inr rfl) l0 rest
        (hbnd l0 (by simp)) (fun r hr => hbnd r (by simp [hr]))
      refine ⟨_, m1, ?_, ?_⟩
      · rw [m2]
        have hl2 : (l0 :: rest).length = X.card + (if H X = true then 0 else 1) := by
          rw [hLt]; split_ifs <;> simp
        simp only [List.length_cons] at hl2
        rw [if_neg (by rw [hlX]; simp)]
        split_ifs at hl2 ⊢ <;> omega
      · intro Y
        show (ext n C GateOp.and GateOp.or l0 rest).eval (raw Y ++ [!H Y]) = _
        rw [m3 (raw Y) (rawlen Y), foldl_and, hCl Y]
        have hv := hval Y
        simp only [List.map_cons, List.all_cons, id] at hv
        split_ifs with hYX
        · subst hYX
          rw [hlX]
          have := hv.2 ⟨fun i hi => hi, id⟩
          simp only [GateOp.eval, List.any_cons, List.any_nil, id, Bool.or_false]
          simpa using this
        · cases hY : label Y
          · cases hb : ((raw Y ++ [!H Y]).getD l0 false && (List.map (fun r => (raw Y ++ [!H Y]).getD r false) rest).all id)
            · simp [GateOp.eval]
            · exact absurd (hv.1 hb) (keyY Y hYX hY)
          · simp [GateOp.eval]
