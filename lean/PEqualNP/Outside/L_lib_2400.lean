import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_2400
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def W (C : Circuit) (inp : List Bool) (i : ℕ) : Bool := (C.wires inp).getD i false

def stepF (w : List Bool) (g : Gate) : List Bool :=
  w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]

theorem wires_eq (C : Circuit) (inp : List Bool) : C.wires inp = C.gates.foldl stepF inp := rfl

theorem foldl_len (gs : List Gate) (x : List Bool) :
    (gs.foldl stepF x).length = x.length + gs.length := by
  induction gs generalizing x with
  | nil => simp
  | cons g gs ih => simp [List.foldl, ih, stepF]; omega

theorem foldl_prefix (gs : List Gate) (x : List Bool) : ∃ l, gs.foldl stepF x = x ++ l := by
  induction gs generalizing x with
  | nil => exact ⟨[], by simp⟩
  | cons g gs ih =>
    obtain ⟨l, hl⟩ := ih (stepF x g)
    refine ⟨g.op.eval (g.inputs.map fun i => x.getD i false) :: l, ?_⟩
    rw [List.foldl_cons, hl]; simp [stepF]

theorem wires_len (C : Circuit) (inp : List Bool) :
    (C.wires inp).length = inp.length + C.size := foldl_len _ _

theorem W_input (C : Circuit) (inp : List Bool) (i : ℕ) (hi : i < inp.length) :
    W C inp i = inp.getD i false := by
  obtain ⟨l, hl⟩ := foldl_prefix C.gates inp
  simp only [W, wires_eq, hl]
  rw [List.getD_append _ _ _ _ hi]

theorem W_out (C : Circuit) (inp : List Bool) (i : ℕ) (hi : inp.length + C.size ≤ i) :
    W C inp i = false := by
  unfold W; rw [List.getD_eq_default]; rw [wires_len]; exact hi

theorem W_gate (n : ℕ) (C : Circuit) (hRB : NestedCover.ReadsBack n C) (inp : List Bool)
    (hl : inp.length = n) (j : ℕ) (hj : j < C.size) :
    W C inp (n + j) = (NestedCover.gateAt C j).op.eval
      ((NestedCover.gateAt C j).inputs.map (W C inp)) := by
  have hj' : j < C.gates.length := hj
  obtain ⟨g, hgdef⟩ : ∃ g, C.gates[j]'hj' = g := ⟨_, rfl⟩
  have hsplit : C.gates = C.gates.take j ++ [g] ++ C.gates.drop (j+1) := by
    rw [List.append_assoc, List.singleton_append, ← hgdef, List.getElem_cons_drop]
    simp
  have hg : NestedCover.gateAt C j = g := by
    unfold NestedCover.gateAt; rw [List.getD_eq_getElem _ _ hj', hgdef]
  set P := (C.gates.take j).foldl stepF inp with hP
  have hPl : P.length = n + j := by
    rw [hP, foldl_len, hl, List.length_take]; omega
  obtain ⟨l, hl2⟩ := foldl_prefix (C.gates.drop (j+1)) (stepF P g)
  have hfull : C.wires inp = stepF P g ++ l := by
    rw [wires_eq, hsplit, List.foldl_append, List.foldl_append]; simp only [List.foldl_cons, List.foldl_nil]; rw [← hP, hl2]
  have key : ∀ i, i < n + j → W C inp i = P.getD i false := by
    intro i hi
    unfold W; rw [hfull]; unfold stepF
    rw [List.append_assoc, List.getD_append _ _ _ _ (by omega)]
  have hv : W C inp (n + j) = g.op.eval (g.inputs.map fun i => P.getD i false) := by
    unfold W; rw [hfull]; unfold stepF
    rw [List.append_assoc, List.getD_append_right _ _ _ _ (by omega)]
    simp [hPl]
  rw [hv, hg]
  congr 1
  apply List.map_congr_left
  intro i hi
  rw [key i]
  have := hRB j hj i (by rw [hg]; exact hi)
  exact this


theorem sim (n n' : ℕ) (C C' : Circuit) (hRB : NestedCover.ReadsBack n C)
    (hRB' : NestedCover.ReadsBack n' C') (inp inp' : List Bool) (hl : inp.length = n)
    (hl' : inp'.length = n') (ψ : ℕ → ℕ)
    (hin : ∀ i < n, W C' inp' (ψ i) = inp.getD i false)
    (hgate : ∀ j < C.size, (∃ ρ < n + j, W C inp (n+j) = W C inp ρ ∧ ψ (n+j) = ψ ρ) ∨
      (∃ k < C'.size, ψ (n+j) = n' + k ∧ NestedCover.gateAt C' k =
        ⟨(NestedCover.gateAt C j).op, (NestedCover.gateAt C j).inputs.map ψ⟩))
    (hout : ∀ i, n + C.size ≤ i → n' + C'.size ≤ ψ i) :
    ∀ i, W C' inp' (ψ i) = W C inp i := by
  intro i
  induction i using Nat.strong_induction_on with
  | _ i ih =>
  by_cases h1 : i < n
  · rw [hin i h1, W_input C inp i (by omega)]
  by_cases h2 : i < n + C.size
  · obtain ⟨j, rfl⟩ : ∃ j, i = n + j := ⟨i - n, by omega⟩
    have hj : j < C.size := by omega
    rcases hgate j hj with ⟨ρ, hρ, h3, h4⟩ | ⟨k, hk, h3, h4⟩
    · rw [h4, ih ρ hρ, h3]
    · rw [h3, W_gate n' C' hRB' inp' hl' k hk, W_gate n C hRB inp hl j hj, h4]
      simp only [List.map_map]
      congr 1
      apply List.map_congr_left
      intro i' hi'
      exact ih i' (hRB j hj i' hi')
  · rw [W_out C inp i (by omega), W_out C' inp' (ψ i) (by have := hout i (by omega); omega)]

def relOf : GateOp → List ℕ → List ℕ
  | .not, l => l.take 1
  | _, l => l

def rel (g : Gate) : List ℕ := relOf g.op g.inputs

theorem rel_sub (g : Gate) (i : ℕ) (h : i ∈ rel g) : i ∈ g.inputs := by
  obtain ⟨op, ins⟩ := g
  unfold rel at h
  cases op <;> simp only [relOf] at h <;> first | exact h | exact List.mem_of_mem_take h

theorem eval_congr (g : Gate) (f f' : ℕ → Bool) (h : ∀ i ∈ rel g, f i = f' i) :
    g.op.eval (g.inputs.map f) = g.op.eval (g.inputs.map f') := by
  obtain ⟨op, ins⟩ := g
  unfold rel at h
  cases op with
  | not =>
    cases ins with
    | nil => rfl
    | cons a t =>
      simp only [GateOp.eval, List.map_cons, List.headD_cons]
      rw [h a (by simp [relOf])]
  | _ => exact congrArg _ (List.map_congr_left (fun i hi => h i hi))

theorem nodep (n : ℕ) (C : Circuit) (hRB : NestedCover.ReadsBack n C) (inp inp' : List Bool)
    (hl : inp.length = n) (hl' : inp'.length = n) (z : ℕ)
    (hdiff : ∀ i < n, i ≠ z → inp.getD i false = inp'.getD i false)
    (hno : ∀ j < C.size, z ∉ rel (NestedCover.gateAt C j)) :
    ∀ i, i ≠ z → W C inp i = W C inp' i := by
  intro i
  induction i using Nat.strong_induction_on with
  | _ i ih =>
  intro hiz
  by_cases h1 : i < n
  · rw [W_input C inp i (by omega), W_input C inp' i (by omega)]
    exact hdiff i h1 hiz
  by_cases h2 : i < n + C.size
  · obtain ⟨j, rfl⟩ : ∃ j, i = n + j := ⟨i - n, by omega⟩
    have hj : j < C.size := by omega
    rw [W_gate n C hRB inp hl j hj, W_gate n C hRB inp' hl' j hj]
    apply eval_congr
    intro i' hi'
    have hmem : i' ∈ (NestedCover.gateAt C j).inputs := rel_sub _ _ hi'
    apply ih i' (hRB j hj i' hmem)
    rintro rfl; exact hno j hj hi'
  · rw [W_out C inp i (by omega), W_out C inp' i (by omega)]

theorem gateAt_mem (C : Circuit) (j : ℕ) (hj : j < C.size) :
    NestedCover.gateAt C j ∈ C.gates := by
  unfold NestedCover.gateAt
  have hj' : j < C.gates.length := hj
  rw [List.getD_eq_getElem _ _ hj']
  exact List.getElem_mem hj'

def cw (n : ℕ) (b : Bool) : ℕ := if b then n - 1 else n - 2

theorem W_cw (n : ℕ) (C : Circuit) (inp : List Bool) (hl : inp.length = n) (hn : 2 ≤ n)
    (h0 : inp.getD (n-2) false = false) (h1 : inp.getD (n-1) false = true) (b : Bool) :
    W C inp (cw n b) = b := by
  unfold cw; cases b
  · simp only [Bool.false_eq_true, ite_false]; rw [W_input C inp _ (by omega)]; exact h0
  · simp only [ite_true]; rw [W_input C inp _ (by omega)]; exact h1

theorem cw_lt (n : ℕ) (b : Bool) (hn : 2 ≤ n) : cw n b < n := by
  unfold cw; split <;> omega

theorem elim_fact (n : ℕ) (C : Circuit) (hF : FanInTwo C) (hRB : NestedCover.ReadsBack n C)
    (hn : 2 ≤ n) (z : ℕ) (hzn : z < n) (c : Bool) (j : ℕ) (hj : j < C.size)
    (hz : z ∈ rel (NestedCover.gateAt C j)) :
    ∃ ρ < n + j, ∀ inp : List Bool, inp.length = n → inp.getD (n-2) false = false →
      inp.getD (n-1) false = true → inp.getD z false = c → W C inp (n+j) = W C inp ρ := by
  have hval : ∀ inp : List Bool, inp.length = n → W C inp (n+j) =
      (NestedCover.gateAt C j).op.eval ((NestedCover.gateAt C j).inputs.map (W C inp)) :=
    fun inp hl => W_gate n C hRB inp hl j hj
  have hRBj : ∀ i ∈ (NestedCover.gateAt C j).inputs, i < n + j := hRB j hj
  obtain ⟨hop, hlen⟩ := hF _ (gateAt_mem C j hj)
  generalize NestedCover.gateAt C j = g at hz hRBj hop hlen hval
  obtain ⟨op, ins⟩ := g
  have hcw : ∀ b, cw n b < n + j := fun b => by have := cw_lt n b hn; omega
  have key : ∀ inp : List Bool, inp.length = n → inp.getD (n-2) false = false →
      inp.getD (n-1) false = true → inp.getD z false = c →
      W C inp z = c ∧ ∀ b, W C inp (cw n b) = b := by
    intro inp hl h0 h1 hzc
    exact ⟨by rw [W_input C inp z (by omega)]; exact hzc, W_cw n C inp hl hn h0 h1⟩
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hop
  rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨e, rest⟩⟩⟩
  · rcases hop with rfl | rfl | rfl <;> simp [rel, relOf] at hz
  · have hza : z = a := by
      rcases hop with rfl | rfl | rfl <;> simpa [rel, relOf] using hz
    subst hza
    rcases hop with rfl | rfl | rfl
    · refine ⟨cw n c, hcw c, fun inp hl h0 h1 hzc => ?_⟩
      obtain ⟨k1, k2⟩ := key inp hl h0 h1 hzc
      rw [hval inp hl]; simp [GateOp.eval, k1, k2]
    · refine ⟨cw n c, hcw c, fun inp hl h0 h1 hzc => ?_⟩
      obtain ⟨k1, k2⟩ := key inp hl h0 h1 hzc
      rw [hval inp hl]; simp [GateOp.eval, k1, k2]
    · refine ⟨cw n (!c), hcw _, fun inp hl h0 h1 hzc => ?_⟩
      obtain ⟨k1, k2⟩ := key inp hl h0 h1 hzc
      rw [hval inp hl]; simp [GateOp.eval, k1, k2]
  · have hb : b < n + j := hRBj b (by simp)
    have ha : a < n + j := hRBj a (by simp)
    rcases hop with rfl | rfl | rfl
    · have hz' : z = a ∨ z = b := by simpa [rel, relOf] using hz
      cases c
      · refine ⟨cw n false, hcw _, fun inp hl h0 h1 hzc => ?_⟩
        obtain ⟨k1, k2⟩ := key inp hl h0 h1 hzc
        rw [hval inp hl]
        rcases hz' with rfl | rfl <;> simp [GateOp.eval, k1, k2]
      · rcases hz' with rfl | rfl
        · refine ⟨b, hb, fun inp hl h0 h1 hzc => ?_⟩
          obtain ⟨k1, k2⟩ := key inp hl h0 h1 hzc
          rw [hval inp hl]; simp [GateOp.eval, k1]
        · refine ⟨a, ha, fun inp hl h0 h1 hzc => ?_⟩
          obtain ⟨k1, k2⟩ := key inp hl h0 h1 hzc
          rw [hval inp hl]; simp [GateOp.eval, k1]
    · have hz' : z = a ∨ z = b := by simpa [rel, relOf] using hz
      cases c
      · rcases hz' with rfl | rfl
        · refine ⟨b, hb, fun inp hl h0 h1 hzc => ?_⟩
          obtain ⟨k1, k2⟩ := key inp hl h0 h1 hzc
          rw [hval inp hl]; simp [GateOp.eval, k1]
        · refine ⟨a, ha, fun inp hl h0 h1 hzc => ?_⟩
          obtain ⟨k1, k2⟩ := key inp hl h0 h1 hzc
          rw [hval inp hl]; simp [GateOp.eval, k1]
      · refine ⟨cw n true, hcw _, fun inp hl h0 h1 hzc => ?_⟩
        obtain ⟨k1, k2⟩ := key inp hl h0 h1 hzc
        rw [hval inp hl]
        rcases hz' with rfl | rfl <;> simp [GateOp.eval, k1, k2]
    · have hza : z = a := by simpa [rel, relOf] using hz
      subst hza
      refine ⟨cw n (!c), hcw _, fun inp hl h0 h1 hzc => ?_⟩
      obtain ⟨k1, k2⟩ := key inp hl h0 h1 hzc
      rw [hval inp hl]; simp [GateOp.eval, k1, k2]
  · simp at hlen


def psiR (n j ρ : ℕ) (i : ℕ) : ℕ := if i < n + j then i else if i = n + j then ρ else i - 1

def selR (j k : ℕ) : ℕ := if k < j then k else k + 1

def remC (C : Circuit) (n j ρ : ℕ) : Circuit :=
  ⟨(List.range (C.size - 1)).map (fun k =>
    ⟨(NestedCover.gateAt C (selR j k)).op, (NestedCover.gateAt C (selR j k)).inputs.map (psiR n j ρ)⟩),
    C.output⟩

theorem remC_size (C : Circuit) (n j ρ : ℕ) : (remC C n j ρ).size = C.size - 1 := by
  simp [remC, Circuit.size]

theorem remC_gateAt (C : Circuit) (n j ρ k : ℕ) (hk : k < C.size - 1) :
    NestedCover.gateAt (remC C n j ρ) k =
      ⟨(NestedCover.gateAt C (selR j k)).op,
        (NestedCover.gateAt C (selR j k)).inputs.map (psiR n j ρ)⟩ := by
  unfold NestedCover.gateAt
  rw [List.getD_eq_getElem _ _ (by simp [remC]; exact hk)]
  simp only [remC, List.getElem_map, List.getElem_range]
  rfl

theorem remove_step (n : ℕ) (hn : 2 ≤ n) (C : Circuit) (hF : FanInTwo C)
    (hRB : NestedCover.ReadsBack n C) (t : ℕ) (T : Fin t → ℕ) (hT : ∀ k, T k < n + C.size)
    (Dom : List Bool → Prop)
    (hDom : ∀ inp, Dom inp → inp.length = n ∧ inp.getD (n-2) false = false ∧
      inp.getD (n-1) false = true)
    (V : Fin t → List Bool → Bool) (hV : ∀ inp, Dom inp → ∀ k, W C inp (T k) = V k inp)
    (z : ℕ) (hz : z < n) (c : Bool)
    (hdep : ∃ k inp inp' inp'', Dom inp ∧ Dom inp' ∧ Dom inp'' ∧
      (∀ i < n, i ≠ z → inp.getD i false = inp'.getD i false) ∧
      inp''.getD z false = inp.getD z false ∧ V k inp ≠ V k inp' ∧ V k inp ≠ V k inp'') :
    ∃ C' : Circuit, FanInTwo C' ∧ NestedCover.ReadsBack n C' ∧ C'.size + 1 = C.size ∧
      ∃ T' : Fin t → ℕ, (∀ k, T' k < n + C'.size) ∧
        ∀ inp, Dom inp → inp.getD z false = c → ∀ k, W C' inp (T' k) = V k inp := by
  obtain ⟨j, hj, hzj⟩ : ∃ j < C.size, z ∈ rel (NestedCover.gateAt C j) := by
    by_contra hno
    push Not at hno
    obtain ⟨k, inp, inp', inp'', d1, d2, d3, hdiff, hzz, hv1, hv2⟩ := hdep
    obtain ⟨l1, _, _⟩ := hDom _ d1
    obtain ⟨l2, _, _⟩ := hDom _ d2
    obtain ⟨l3, _, _⟩ := hDom _ d3
    by_cases hTz : T k = z
    · apply hv2
      rw [← hV _ d1, ← hV _ d3, hTz, W_input C inp z (by omega), W_input C inp'' z (by omega), hzz]
    · apply hv1
      rw [← hV _ d1, ← hV _ d2]
      exact nodep n C hRB inp inp' l1 l2 z hdiff hno _ hTz
  obtain ⟨ρ, hρ, hfact⟩ := elim_fact n C hF hRB hn z hz c j hj hzj
  have hRB' : NestedCover.ReadsBack n (remC C n j ρ) := by
    intro k hk i hi
    change k < (remC C n j ρ).size at hk
    rw [remC_size] at hk
    rw [remC_gateAt C n j ρ k hk] at hi
    simp only [List.mem_map] at hi
    obtain ⟨i0, hi0, rfl⟩ := hi
    have hs : selR j k < C.size := by unfold selR; split <;> omega
    have := hRB _ hs i0 hi0
    unfold selR at this
    unfold psiR
    split_ifs at this ⊢ <;> omega
  refine ⟨remC C n j ρ, ?_, hRB', ?_, fun k => psiR n j ρ (T k), ?_, ?_⟩
  · intro g hg
    simp only [remC, List.mem_map, List.mem_range] at hg
    obtain ⟨k, hk, rfl⟩ := hg
    have hs : selR j k < C.size := by unfold selR; split <;> omega
    obtain ⟨h1, h2⟩ := hF _ (gateAt_mem C _ hs)
    exact ⟨h1, by simpa using h2⟩
  · rw [remC_size]; omega
  · intro k
    have := hT k
    rw [remC_size]; show psiR n j ρ (T k) < n + (C.size - 1); unfold psiR; split_ifs <;> omega
  · intro inp hd hzc k
    obtain ⟨hl, h0, h1⟩ := hDom _ hd
    rw [← hV _ hd k]
    apply sim n n C (remC C n j ρ) hRB hRB' inp inp hl hl (psiR n j ρ)
    · intro i hi
      have : psiR n j ρ i = i := by unfold psiR; rw [if_pos (by omega)]
      rw [this, W_input _ inp i (by omega)]
    · intro j' hj'
      by_cases hjj : j' = j
      · subst hjj
        left
        refine ⟨ρ, hρ, hfact inp hl h0 h1 hzc, ?_⟩
        unfold psiR; simp; omega
      · right
        refine ⟨if j' < j then j' else j' - 1, ?_, ?_, ?_⟩
        · rw [remC_size]; split_ifs <;> omega
        · unfold psiR; split_ifs <;> omega
        · rw [remC_gateAt C n j ρ _ (by split_ifs <;> omega)]
          have : selR j (if j' < j then j' else j' - 1) = j' := by
            unfold selR; split_ifs <;> omega
          rw [this]
    · intro i hi
      rw [remC_size]; unfold psiR; split_ifs <;> omega


def DomR (d h : ℕ) (c : ℕ → Bool) (r : ℕ) (L : List Bool) : Prop :=
  L.length = d + h + 2 ∧ L.getD (d + h + 2 - 2) false = false ∧
    L.getD (d + h + 2 - 1) false = true ∧ ∀ i < r, L.getD (d + i) false = c i

def DepR (d h : ℕ) (c : ℕ → Bool) (t : ℕ) (V : Fin t → List Bool → Bool) (r : ℕ) : Prop :=
  ∃ k L L' L'', DomR d h c r L ∧ DomR d h c r L' ∧ DomR d h c r L'' ∧
    (∀ i < d + h + 2, i ≠ d + r → L.getD i false = L'.getD i false) ∧
    L''.getD (d + r) false = L.getD (d + r) false ∧ V k L ≠ V k L' ∧ V k L ≠ V k L''

theorem iterate (d h : ℕ) (c : ℕ → Bool) (t : ℕ) (V : Fin t → List Bool → Bool) :
    ∀ k r, r + k = h → (∀ r', r ≤ r' → r' < h → DepR d h c t V r') →
    ∀ (C : Circuit), FanInTwo C → NestedCover.ReadsBack (d + h + 2) C →
    ∀ T : Fin t → ℕ, (∀ i, T i < d + h + 2 + C.size) →
    (∀ L, DomR d h c r L → ∀ i, W C L (T i) = V i L) →
    ∃ C' : Circuit, FanInTwo C' ∧ NestedCover.ReadsBack (d + h + 2) C' ∧ C'.size + k ≤ C.size ∧
      ∃ T' : Fin t → ℕ, (∀ i, T' i < d + h + 2 + C'.size) ∧
        ∀ L, DomR d h c h L → ∀ i, W C' L (T' i) = V i L := by
  intro k
  induction k with
  | zero =>
    intro r hr _ C hF hRB T hT hV
    refine ⟨C, hF, hRB, by omega, T, hT, ?_⟩
    have hrh : r = h := by omega
    rw [hrh] at hV; exact hV
  | succ k ih =>
    intro r hr hdep C hF hRB T hT hV
    obtain ⟨C1, hF1, hRB1, hs1, T1, hT1, hV1⟩ :=
      remove_step (d + h + 2) (by omega) C hF hRB t T hT (DomR d h c r)
        (fun L hL => ⟨hL.1, hL.2.1, hL.2.2.1⟩) V hV (d + r) (by omega) (c r)
        (hdep r le_rfl (by omega))
    obtain ⟨C2, hF2, hRB2, hs2, T2, hT2, hV2⟩ :=
      ih (r + 1) (by omega) (fun r' h1 h2 => hdep r' (by omega) h2) C1 hF1 hRB1 T1 hT1
        (fun L hL => hV1 L ⟨hL.1, hL.2.1, hL.2.2.1, fun i hi => hL.2.2.2 i (by omega)⟩
          (hL.2.2.2 r (by omega)))
    exact ⟨C2, hF2, hRB2, by omega, T2, hT2, hV2⟩

def psiF (d h : ℕ) (c : ℕ → Bool) (i : ℕ) : ℕ :=
  if i < d then i else if i < d + h then d + (if c (i - d) then 1 else 0) else i - h

def finC (d h : ℕ) (c : ℕ → Bool) (C : Circuit) : Circuit :=
  ⟨C.gates.map (fun g => ⟨g.op, g.inputs.map (psiF d h c)⟩), C.output⟩

theorem finC_size (d h : ℕ) (c : ℕ → Bool) (C : Circuit) : (finC d h c C).size = C.size := by
  simp [finC, Circuit.size]

theorem finC_gateAt (d h : ℕ) (c : ℕ → Bool) (C : Circuit) (k : ℕ) (hk : k < C.size) :
    NestedCover.gateAt (finC d h c C) k =
      ⟨(NestedCover.gateAt C k).op, (NestedCover.gateAt C k).inputs.map (psiF d h c)⟩ := by
  have hk' : k < C.gates.length := hk
  unfold NestedCover.gateAt
  rw [List.getD_eq_getElem _ _ (by simp [finC]; exact hk'), List.getD_eq_getElem _ _ hk']
  simp [finC]

theorem final_step (d h : ℕ) (c : ℕ → Bool) (C : Circuit) (hF : FanInTwo C)
    (hRB : NestedCover.ReadsBack (d + h + 2) C) :
    FanInTwo (finC d h c C) ∧ NestedCover.ReadsBack (d + 2) (finC d h c C) ∧
    ∀ L L2 : List Bool, DomR d h c h L → L2.length = d + 2 → L2.getD d false = false →
      L2.getD (d + 1) false = true → (∀ i < d, L2.getD i false = L.getD i false) →
      ∀ i, W (finC d h c C) L2 (psiF d h c i) = W C L i := by
  have hRB' : NestedCover.ReadsBack (d + 2) (finC d h c C) := by
    intro k hk i hi
    change k < (finC d h c C).size at hk
    rw [finC_size] at hk
    rw [finC_gateAt d h c C k hk] at hi
    simp only [List.mem_map] at hi
    obtain ⟨i0, hi0, rfl⟩ := hi
    have := hRB k hk i0 hi0
    unfold psiF
    split_ifs at this ⊢ <;> omega
  refine ⟨?_, hRB', ?_⟩
  · intro g hg
    simp only [finC, List.mem_map] at hg
    obtain ⟨g0, hg0, rfl⟩ := hg
    obtain ⟨h1, h2⟩ := hF _ hg0
    exact ⟨h1, by simpa using h2⟩
  · intro L L2 hL hl2 h20 h21 hx
    obtain ⟨hl, h0, h1, hq⟩ := hL
    apply sim (d + h + 2) (d + 2) C (finC d h c C) hRB hRB' L L2 hl hl2 (psiF d h c)
    · intro i hi
      by_cases hid : i < d
      · have : psiF d h c i = i := by unfold psiF; rw [if_pos hid]
        rw [this, W_input _ L2 i (by omega)]; exact hx i hid
      by_cases hih : i < d + h
      · have : psiF d h c i = d + (if c (i - d) then 1 else 0) := by
          unfold psiF; rw [if_neg hid, if_pos hih]
        rw [this, W_input _ L2 _ (by split <;> omega)]
        have hqi := hq (i - d) (by omega)
        rw [show d + (i - d) = i by omega] at hqi
        rw [hqi]
        cases c (i - d)
        · simpa using h20
        · simpa using h21
      · have : psiF d h c i = i - h := by unfold psiF; rw [if_neg hid, if_neg hih]
        rw [this, W_input _ L2 _ (by omega)]
        by_cases hlast : i = d + h + 2 - 1
        · rw [hlast, h1, show d + h + 2 - 1 - h = d + 1 by omega, h21]
        · rw [show i = d + h + 2 - 2 by omega, h0, show d + h + 2 - 2 - h = d by omega, h20]
    · intro j hj
      right
      refine ⟨j, by rw [finC_size]; exact hj, ?_, finC_gateAt d h c C j hj⟩
      unfold psiF; split_ifs <;> omega
    · intro i hi
      rw [finC_size]; unfold psiF; split_ifs <;> omega


def mk (d h : ℕ) (xf qf : ℕ → Bool) : List Bool :=
  List.ofFn (fun i : Fin (d + h + 2) =>
    if i.val < d then xf i.val else if i.val < d + h then qf (i.val - d) else decide (i.val = d + h + 1))

theorem mk_len (d h : ℕ) (xf qf : ℕ → Bool) : (mk d h xf qf).length = d + h + 2 := by
  simp [mk]

theorem mk_getD (d h : ℕ) (xf qf : ℕ → Bool) (i : ℕ) (hi : i < d + h + 2) :
    (mk d h xf qf).getD i false =
      if i < d then xf i else if i < d + h then qf (i - d) else decide (i = d + h + 1) := by
  rw [List.getD_eq_getElem _ _ (by rw [mk_len]; exact hi)]
  simp only [mk, List.getElem_ofFn]

theorem mk_dom (d h : ℕ) (c : ℕ → Bool) (r : ℕ) (hr : r ≤ h) (xf qf : ℕ → Bool)
    (hq : ∀ i < r, qf i = c i) : DomR d h c r (mk d h xf qf) := by
  refine ⟨mk_len _ _ _ _, ?_, ?_, ?_⟩
  · rw [mk_getD _ _ _ _ _ (by omega)]; simp
  · rw [mk_getD _ _ _ _ _ (by omega)]; simp; omega
  · intro i hi
    rw [mk_getD _ _ _ _ _ (by omega), if_neg (by omega), if_pos (by omega),
      show d + i - d = i by omega]
    exact hq i hi

def bsum (f : ℕ → Bool) (k : ℕ) : ℕ := ∑ i ∈ Finset.range k, if f i then 2 ^ i else 0

theorem bsum_succ (f : ℕ → Bool) (k : ℕ) :
    bsum f (k + 1) = bsum f k + (if f k then 2 ^ k else 0) := by
  unfold bsum; rw [Finset.sum_range_succ]

theorem bsum_lt (f : ℕ → Bool) (k : ℕ) : bsum f k < 2 ^ k := by
  induction k with
  | zero => simp [bsum]
  | succ k ih => rw [bsum_succ, pow_succ]; split <;> omega

theorem bsum_congr (f f' : ℕ → Bool) (k : ℕ) (h : ∀ i < k, f i = f' i) : bsum f k = bsum f' k := by
  unfold bsum
  apply Finset.sum_congr rfl
  intro i hi
  rw [h i (Finset.mem_range.mp hi)]

theorem bsum_bits (w k : ℕ) : bsum (fun i => w.testBit i) k = w % 2 ^ k := by
  induction k with
  | zero => simp [bsum, Nat.mod_one]
  | succ k ih =>
    rw [bsum_succ, ih, Nat.testBit_eq_decide_div_mod_eq, pow_succ, Nat.mod_mul, mul_comm]
    have : w / 2 ^ k % 2 = 0 ∨ w / 2 ^ k % 2 = 1 := Nat.mod_two_eq_zero_or_one _
    rcases this with h | h <;> simp [h]

theorem bsum_flip (f : ℕ → Bool) (k r : ℕ) (hr : r < k) :
    bsum (fun i => if i = r then !f r else f i) k ≠ bsum f k := by
  unfold bsum
  have hm : r ∈ Finset.range k := Finset.mem_range.mpr hr
  rw [← Finset.add_sum_erase _ _ hm, ← Finset.add_sum_erase _ _ hm]
  have : ∑ x ∈ (Finset.range k).erase r, (if (if x = r then !f r else f x) = true then 2 ^ x else 0) =
      ∑ x ∈ (Finset.range k).erase r, (if f x = true then 2 ^ x else 0) := by
    apply Finset.sum_congr rfl
    intro i hi
    rw [if_neg (Finset.ne_of_mem_erase hi)]
  rw [this]
  have hp : 0 < 2 ^ r := by positivity
  cases f r <;> simp

def pv (d : ℕ) (L : List Bool) (k : ℕ) : ℕ := bsum (fun i => L.getD (d + i) false) k

def xs (d : ℕ) (L : List Bool) : Fin d → Bool := fun i => L.getD i.val false

def tau (h g p : ℕ) : ℕ := g * 2 ^ h + (2 ^ h - 1 - p)

def Phi (d h t : ℕ) (G : Fin t → (Fin d → Bool) → Bool) (ht : 0 < t) (a j : ℕ)
    (L : List Bool) : Bool :=
  decide (2 * tau h (j / t) (pv d L h) + 2 ≤ a) ||
    (decide (a = 2 * tau h (j / t) (pv d L h) + 1) && G ⟨j % t, Nat.mod_lt _ ht⟩ (xs d L))

def jointP (w arity s : ℕ) (U : Fin arity → (Fin w → Bool) → Bool) : Prop :=
  ∃ D : Circuit, FanInTwo D ∧ NestedCover.ReadsBack (w+2) D ∧
    D.size ≤ s ∧ ∃ tap : Fin arity → Fin (w+2+D.size), ∀ j x,
      (D.wires (List.ofFn x ++ [false,true])).getD (tap j).val false = U j x

theorem list_eq (w : ℕ) (L : List Bool) (hl : L.length = w + 2) (h0 : L.getD w false = false)
    (h1 : L.getD (w + 1) false = true) :
    L = List.ofFn (fun i : Fin w => L.getD i.val false) ++ [false, true] := by
  apply List.ext_getElem
  · simp [hl]
  · intro i hi1 hi2
    rw [← List.getD_eq_getElem L false hi1]
    by_cases hiw : i < w
    · rw [List.getElem_append_left (by simpa using hiw)]
      simp
    · rw [List.getElem_append_right (by simpa using hiw)]
      have : i = w ∨ i = w + 1 := by omega
      rcases this with rfl | rfl
      · simpa using h0
      · simpa using h1

theorem ofFn_getD (d : ℕ) (x : Fin d → Bool) (i : ℕ) :
    (List.ofFn x ++ [false, true]).getD i false =
      if hi : i < d then x ⟨i, hi⟩ else decide (i = d + 1) := by
  by_cases hi : i < d
  · rw [dif_pos hi, List.getD_append _ _ _ _ (by simpa using hi)]
    rw [List.getD_eq_getElem _ _ (by simpa using hi)]; simp
  · rw [dif_neg hi, List.getD_append_right _ _ _ _ (by simpa using hi)]
    simp only [List.length_ofFn]
    have : i - d = 0 ∨ i - d = 1 ∨ 2 ≤ i - d := by omega
    rcases this with h | h | h
    · rw [h]; simp; omega
    · rw [h]; simp; omega
    · rw [List.getD_eq_default _ _ (by simpa using h)]; simp; omega


theorem two_vals {α : Type} (f : α → Bool) (x y : α) (h : f x ≠ f y) (β : Bool) :
    ∃ x' y', f x' = β ∧ f y' = !β := by
  by_cases hxβ : f x = β
  · refine ⟨x, y, hxβ, ?_⟩
    revert h hxβ; cases f x <;> cases f y <;> cases β <;> simp
  · refine ⟨y, x, ?_, ?_⟩ <;> revert h hxβ <;> cases f x <;> cases f y <;> cases β <;> simp

def xext (d : ℕ) (x : Fin d → Bool) (i : ℕ) : Bool := if hi : i < d then x ⟨i, hi⟩ else false

theorem pv_mk (d h : ℕ) (xf qf : ℕ → Bool) : pv d (mk d h xf qf) h = bsum qf h := by
  unfold pv
  apply bsum_congr
  intro i hi
  rw [mk_getD _ _ _ _ _ (by omega), if_neg (by omega), if_pos (by omega),
    show d + i - d = i by omega]

theorem xs_mk (d h : ℕ) (x : Fin d → Bool) (qf : ℕ → Bool) : xs d (mk d h (xext d x) qf) = x := by
  funext i
  unfold xs
  rw [mk_getD _ _ _ _ _ (by omega), if_pos i.isLt]
  simp [xext]

theorem idx_div (t g k : ℕ) (hk : k < t) : (g * t + k) / t = g := by
  rw [show g * t + k = k + t * g by ring, Nat.add_mul_div_left _ _ (by omega),
    Nat.div_eq_of_lt hk]; simp

theorem idx_mod (t g k : ℕ) (hk : k < t) : (g * t + k) % t = k := by
  rw [show g * t + k = k + t * g by ring, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hk]

theorem phi_mk (d h t : ℕ) (G : Fin t → (Fin d → Bool) → Bool) (ht : 0 < t) (a g : ℕ)
    (k : Fin t) (x : Fin d → Bool) (qf : ℕ → Bool) :
    Phi d h t G ht a (g * t + k.val) (mk d h (xext d x) qf) =
      (decide (2 * tau h g (bsum qf h) + 2 ≤ a) ||
        (decide (a = 2 * tau h g (bsum qf h) + 1) && G k x)) := by
  unfold Phi
  rw [pv_mk, xs_mk, idx_div t g k.val k.isLt]
  have : (⟨(g * t + k.val) % t, Nat.mod_lt _ ht⟩ : Fin t) = k := Fin.ext (idx_mod t g k.val k.isLt)
  rw [this]

theorem hard (d h t m b : ℕ) (ht : 0 < t) (G : Fin t → (Fin d → Bool) → Bool)
    (hG : ∀ j, ∃ x y, G j x ≠ G j y) (e : ℕ) (he : e < m * 2 ^ h) (hb : h ≤ b)
    (hj : jointP (d + h) (m * t) b
      (fun j y => Phi d h t G ht (2 * e + 1) j.val (List.ofFn y ++ [false, true]))) :
    jointP d t (b - h) G := by
  have hP : 0 < 2 ^ h := by positivity
  set P := 2 ^ h with hPdef
  set g := e / P with hg
  set r := e % P with hr
  have hrP : r < P := Nat.mod_lt _ hP
  have he' : e = g * P + r := by rw [hg, hr, mul_comm]; exact (Nat.div_add_mod e P).symm
  have hgm : g < m := by
    by_contra hc
    have : m * P ≤ g * P := Nat.mul_le_mul_right _ (by omega)
    omega
  set ws := P - 1 - r with hws
  set c : ℕ → Bool := fun i => ws.testBit i with hc
  have hbc : bsum c h = ws := by
    rw [hc, bsum_bits, Nat.mod_eq_of_lt (by omega)]
  have htau0 : tau h g ws = e := by unfold tau; rw [← hPdef]; omega
  obtain ⟨C, hF, hRB, hs, tap, htap⟩ := hj
  have hjlt : ∀ k : Fin t, g * t + k.val < m * t := by
    intro k
    have : (g + 1) * t ≤ m * t := Nat.mul_le_mul_right _ (by omega)
    have := k.isLt
    nlinarith
  let T : Fin t → ℕ := fun k => (tap ⟨g * t + k.val, hjlt k⟩).val
  let V : Fin t → List Bool → Bool := fun k L => Phi d h t G ht (2 * e + 1) (g * t + k.val) L
  have hT : ∀ k, T k < d + h + 2 + C.size := fun k => (tap _).isLt
  have hV0 : ∀ L, DomR d h c 0 L → ∀ k, W C L (T k) = V k L := by
    intro L hL k
    obtain ⟨hl, h0, h1, -⟩ := hL
    rw [show d + h + 2 - 2 = d + h by omega] at h0
    rw [show d + h + 2 - 1 = d + h + 1 by omega] at h1
    have hLe := list_eq (d + h) L hl h0 h1
    unfold W
    rw [hLe]
    exact htap _ _
  have hVmk : ∀ k x qf, V k (mk d h (xext d x) qf) =
      (decide (2 * tau h g (bsum qf h) + 2 ≤ 2 * e + 1) ||
        (decide (2 * e + 1 = 2 * tau h g (bsum qf h) + 1) && G k x)) :=
    fun k x qf => phi_mk d h t G ht _ g k x qf
  have hdep : ∀ r', 0 ≤ r' → r' < h → DepR d h c t V r' := by
    intro r' _ hr'
    let k0 : Fin t := ⟨0, ht⟩
    let c' : ℕ → Bool := fun i => if i = r' then !c r' else c i
    have hne : bsum c' h ≠ ws := hbc ▸ bsum_flip c h r' hr'
    have hlt' : bsum c' h < P := bsum_lt _ _
    have htau' : tau h g (bsum c' h) ≠ e := by unfold tau; rw [← hPdef]; omega
    have hβ : ∀ β : Bool, ∃ x y, G k0 x = β ∧ G k0 y = !β := by
      obtain ⟨x, y, hxy⟩ := hG k0
      exact two_vals (G k0) x y hxy
    obtain ⟨x, y, hx, hy⟩ := hβ (!decide (tau h g (bsum c' h) < e))
    refine ⟨k0, mk d h (xext d x) c, mk d h (xext d x) c', mk d h (xext d y) c,
      mk_dom _ _ _ _ (by omega) _ _ (fun _ _ => rfl),
      mk_dom _ _ _ _ (by omega) _ _ (fun i hi => by simp [c']; omega),
      mk_dom _ _ _ _ (by omega) _ _ (fun _ _ => rfl), ?_, ?_, ?_, ?_⟩
    · intro i hi hir
      rw [mk_getD _ _ _ _ _ hi, mk_getD _ _ _ _ _ hi]
      split_ifs with h1 h2
      · rfl
      · simp only [c']; rw [if_neg (by omega)]
      · rfl
    · rw [mk_getD _ _ _ _ _ (by omega), mk_getD _ _ _ _ _ (by omega)]
      simp [xext]
    · rw [hVmk, hVmk, hbc, htau0]
      simp only [hx]
      have h1 : ¬ (2 * tau h g (bsum c' h) + 2 ≤ 2 * e + 1) ↔ ¬ tau h g (bsum c' h) < e := by omega
      have h2 : ¬ (2 * e + 1 = 2 * tau h g (bsum c' h) + 1) := by omega
      by_cases hl : tau h g (bsum c' h) < e
      · simp [hl, h2]
      · simp [hl, h2]
        try omega
    · rw [hVmk, hVmk, hbc, htau0]
      simp [hx, hy]
  obtain ⟨C1, hF1, hRB1, hs1, T1, hT1, hV1⟩ :=
    iterate d h c t V h 0 (by omega) hdep C hF hRB T hT hV0
  obtain ⟨hF2, hRB2, hsim⟩ := final_step d h c C1 hF1 hRB1
  refine ⟨finC d h c C1, hF2, hRB2, by rw [finC_size]; omega,
    fun k => ⟨psiF d h c (T1 k), ?_⟩, ?_⟩
  · have := hT1 k
    rw [finC_size]; unfold psiF; split_ifs <;> omega
  · intro k x
    have hL := mk_dom d h c h le_rfl (xext d x) c (fun _ _ => rfl)
    have := hsim (mk d h (xext d x) c) (List.ofFn x ++ [false, true]) hL (by simp)
      (by rw [ofFn_getD]; simp) (by rw [ofFn_getD]; simp)
      (by
        intro i hi
        rw [ofFn_getD, mk_getD _ _ _ _ _ (by omega), dif_pos hi, if_pos hi]
        simp [xext, hi]) (T1 k)
    change W (finC d h c C1) _ _ = _
    rw [this, hV1 _ hL k, hVmk, hbc, htau0]
    simp


def prevw (n k : ℕ) : ℕ := if k = 0 then n - 1 else n + k - 1

def cmpGate (d n v k : ℕ) : Gate :=
  ⟨if v.testBit k then GateOp.and else GateOp.or, [d + k, prevw n k]⟩

def cmpC (d h v : ℕ) : Circuit := ⟨(List.range h).map (cmpGate d (d + h + 2) v), 0⟩

theorem cmpC_size (d h v : ℕ) : (cmpC d h v).size = h := by simp [cmpC, Circuit.size]

theorem cmpC_gateAt (d h v k : ℕ) (hk : k < h) :
    NestedCover.gateAt (cmpC d h v) k = cmpGate d (d + h + 2) v k := by
  unfold NestedCover.gateAt
  rw [List.getD_eq_getElem _ _ (by simp [cmpC]; exact hk)]
  simp [cmpC]

theorem cmpC_F (d h v : ℕ) : FanInTwo (cmpC d h v) := by
  intro g hg
  simp only [cmpC, List.mem_map, List.mem_range] at hg
  obtain ⟨k, _, rfl⟩ := hg
  refine ⟨?_, by simp [cmpGate]⟩
  simp only [cmpGate]
  split <;> simp

theorem cmpC_RB (d h v : ℕ) : NestedCover.ReadsBack (d + h + 2) (cmpC d h v) := by
  intro k hk i hi
  change k < (cmpC d h v).size at hk
  rw [cmpC_size] at hk
  rw [cmpC_gateAt d h v k hk] at hi
  simp only [cmpGate, List.mem_cons, List.not_mem_nil, or_false] at hi
  rcases hi with rfl | rfl
  · omega
  · unfold prevw; split <;> omega

theorem cmp_val (d h v : ℕ) (L : List Bool) (hl : L.length = d + h + 2)
    (h1 : L.getD (d + h + 2 - 1) false = true) :
    ∀ k ≤ h, W (cmpC d h v) L (prevw (d + h + 2) k) = decide (v % 2 ^ k ≤ pv d L k) := by
  intro k
  induction k with
  | zero =>
    intro _
    have hp0 : prevw (d + h + 2) 0 = d + h + 2 - 1 := by simp [prevw]
    rw [hp0, W_input _ L _ (by omega), h1]
    simp [pv, bsum, Nat.mod_one]
  | succ k ih =>
    intro hk
    have hpk : prevw (d + h + 2) (k + 1) = d + h + 2 + k := by unfold prevw; simp <;> omega
    rw [hpk, W_gate (d + h + 2) _ (cmpC_RB d h v) L hl k (by rw [cmpC_size]; omega),
      cmpC_gateAt d h v k (by omega)]
    simp only [cmpGate, List.map_cons, List.map_nil]
    rw [ih (by omega), W_input _ L (d + k) (by omega)]
    unfold pv
    rw [bsum_succ, pow_succ, Nat.mod_mul, Nat.testBit_eq_decide_div_mod_eq]
    have hA := bsum_lt (fun i => L.getD (d + i) false) k
    have hB : v % 2 ^ k < 2 ^ k := Nat.mod_lt _ (by positivity)
    generalize bsum (fun i => L.getD (d + i) false) k = A at hA ⊢
    generalize v % 2 ^ k = B at hB ⊢
    have : v / 2 ^ k % 2 = 0 ∨ v / 2 ^ k % 2 = 1 := Nat.mod_two_eq_zero_or_one _
    rcases this with hb | hb <;> rw [hb] <;> cases L.getD (d + k) false <;>
      simp [GateOp.eval] <;> omega

theorem phi_even (d h t : ℕ) (G : Fin t → (Fin d → Bool) → Bool) (ht : 0 < t) (e j : ℕ)
    (L : List Bool) :
    Phi d h t G ht (2 * e) j L = decide (tau h (j / t) (pv d L h) < e) := by
  unfold Phi
  have : ¬ (2 * e = 2 * tau h (j / t) (pv d L h) + 1) := by omega
  simp only [this, decide_false, Bool.false_and, Bool.or_false]
  apply decide_eq_decide.mpr
  omega

theorem easy (d h t m b : ℕ) (ht : 0 < t) (G : Fin t → (Fin d → Bool) → Bool)
    (e : ℕ) (he : e ≤ m * 2 ^ h) (hb : h ≤ b) :
    jointP (d + h) (m * t) b
      (fun j y => Phi d h t G ht (2 * e) j.val (List.ofFn y ++ [false, true])) := by
  have hP : 0 < 2 ^ h := by positivity
  set P := 2 ^ h with hPdef
  set g := e / P with hg
  set r := e % P with hr
  have hrP : r < P := Nat.mod_lt _ hP
  have he' : e = g * P + r := by rw [hg, hr, mul_comm]; exact (Nat.div_add_mod e P).symm
  set n := d + h + 2 with hn
  let tp : ℕ → ℕ := fun gj =>
    if gj < g then n - 1 else if g < gj then n - 2 else if r = 0 then n - 2 else prevw n h
  have htp : ∀ gj, tp gj < d + h + 2 + (cmpC d h (P - r)).size := by
    intro gj
    rw [cmpC_size]
    simp only [tp, prevw]
    split_ifs <;> omega
  refine ⟨cmpC d h (P - r), cmpC_F _ _ _, cmpC_RB _ _ _, by rw [cmpC_size]; exact hb,
    fun j => ⟨tp (j.val / t), htp _⟩, ?_⟩
  intro j y
  set L := List.ofFn y ++ [false, true] with hL
  have hl : L.length = n := by simp [hL, hn]
  have h0 : L.getD (n - 2) false = false := by
    rw [hL, ofFn_getD]; simp [hn] <;> omega
  have h1 : L.getD (n - 1) false = true := by
    rw [hL, ofFn_getD]; simp [hn] <;> omega
  show W (cmpC d h (P - r)) L (tp (j.val / t)) = Phi d h t G ht (2 * e) j.val L
  rw [phi_even]
  have hp : pv d L h < P := bsum_lt _ _
  generalize j.val / t = gj
  unfold tau
  rw [← hPdef]
  simp only [tp]
  by_cases hlt : gj < g
  · rw [if_pos hlt, W_input _ L _ (by omega), h1]
    have : (gj + 1) * P ≤ g * P := Nat.mul_le_mul_right _ hlt
    rw [add_mul, one_mul] at this
    symm; apply decide_eq_true; omega
  rw [if_neg hlt]
  by_cases hgt : g < gj
  · rw [if_pos hgt, W_input _ L _ (by omega), h0]
    have : (g + 1) * P ≤ gj * P := Nat.mul_le_mul_right _ hgt
    rw [add_mul, one_mul] at this
    symm; apply decide_eq_false; omega
  rw [if_neg hgt]
  have hge : gj = g := by omega
  subst hge
  by_cases hr0 : r = 0
  · rw [if_pos hr0, W_input _ L _ (by omega), h0]
    symm; apply decide_eq_false; omega
  rw [if_neg hr0, cmp_val d h (P - r) L hl h1 h le_rfl, ← hPdef, Nat.mod_eq_of_lt (by omega)]
  apply decide_eq_decide.mpr
  omega

theorem mono (d h t : ℕ) (G : Fin t → (Fin d → Bool) → Bool) (ht : 0 < t) (a c j : ℕ)
    (L : List Bool) (hac : a ≤ c) (hx : Phi d h t G ht a j L = true) :
    Phi d h t G ht c j L = true := by
  unfold Phi at hx ⊢
  simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hx ⊢
  rcases hx with hx | ⟨hx1, hx2⟩
  · left; omega
  · by_cases hc : c = a
    · right; exact ⟨by omega, hx2⟩
    · left; omega

end PEqualNP.Outside.L_lib_2400

theorem PEqualNP.Outside.L_lib_2400 :
letI : ∀ p : Prop, Decidable p := Classical.propDecidable
∀ (d h t m b : Nat), 0 < t → 0 < m → h ≤ b →
  let joint := fun (w arity s : Nat) (U : Fin arity → (Fin w → Bool) → Bool) =>
    ∃ D : PEqualNP.CircuitLowerBounds.Circuit,
      PEqualNP.MetaComplexity.FanInTwo D ∧ PEqualNP.MetaComplexity.NestedCover.ReadsBack (w+2) D ∧
      D.size ≤ s ∧ ∃ tap : Fin arity → Fin (w+2+D.size), ∀ j x,
        (D.wires (List.ofFn x ++ [false,true])).getD (tap j).val false = U j x
  ∀ G : Fin t → (Fin d → Bool) → Bool,
    (∀ j, ∃ x y, G j x ≠ G j y) → ¬ joint d t (b-h) G →
    let D := m * 2^h
    ∃ U : Fin (2*D+1) → Fin (m*t) → (Fin (d+h) → Bool) → Bool,
      (∀ a c, a ≤ c → ∀ j x, U a j x = true → U c j x = true) ∧
      (∀ a, joint (d+h) (m*t) b (U a) ↔ a.val % 2 = 0) := by
  intro d h t m b ht hm hhb joint G hG hhard D
  refine ⟨fun a j y => PEqualNP.Outside.L_lib_2400.Phi d h t G ht a.val j.val
    (List.ofFn y ++ [false, true]), ?_, ?_⟩
  · intro a c hac j x hx
    exact PEqualNP.Outside.L_lib_2400.mono d h t G ht a.val c.val j.val _ hac hx
  · intro a
    have ha := a.isLt
    constructor
    · intro hj
      by_contra hodd
      obtain ⟨e, he⟩ : ∃ e, a.val = 2 * e + 1 := ⟨a.val / 2, by omega⟩
      apply hhard
      have hj' : PEqualNP.Outside.L_lib_2400.jointP (d + h) (m * t) b
          (fun j y => PEqualNP.Outside.L_lib_2400.Phi d h t G ht a.val j.val
            (List.ofFn y ++ [false, true])) := hj
      rw [he] at hj'
      exact PEqualNP.Outside.L_lib_2400.hard d h t m b ht G hG e (by omega) hhb hj'
    · intro hev
      obtain ⟨e, he⟩ : ∃ e, a.val = 2 * e := ⟨a.val / 2, by omega⟩
      show PEqualNP.Outside.L_lib_2400.jointP (d + h) (m * t) b
          (fun j y => PEqualNP.Outside.L_lib_2400.Phi d h t G ht a.val j.val
            (List.ofFn y ++ [false, true]))
      rw [he]
      exact PEqualNP.Outside.L_lib_2400.easy d h t m b ht G e (by omega) hhb
