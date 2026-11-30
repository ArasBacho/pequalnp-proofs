import PEqualNP.Defs
import PEqualNP.Library.LRAT.LinkN2

namespace PEqualNP.Outside.V_meta_95476__k9.Helpers

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Library.LRAT
  PEqualNP.Library.LRAT.LinkN

def f_0 (x : Fin 7 → Bool) : Bool := (158839976905141199905517549644391874559 : ℕ).testBit (tableIndex x)
def f_1 (x : Fin 6 → Bool) : Bool := (6293595036912670591 : ℕ).testBit (tableIndex x)
def f_2 (x : Fin 5 → Bool) : Bool := (286331159 : ℕ).testBit (tableIndex x)
def f_3 (x : Fin 4 → Bool) : Bool := (4375 : ℕ).testBit (tableIndex x)
def f_4 (x : Fin 3 → Bool) : Bool := (23 : ℕ).testBit (tableIndex x)

def witness : Circuit := ⟨[⟨.or, [5, 6]⟩, ⟨.and, [0, 1]⟩, ⟨.or, [2, 3]⟩, ⟨.or, [4, 7]⟩, ⟨.and, [9, 10]⟩, ⟨.and, [2, 3]⟩, ⟨.or, [11, 12]⟩, ⟨.and, [8, 13]⟩, ⟨.not, [14]⟩], 15⟩

def okOp (g : Gate) : Bool :=
  match g.op with
  | .and | .or | .not => true
  | _ => false

theorem okOpSound (g : Gate) (ok : okOp g = true) : g.op = .and ∨ g.op = .or ∨ g.op = .not := by
  cases h : g.op <;> simp [okOp, h] at ok ⊢

abbrev WVal := Bool ⊕ ℕ

def evalWVal (w : List Bool) : WVal → Bool
  | .inl b => b
  | .inr idx => w.getD idx false

def extractWires : List WVal → List ℕ
  | [] => []
  | .inr idx :: rest => idx :: extractWires rest
  | .inl _ :: rest => extractWires rest

def hasConst (b : Bool) : List WVal → Bool
  | [] => false
  | .inl c :: rest => (c == b) || hasConst b rest
  | .inr _ :: rest => hasConst b rest

def usedInputs (g : Gate) : List ℕ :=
  match g.op with
  | .not => g.inputs.take 1
  | _ => g.inputs

def stepGate (n : ℕ) (acc : List Gate × List WVal) (g : Gate) : List Gate × List WVal :=
  let gs' := acc.1
  let m := acc.2
  let vs := g.inputs.map (fun u => m.getD u (.inl false))
  match g.op with
  | .not =>
    match vs.headD (.inl false) with
    | .inl b => (gs', m ++ [.inl (!b)])
    | .inr idx => (gs' ++ [⟨.not, [idx]⟩], m ++ [.inr (n + gs'.length)])
  | .and =>
    if hasConst false vs then (gs', m ++ [.inl false])
    else
      match extractWires vs with
      | [] => (gs', m ++ [.inl true])
      | [idx] => (gs', m ++ [.inr idx])
      | ws => (gs' ++ [⟨.and, ws⟩], m ++ [.inr (n + gs'.length)])
  | .or =>
    if hasConst true vs then (gs', m ++ [.inl true])
    else
      match extractWires vs with
      | [] => (gs', m ++ [.inl false])
      | [idx] => (gs', m ++ [.inr idx])
      | ws => (gs' ++ [⟨.or, ws⟩], m ++ [.inr (n + gs'.length)])
  | _ => (gs', m ++ [.inl false])

def initMap (n i : ℕ) (c : Bool) : List WVal :=
  (List.range (n + 1)).map fun k =>
    if k == i then .inl c else if k < i then .inr k else .inr (k - 1)

def insertBit {n : ℕ} (i : Fin (n + 1)) (c : Bool) (x : Fin n → Bool) : Fin (n + 1) → Bool :=
  fun k =>
    if h1 : k.val = i.val then c
    else if h2 : k.val < i.val then x ⟨k.val, by omega⟩
    else x ⟨k.val - 1, by omega⟩

theorem extractWires_length_le (vs : List WVal) : (extractWires vs).length ≤ vs.length := by
  induction vs with
  | nil => simp [extractWires]
  | cons v rest ih =>
    cases v <;> simp only [extractWires, List.length_cons] <;> omega

theorem extractWires_mem {vs : List WVal} {a : ℕ} (h : a ∈ extractWires vs) :
    .inr a ∈ vs := by
  induction vs with
  | nil => simp [extractWires] at h
  | cons v r ih =>
    cases v with
    | inl _ => simp only [extractWires] at h; exact List.mem_cons_of_mem _ (ih h)
    | inr idx =>
      simp only [extractWires, List.mem_cons] at h
      rcases h with rfl | hr
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (ih hr)

theorem extractWires_length_lt_of_const {vs : List WVal} {b : Bool} (hmem : .inl b ∈ vs) :
    (extractWires vs).length < vs.length := by
  induction vs with
  | nil => simp at hmem
  | cons v r ih =>
    rcases List.mem_cons.1 hmem with rfl | hr
    · simp only [extractWires, List.length_cons]
      have := extractWires_length_le r; omega
    · cases v <;> simp only [extractWires, List.length_cons] <;> have := ih hr <;> omega

theorem hasConst_false_and (w : List Bool) (vs : List WVal) :
    hasConst false vs = true → (vs.map (evalWVal w)).all id = false := by
  induction vs with
  | nil => intro h; simp [hasConst] at h
  | cons v rest ih =>
    cases v with
    | inl b =>
      cases b with
      | false => intro _; simp [evalWVal]
      | true =>
        intro h
        simp only [hasConst] at h
        simp only [List.map_cons, List.all_cons, evalWVal, id_eq, Bool.true_and]
        exact ih h
    | inr idx =>
      intro h
      simp only [hasConst] at h
      simp only [List.map_cons, List.all_cons, id_eq, ih h, Bool.and_false]

theorem extractWires_and (w : List Bool) (vs : List WVal) :
    hasConst false vs = false →
    (vs.map (evalWVal w)).all id = ((extractWires vs).map fun idx => w.getD idx false).all id := by
  induction vs with
  | nil => intro _; rfl
  | cons v rest ih =>
    cases v with
    | inl b =>
      cases b with
      | false => intro h; simp [hasConst] at h
      | true =>
        intro h
        simp only [hasConst] at h
        simp only [List.map_cons, List.all_cons, evalWVal, id_eq, Bool.true_and, extractWires]
        exact ih h
    | inr idx =>
      intro h
      simp only [hasConst] at h
      simp only [List.map_cons, List.all_cons, evalWVal, id_eq, extractWires, ih h]

theorem hasConst_true_or (w : List Bool) (vs : List WVal) :
    hasConst true vs = true → (vs.map (evalWVal w)).any id = true := by
  induction vs with
  | nil => intro h; simp [hasConst] at h
  | cons v rest ih =>
    cases v with
    | inl b =>
      cases b with
      | true => intro _; simp [evalWVal]
      | false =>
        intro h
        simp only [hasConst] at h
        simp only [List.map_cons, List.any_cons, evalWVal, id_eq, Bool.false_or]
        exact ih h
    | inr idx =>
      intro h
      simp only [hasConst] at h
      simp only [List.map_cons, List.any_cons, id_eq, ih h, Bool.or_true]

theorem extractWires_or (w : List Bool) (vs : List WVal) :
    hasConst true vs = false →
    (vs.map (evalWVal w)).any id = ((extractWires vs).map fun idx => w.getD idx false).any id := by
  induction vs with
  | nil => intro _; rfl
  | cons v rest ih =>
    cases v with
    | inl b =>
      cases b with
      | true => intro h; simp [hasConst] at h
      | false =>
        intro h
        simp only [hasConst] at h
        simp only [List.map_cons, List.any_cons, evalWVal, id_eq, Bool.false_or, extractWires]
        exact ih h
    | inr idx =>
      intro h
      simp only [hasConst] at h
      simp only [List.map_cons, List.any_cons, evalWVal, id_eq, extractWires, ih h]

theorem list_getD_append_right {α : Type} (l : List α) (a d : α) (k : ℕ) :
    (l ++ [a]).getD k d = if k < l.length then l.getD k d else if k = l.length then a else d := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_append]
  split_ifs with h1 h2
  · rfl
  · subst h2; simp
  · have hge : 1 ≤ k - l.length := by omega
    rw [List.getElem?_eq_none (by simp; omega)]
    rfl

theorem getD_of_lt_append {α : Type} (l : List α) (a d : α) (k : ℕ) (hk : k < l.length) :
    (l ++ [a]).getD k d = l.getD k d := by
  rw [list_getD_append_right]
  simp [hk]

theorem evalWVal_append (w : List Bool) (b : Bool) (v : WVal)
    (h : match v with | .inl _ => True | .inr idx => idx < w.length) :
    evalWVal (w ++ [b]) v = evalWVal w v := by
  cases v with
  | inl c => rfl
  | inr idx => exact getD_of_lt_append w b false idx h

def ValidMap (bound : ℕ) (m : List WVal) : Prop :=
  ∀ v ∈ m, match v with | .inl _ => True | .inr idx => idx < bound

def ValidGateOp (g : Gate) : Prop :=
  g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2

def SimInv (n : ℕ) (x : List Bool) (w : List Bool) (gs' : List Gate) (m : List WVal) : Prop :=
  (∀ g' ∈ gs', ValidGateOp g') ∧
  w.length = m.length ∧
  ValidMap (n + gs'.length) m ∧
  (∀ k, w.getD k false = evalWVal (Circuit.wires ⟨gs', 0⟩ x) (m.getD k (.inl false)))

theorem wires_length (gs : List Gate) (x : List Bool) :
    (Circuit.wires ⟨gs, 0⟩ x).length = x.length + gs.length := by
  unfold Circuit.wires
  dsimp
  induction gs using List.reverseRecOn with
  | nil => simp
  | append_singleton gs g ih =>
    rw [List.foldl_append]
    simp only [List.foldl_cons, List.foldl_nil, List.length_append, List.length_singleton, ih]
    omega

theorem wires_append_singleton (gs : List Gate) (g : Gate) (x : List Bool) :
    Circuit.wires ⟨gs ++ [g], 0⟩ x =
      let w := Circuit.wires ⟨gs, 0⟩ x
      w ++ [g.op.eval (g.inputs.map fun u => w.getD u false)] := by
  unfold Circuit.wires
  simp [List.foldl_append]

theorem validMap_mono {b1 b2 : ℕ} {m : List WVal} (hle : b1 ≤ b2) (h : ValidMap b1 m) : ValidMap b2 m := by
  intro v hv
  have := h v hv
  cases v with
  | inl _ => trivial
  | inr idx => omega

theorem getD_mem_or_const (m : List WVal) (k : ℕ) :
    m.getD k (.inl false) ∈ m ∨ m.getD k (.inl false) = .inl false := by
  by_cases hk : k < m.length
  · left
    rw [List.getD_eq_getElem _ _ hk]
    exact List.getElem_mem hk
  · right
    rw [List.getD_eq_default _ _ (by omega)]

theorem evalWVal_map_inputs (w w' : List Bool) (m : List WVal) (ins : List ℕ)
    (heq : ∀ k, w.getD k false = evalWVal w' (m.getD k (.inl false))) :
    ins.map (fun u => w.getD u false) = (ins.map fun u => m.getD u (.inl false)).map (evalWVal w') := by
  rw [List.map_map]
  apply List.map_congr_left
  intro u _
  exact heq u

theorem stepGate_len_le (n : ℕ) (acc : List Gate × List WVal) (g : Gate) :
    (stepGate n acc g).1.length ≤ acc.1.length + 1 := by
  unfold stepGate
  cases g.op <;> dsimp
  · split_ifs
    · simp
    · cases extractWires _ with
      | nil => simp
      | cons a tl => cases tl <;> simp
  · split_ifs
    · simp
    · cases extractWires _ with
      | nil => simp
      | cons a tl => cases tl <;> simp
  · cases List.headD _ _ <;> simp
  · simp
  · simp

theorem foldl_stepGate_len_le (n : ℕ) (gs : List Gate) (acc : List Gate × List WVal) :
    (gs.foldl (stepGate n) acc).1.length ≤ acc.1.length + gs.length := by
  induction gs generalizing acc with
  | nil => simp
  | cons g r ih =>
    simp only [List.foldl_cons, List.length_cons]
    have h1 := stepGate_len_le n acc g
    have h2 := ih (stepGate n acc g)
    omega

theorem stepGate_simInv (n : ℕ) (x : List Bool) (hx : x.length = n)
    (w : List Bool) (gs' : List Gate) (m : List WVal) (g : Gate)
    (hg : ValidGateOp g) (hinv : SimInv n x w gs' m) :
    let res := stepGate n (gs', m) g
    SimInv n x (w ++ [g.op.eval (g.inputs.map fun u => w.getD u false)]) res.1 res.2 := by
  rcases hinv with ⟨hfan, hwlen, hvm, heq⟩
  set w' := Circuit.wires ⟨gs', 0⟩ x
  have hw'len : w'.length = n + gs'.length := by rw [wires_length, hx]
  set vs := g.inputs.map (fun u => m.getD u (.inl false))
  have hmap : g.inputs.map (fun u => w.getD u false) = vs.map (evalWVal w') :=
    evalWVal_map_inputs w w' m g.inputs heq
  have hvm_vs : ∀ v ∈ vs, match v with | .inl _ => True | .inr idx => idx < n + gs'.length := by
    intro v hv
    rcases List.mem_map.1 hv with ⟨u, _, rfl⟩
    rcases getD_mem_or_const m u with hm | hc
    · exact hvm _ hm
    · rw [hc]; trivial
  have hsame : ∀ (vnew : WVal),
      (match vnew with | .inl _ => True | .inr idx => idx < n + gs'.length) →
      (evalWVal w' vnew = g.op.eval (g.inputs.map fun u => w.getD u false)) →
      SimInv n x (w ++ [g.op.eval (g.inputs.map fun u => w.getD u false)]) gs' (m ++ [vnew]) := by
    intro vnew hvnew heval
    refine ⟨hfan, by simp [hwlen], ?_, ?_⟩
    · intro v hv
      rcases List.mem_append.1 hv with hm | hs
      · exact hvm v hm
      · rw [List.mem_singleton.1 hs]; exact hvnew
    · intro k
      rw [list_getD_append_right, list_getD_append_right, hwlen]
      split_ifs with h1 h2
      · exact heq k
      · exact heval.symm
      · rfl
  have hemit : ∀ (gnew : Gate),
      ValidGateOp gnew →
      (gnew.op.eval (gnew.inputs.map fun u => w'.getD u false) = g.op.eval (g.inputs.map fun u => w.getD u false)) →
      SimInv n x (w ++ [g.op.eval (g.inputs.map fun u => w.getD u false)])
        (gs' ++ [gnew]) (m ++ [.inr (n + gs'.length)]) := by
    intro gnew hgnew heval
    refine ⟨?_, by simp [hwlen], ?_, ?_⟩
    · intro g0 hg0
      rcases List.mem_append.1 hg0 with h0 | h0
      · exact hfan g0 h0
      · rw [List.mem_singleton.1 h0]; exact hgnew
    · intro v hv
      rcases List.mem_append.1 hv with hm | hs
      · exact validMap_mono (by simp) hvm v hm
      · rw [List.mem_singleton.1 hs]; simp
    · intro k
      rw [wires_append_singleton, list_getD_append_right, list_getD_append_right, hwlen]
      split_ifs with h1 h2
      · rw [heq k]
        have hvk : match m.getD k (.inl false) with | .inl _ => True | .inr idx => idx < w'.length := by
          rw [hw'len]
          rcases getD_mem_or_const m k with hm | hc
          · exact hvm _ hm
          · rw [hc]; trivial
        exact (evalWVal_append w' _ _ hvk).symm
      · simp only [evalWVal]
        rw [list_getD_append_right, hw'len]
        have hnot : ¬ (n + gs'.length < n + gs'.length) := by omega
        simp only [hnot, ite_false, ite_true]
        exact heval.symm
      · rfl
  rcases hg with ⟨hop, hlen⟩
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hop
  rcases hop with hop | hop | hop
  · simp only [stepGate, hop]
    split_ifs with hcf
    · simpa [hop] using hsame (.inl false) trivial (by rw [hop, GateOp.eval, hmap]; exact (hasConst_false_and w' vs hcf).symm)
    · have hcf' : hasConst false vs = false := Bool.eq_false_iff.2 hcf
      have hev := extractWires_and w' vs hcf'
      have hwl : (extractWires vs).length ≤ 2 := by
        have := extractWires_length_le vs
        have : vs.length = g.inputs.length := List.length_map ..
        omega
      cases hws : extractWires vs with
      | nil =>
        simpa [hop] using hsame (.inl true) trivial (by rw [hop, GateOp.eval, hmap, hev, hws]; rfl)
      | cons a tl =>
        cases tl with
        | nil =>
          have ha : .inr a ∈ vs := extractWires_mem (by rw [hws]; exact List.mem_cons_self)
          have hal : a < n + gs'.length := hvm_vs (.inr a) ha
          simpa [hop] using hsame (.inr a) hal (by rw [hop, GateOp.eval, hmap, hev, hws]; simp [evalWVal])
        | cons b tl2 =>
          simpa [hop] using hemit ⟨.and, a :: b :: tl2⟩ ⟨by simp, by rw [← hws]; exact hwl⟩
            (by rw [hop, GateOp.eval, GateOp.eval, hmap, hev, hws])
  · simp only [stepGate, hop]
    split_ifs with hct
    · simpa [hop] using hsame (.inl true) trivial (by rw [hop, GateOp.eval, hmap]; exact (hasConst_true_or w' vs hct).symm)
    · have hct' : hasConst true vs = false := Bool.eq_false_iff.2 hct
      have hev := extractWires_or w' vs hct'
      have hwl : (extractWires vs).length ≤ 2 := by
        have := extractWires_length_le vs
        have : vs.length = g.inputs.length := List.length_map ..
        omega
      cases hws : extractWires vs with
      | nil =>
        simpa [hop] using hsame (.inl false) trivial (by rw [hop, GateOp.eval, hmap, hev, hws]; rfl)
      | cons a tl =>
        cases tl with
        | nil =>
          have ha : .inr a ∈ vs := extractWires_mem (by rw [hws]; exact List.mem_cons_self)
          have hal : a < n + gs'.length := hvm_vs (.inr a) ha
          simpa [hop] using hsame (.inr a) hal (by rw [hop, GateOp.eval, hmap, hev, hws]; simp [evalWVal])
        | cons b tl2 =>
          simpa [hop] using hemit ⟨.or, a :: b :: tl2⟩ ⟨by simp, by rw [← hws]; exact hwl⟩
            (by rw [hop, GateOp.eval, GateOp.eval, hmap, hev, hws])
  · simp only [stepGate, hop]
    cases hv : vs.headD (.inl false) with
    | inl b =>
      simpa [hop] using hsame (.inl (!b)) trivial (by
        rw [hop, GateOp.eval, hmap]
        cases hvs : vs with
        | nil => rw [hvs] at hv; simp [List.headD] at hv; subst hv; rfl
        | cons v r => rw [hvs] at hv; simp [List.headD] at hv; subst hv; rfl)
    | inr idx =>
      simpa [hop] using hemit ⟨.not, [idx]⟩ ⟨by simp, by simp⟩ (by
        rw [hop, GateOp.eval, GateOp.eval, hmap]
        cases hvs : vs with
        | nil => rw [hvs] at hv; simp [List.headD] at hv
        | cons v r => rw [hvs] at hv; simp [List.headD] at hv; subst hv; rfl)

theorem stepGate_map_append (n : ℕ) (acc : List Gate × List WVal) (g : Gate) :
    ∃ v, (stepGate n acc g).2 = acc.2 ++ [v] := by
  unfold stepGate
  cases g.op <;> dsimp
  · split_ifs
    · exact ⟨_, rfl⟩
    · cases extractWires _ with
      | nil => exact ⟨_, rfl⟩
      | cons a tl => cases tl <;> exact ⟨_, rfl⟩
  · split_ifs
    · exact ⟨_, rfl⟩
    · cases extractWires _ with
      | nil => exact ⟨_, rfl⟩
      | cons a tl => cases tl <;> exact ⟨_, rfl⟩
  · cases List.headD _ _ <;> exact ⟨_, rfl⟩
  · exact ⟨_, rfl⟩
  · exact ⟨_, rfl⟩

theorem stepGate_drops_of_const_in (n : ℕ) (gs' : List Gate) (m : List WVal) (g : Gate)
    (hg : ValidGateOp g) (u : ℕ) (hu : u ∈ usedInputs g) (b : Bool) (hm : m.getD u (.inl false) = .inl b) :
    (stepGate n (gs', m) g).1.length = gs'.length := by
  rcases hg with ⟨hop, hlen⟩
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hop
  rcases hop with hop | hop | hop
  · simp only [usedInputs, hop] at hu
    have hmem : .inl b ∈ g.inputs.map (fun v => m.getD v (.inl false)) :=
      List.mem_map.2 ⟨u, hu, hm⟩
    have hlt := extractWires_length_lt_of_const hmem
    have hle1 : (extractWires (g.inputs.map fun v => m.getD v (.inl false))).length ≤ 1 := by
      have : (g.inputs.map fun v => m.getD v (.inl false)).length = g.inputs.length := List.length_map ..
      omega
    simp only [stepGate, hop]
    split_ifs
    · rfl
    · cases hws : extractWires (g.inputs.map fun v => m.getD v (.inl false)) with
      | nil => rfl
      | cons a tl =>
        cases tl with
        | nil => rfl
        | cons b2 tl2 => rw [hws] at hle1; simp at hle1
  · simp only [usedInputs, hop] at hu
    have hmem : .inl b ∈ g.inputs.map (fun v => m.getD v (.inl false)) :=
      List.mem_map.2 ⟨u, hu, hm⟩
    have hlt := extractWires_length_lt_of_const hmem
    have hle1 : (extractWires (g.inputs.map fun v => m.getD v (.inl false))).length ≤ 1 := by
      have : (g.inputs.map fun v => m.getD v (.inl false)).length = g.inputs.length := List.length_map ..
      omega
    simp only [stepGate, hop]
    split_ifs
    · rfl
    · cases hws : extractWires (g.inputs.map fun v => m.getD v (.inl false)) with
      | nil => rfl
      | cons a tl =>
        cases tl with
        | nil => rfl
        | cons b2 tl2 => rw [hws] at hle1; simp at hle1
  · simp only [usedInputs, hop] at hu
    cases hgi : g.inputs with
    | nil => rw [hgi] at hu; simp at hu
    | cons a tl =>
      rw [hgi] at hu
      simp only [List.take, List.mem_singleton] at hu
      subst hu
      simp only [stepGate, hop, hgi, List.map_cons, List.headD_cons, hm]

theorem foldl_stepGate_inv (n : ℕ) (x : List Bool) (hx : x.length = n)
    (gs : List Gate) (hgs : ∀ g ∈ gs, ValidGateOp g)
    (w : List Bool) (gs' : List Gate) (m : List WVal)
    (hinv : SimInv n x w gs' m) :
    let res := gs.foldl (stepGate n) (gs', m)
    let wf := gs.foldl (fun w0 g => w0 ++ [g.op.eval (g.inputs.map fun u => w0.getD u false)]) w
    SimInv n x wf res.1 res.2 := by
  induction gs generalizing w gs' m with
  | nil => exact hinv
  | cons g rest ih =>
    have hg : ValidGateOp g := hgs g List.mem_cons_self
    have hrest : ∀ g0 ∈ rest, ValidGateOp g0 := fun g0 h0 => hgs g0 (List.mem_cons_of_mem _ h0)
    have h1 := stepGate_simInv n x hx w gs' m g hg hinv
    exact ih hrest _ (stepGate n (gs', m) g).1 (stepGate n (gs', m) g).2 h1

theorem foldl_stepGate_drops (n : ℕ) (gs : List Gate) (hgs : ∀ g ∈ gs, ValidGateOp g)
    (u : ℕ) (b : Bool) (gs' : List Gate) (m : List WVal)
    (hu : u < m.length) (hm : m.getD u (.inl false) = .inl b)
    (hused : ∃ g ∈ gs, u ∈ usedInputs g) :
    (gs.foldl (stepGate n) (gs', m)).1.length + 1 ≤ gs'.length + gs.length := by
  induction gs generalizing gs' m with
  | nil => rcases hused with ⟨g, hg, _⟩; simp at hg
  | cons g rest ih =>
    have hg : ValidGateOp g := hgs g List.mem_cons_self
    have hrest : ∀ g0 ∈ rest, ValidGateOp g0 := fun g0 h0 => hgs g0 (List.mem_cons_of_mem _ h0)
    obtain ⟨vnew, hvnew⟩ := stepGate_map_append n (gs', m) g
    have hstep_le : (stepGate n (gs', m) g).1.length ≤ gs'.length + 1 := stepGate_len_le n (gs', m) g
    rcases hused with ⟨g0, hg0, hu0⟩
    rcases List.mem_cons.1 hg0 with rfl | hmem
    · have hdrop := stepGate_drops_of_const_in n gs' m g0 hg u hu0 b hm
      have h2 := foldl_stepGate_len_le n rest (stepGate n (gs', m) g0)
      simp only [List.foldl_cons, List.length_cons]
      omega
    · have hu' : u < (stepGate n (gs', m) g).2.length := by rw [hvnew]; simp; omega
      have hm' : (stepGate n (gs', m) g).2.getD u (.inl false) = .inl b := by
        rw [hvnew, getD_of_lt_append _ _ _ u hu, hm]
      have h2 := ih hrest (stepGate n (gs', m) g).1 (stepGate n (gs', m) g).2 hu' hm' ⟨g0, hmem, hu0⟩
      simp only [Prod.mk.eta] at h2
      simp only [List.foldl_cons, List.length_cons]
      omega

theorem wires_eq_of_unused (i : ℕ) (gs : List Gate)
    (hunused : ∀ g ∈ gs, i ∉ usedInputs g)
    (w1 w2 : List Bool) (hlen : w1.length = w2.length) (hi : i < w1.length)
    (heq : ∀ k, k ≠ i → w1.getD k false = w2.getD k false) :
    let f1 := gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun u => w.getD u false)]) w1
    let f2 := gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun u => w.getD u false)]) w2
    ∀ k, k ≠ i → f1.getD k false = f2.getD k false := by
  induction gs generalizing w1 w2 with
  | nil => exact heq
  | cons g rest ih =>
    have hgi : i ∉ usedInputs g := hunused g List.mem_cons_self
    have hrest : ∀ g0 ∈ rest, i ∉ usedInputs g0 := fun g0 h0 => hunused g0 (List.mem_cons_of_mem _ h0)
    have hgeval : g.op.eval (g.inputs.map fun u => w1.getD u false) =
                  g.op.eval (g.inputs.map fun u => w2.getD u false) := by
      cases hop : g.op with
      | not =>
        simp only [usedInputs, hop] at hgi
        cases hgin : g.inputs with
        | nil => rfl
        | cons a tl =>
          rw [hgin] at hgi
          simp only [List.take, List.mem_singleton] at hgi
          simp only [GateOp.eval, List.map_cons, List.headD_cons, heq a (Ne.symm hgi)]
      | and =>
        simp only [usedInputs, hop] at hgi
        congr 1
        apply List.map_congr_left
        intro u hu
        exact heq u (fun h => hgi (h ▸ hu))
      | or =>
        simp only [usedInputs, hop] at hgi
        congr 1
        apply List.map_congr_left
        intro u hu
        exact heq u (fun h => hgi (h ▸ hu))
      | mod m =>
        simp only [usedInputs, hop] at hgi
        congr 1
        apply List.map_congr_left
        intro u hu
        exact heq u (fun h => hgi (h ▸ hu))
      | maj =>
        simp only [usedInputs, hop] at hgi
        congr 1
        apply List.map_congr_left
        intro u hu
        exact heq u (fun h => hgi (h ▸ hu))
    apply ih hrest
    · simp [hlen]
    · simp; omega
    · intro k hk
      rw [list_getD_append_right, list_getD_append_right, hlen, hgeval]
      split_ifs with h1 h2
      · exact heq k hk
      · rfl
      · rfl

theorem initMap_simInv (n : ℕ) (i : Fin (n + 1)) (c : Bool) (x : Fin n → Bool) :
    SimInv n (List.ofFn x) (List.ofFn (insertBit i c x)) [] (initMap n i.val c) := by
  refine ⟨by simp, by simp [initMap], ?_, ?_⟩
  · intro v hv
    rcases List.mem_map.1 hv with ⟨k, hk, rfl⟩
    have hkl : k < n + 1 := List.mem_range.1 hk
    dsimp
    split_ifs with h1 h2
    · trivial
    · simp; omega
    · simp at h1; simp; omega
  · intro k
    have hlen_x : (List.ofFn (insertBit i c x)).length = n + 1 := List.length_ofFn
    have hlen_m : (initMap n i.val c).length = n + 1 := by simp [initMap]
    by_cases hk : k < n + 1
    · rw [List.getD_eq_getElem _ _ (by omega), List.getD_eq_getElem _ _ (by omega)]
      simp only [List.getElem_ofFn, initMap, List.getElem_map, List.getElem_range, insertBit]
      by_cases h1 : k = i.val
      · simp [h1, evalWVal]
      · by_cases h2 : k < i.val
        · simp only [h1, h2, dite_false, dite_true, beq_iff_eq, ite_false, ite_true, evalWVal, Circuit.wires, List.foldl_nil]
          rw [List.getD_eq_getElem _ _ (by simp; omega)]
          simp
        · simp only [h1, h2, dite_false, beq_iff_eq, ite_false, evalWVal, Circuit.wires, List.foldl_nil]
          rw [List.getD_eq_getElem _ _ (by simp; omega)]
          simp
    · rw [List.getD_eq_default _ _ (by omega), List.getD_eq_default _ _ (by omega)]
      rfl

theorem size_ge_add_one_of_restrict {n : ℕ} (f : (Fin (n + 1) → Bool) → Bool)
    (i : Fin (n + 1)) (c : Bool)
    (hdep : ∃ x : Fin n → Bool, f (insertBit i false x) ≠ f (insertBit i true x))
    (hnc : ∃ x1 x2 : Fin n → Bool, f (insertBit i c x1) ≠ f (insertBit i c x2))
    (lb : ℕ)
    (hsub : ∀ t' : ℕ, HasCircuitSize n (fun x => f (insertBit i c x)) t' → lb ≤ t') :
    ∀ t : ℕ, HasCircuitSize (n + 1) f t → lb + 1 ≤ t := by
  rintro t ⟨C, hfan, hsz, hev⟩
  have hgs : ∀ g ∈ C.gates, ValidGateOp g := hfan
  set res := C.gates.foldl (stepGate n) ([], initMap n i.val c) with hres_def
  have hsim : ∀ x : Fin n → Bool,
      SimInv n (List.ofFn x) (C.wires (List.ofFn (insertBit i c x))) res.1 res.2 := by
    intro x
    have h := foldl_stepGate_inv n (List.ofFn x) List.length_ofFn C.gates hgs
      (List.ofFn (insertBit i c x)) [] (initMap n i.val c) (initMap_simInv n i c x)
    simpa [Circuit.wires, hres_def] using h
  cases hout : res.2.getD C.output (.inl false) with
  | inl b =>
    rcases hnc with ⟨x1, x2, hne⟩
    have h1 : f (insertBit i c x1) = b := by
      rw [← hev (insertBit i c x1), Circuit.eval, (hsim x1).2.2.2 C.output, hout]; rfl
    have h2 : f (insertBit i c x2) = b := by
      rw [← hev (insertBit i c x2), Circuit.eval, (hsim x2).2.2.2 C.output, hout]; rfl
    exact absurd (h1.trans h2.symm) hne
  | inr out' =>
    have hused : ∃ g ∈ C.gates, i.val ∈ usedInputs g := by
      by_contra hno
      push Not at hno
      have hout_ne : C.output ≠ i.val := by
        intro heq_out
        have hmi : (initMap n i.val c).getD i.val (.inl false) = .inl c := by
          rw [List.getD_eq_getElem _ _ (by simp [initMap]; omega)]
          simp [initMap]
        have hpres : ∀ (l : List Gate) (a : List Gate × List WVal),
            i.val < a.2.length → a.2.getD i.val (.inl false) = .inl c →
            (l.foldl (stepGate n) a).2.getD i.val (.inl false) = .inl c := by
          intro l
          induction l with
          | nil => intro a _ h; exact h
          | cons g r ih =>
            intro a hlt hm
            obtain ⟨v, hv⟩ := stepGate_map_append n a g
            apply ih
            · rw [hv]; simp; omega
            · rw [hv, getD_of_lt_append _ _ _ i.val hlt, hm]
        have hfin : res.2.getD i.val (.inl false) = .inl c :=
          hpres C.gates ([], initMap n i.val c) (by simp [initMap]; omega) hmi
        rw [← heq_out] at hfin
        rw [hfin] at hout
        cases hout
      rcases hdep with ⟨x0, hne⟩
      have h01 := wires_eq_of_unused i.val C.gates hno
        (List.ofFn (insertBit i false x0)) (List.ofFn (insertBit i true x0))
        (by simp) (by simp; omega) (by
          intro k hk
          by_cases hkn : k < n + 1
          · rw [List.getD_eq_getElem _ _ (by simp; omega), List.getD_eq_getElem _ _ (by simp; omega)]
            simp only [List.getElem_ofFn, insertBit, hk, dite_false]
          · rw [List.getD_eq_default _ _ (by simp; omega), List.getD_eq_default _ _ (by simp; omega)])
      have hsame_ev : C.eval (List.ofFn (insertBit i false x0)) = C.eval (List.ofFn (insertBit i true x0)) :=
        h01 C.output hout_ne
      rw [hev, hev] at hsame_ev
      exact hne hsame_ev
    have hmi : (initMap n i.val c).getD i.val (.inl false) = .inl c := by
      rw [List.getD_eq_getElem _ _ (by simp [initMap]; omega)]
      simp [initMap]
    have hdrop : res.1.length + 1 ≤ C.gates.length := by
      have h := foldl_stepGate_drops n C.gates hgs i.val c [] (initMap n i.val c)
        (by simp [initMap]; omega) hmi hused
      simpa [hres_def] using h
    have hC' : HasCircuitSize n (fun x => f (insertBit i c x)) res.1.length := by
      refine ⟨⟨res.1, out'⟩, (hsim (fun _ => false)).1, le_refl _, ?_⟩
      intro x
      dsimp only
      rw [← hev (insertBit i c x)]
      unfold Circuit.eval
      rw [(hsim x).2.2.2 C.output, hout]
      rfl
    have hlb := hsub res.1.length hC'
    have hsz' : C.gates.length ≤ t := hsz
    omega



theorem hasConst_of_mem {b : Bool} {vs : List WVal} (h : .inl b ∈ vs) : hasConst b vs = true := by
  induction vs with
  | nil => simp at h
  | cons v r ih =>
    rcases List.mem_cons.1 h with rfl | hr
    · simp [hasConst]
    · cases v <;> simp [hasConst, ih hr]

theorem foldl_stepGate_map_len (n : ℕ) (gs : List Gate) (a : List Gate × List WVal) :
    (gs.foldl (stepGate n) a).2.length = a.2.length + gs.length := by
  induction gs generalizing a with
  | nil => simp
  | cons g r ih =>
    obtain ⟨v, hv⟩ := stepGate_map_append n a g
    rw [List.foldl_cons, ih, hv, List.length_append, List.length_singleton, List.length_cons]
    omega

theorem foldl_stepGate_preserves_const (n : ℕ) (gs : List Gate) (a : List Gate × List WVal)
    (u : ℕ) (b : Bool) (hlt : u < a.2.length) (hm : a.2.getD u (.inl false) = .inl b) :
    (gs.foldl (stepGate n) a).2.getD u (.inl false) = .inl b := by
  induction gs generalizing a with
  | nil => exact hm
  | cons g r ih =>
    obtain ⟨v, hv⟩ := stepGate_map_append n a g
    apply ih
    · rw [hv]; simp; omega
    · rw [hv, getD_of_lt_append _ _ _ u hlt, hm]

theorem stepGate_const_out (n : ℕ) (gs' : List Gate) (m : List WVal) (g : Gate)
    (hg : ValidGateOp g) (u : ℕ) (hu : u ∈ usedInputs g) (c : Bool)
    (hm : m.getD u (.inl false) = .inl c)
    (hc : (g.op = .and → c = false) ∧ (g.op = .or → c = true)) :
    ∃ b1 : Bool, (stepGate n (gs', m) g).1 = gs' ∧ (stepGate n (gs', m) g).2 = m ++ [.inl b1] := by
  rcases hg with ⟨hop, _⟩
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hop
  rcases hop with hop | hop | hop
  · have hcf : c = false := hc.1 hop
    subst hcf
    simp only [usedInputs, hop] at hu
    have hmem : .inl false ∈ g.inputs.map (fun v => m.getD v (.inl false)) :=
      List.mem_map.2 ⟨u, hu, hm⟩
    have hhc : hasConst false (g.inputs.map fun v => m.getD v (.inl false)) = true :=
      hasConst_of_mem hmem
    exact ⟨false, by simp only [stepGate, hop, hhc, ↓reduceIte], by simp only [stepGate, hop, hhc, ↓reduceIte]⟩
  · have hct : c = true := hc.2 hop
    subst hct
    simp only [usedInputs, hop] at hu
    have hmem : .inl true ∈ g.inputs.map (fun v => m.getD v (.inl false)) :=
      List.mem_map.2 ⟨u, hu, hm⟩
    have hhc : hasConst true (g.inputs.map fun v => m.getD v (.inl false)) = true :=
      hasConst_of_mem hmem
    exact ⟨true, by simp only [stepGate, hop, hhc, ↓reduceIte], by simp only [stepGate, hop, hhc, ↓reduceIte]⟩
  · simp only [usedInputs, hop] at hu
    cases hgi : g.inputs with
    | nil => rw [hgi] at hu; simp at hu
    | cons a tl =>
      rw [hgi] at hu
      simp only [List.take, List.mem_singleton] at hu
      subst hu
      exact ⟨!c, by simp only [stepGate, hop, hgi, List.map_cons, List.headD_cons, hm], by simp only [stepGate, hop, hgi, List.map_cons, List.headD_cons, hm]⟩

theorem list_split_first_used (u : ℕ) (gs : List Gate) (h : ∃ g ∈ gs, u ∈ usedInputs g) :
    ∃ pre g post, gs = pre ++ g :: post ∧ (∀ g0 ∈ pre, u ∉ usedInputs g0) ∧ u ∈ usedInputs g := by
  induction gs with
  | nil => rcases h with ⟨g, hg, _⟩; simp at hg
  | cons g rest ih =>
    by_cases hgu : u ∈ usedInputs g
    · exact ⟨[], g, rest, rfl, by simp, hgu⟩
    · have hrest : ∃ g0 ∈ rest, u ∈ usedInputs g0 := by
        rcases h with ⟨g0, hg0, hu0⟩
        rcases List.mem_cons.1 hg0 with rfl | hr
        · exact absurd hu0 hgu
        · exact ⟨g0, hr, hu0⟩
      obtain ⟨pre, g1, post, hsplit, hpre, hg1⟩ := ih hrest
      refine ⟨g :: pre, g1, post, by simp [hsplit], ?_, hg1⟩
      intro g0 hg0
      rcases List.mem_cons.1 hg0 with rfl | hr
      · exact hgu
      · exact hpre g0 hr

theorem wires_eq_of_unused2 (u1 u2 : ℕ) (gs : List Gate)
    (hunused : ∀ g ∈ gs, u1 ∉ usedInputs g ∧ u2 ∉ usedInputs g)
    (w1 w2 : List Bool) (hlen : w1.length = w2.length)
    (heq : ∀ k, k ≠ u1 → k ≠ u2 → w1.getD k false = w2.getD k false) :
    let f1 := gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun u => w.getD u false)]) w1
    let f2 := gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun u => w.getD u false)]) w2
    ∀ k, k ≠ u1 → k ≠ u2 → f1.getD k false = f2.getD k false := by
  induction gs generalizing w1 w2 with
  | nil => exact heq
  | cons g rest ih =>
    have hgi := hunused g List.mem_cons_self
    have hrest : ∀ g0 ∈ rest, u1 ∉ usedInputs g0 ∧ u2 ∉ usedInputs g0 :=
      fun g0 h0 => hunused g0 (List.mem_cons_of_mem _ h0)
    have hgeval : g.op.eval (g.inputs.map fun u => w1.getD u false) =
                  g.op.eval (g.inputs.map fun u => w2.getD u false) := by
      cases hop : g.op with
      | not =>
        simp only [usedInputs, hop] at hgi
        cases hgin : g.inputs with
        | nil => rfl
        | cons a tl =>
          rw [hgin] at hgi
          simp only [List.take, List.mem_singleton] at hgi
          simp only [GateOp.eval, List.map_cons, List.headD_cons, heq a (Ne.symm hgi.1) (Ne.symm hgi.2)]
      | and =>
        simp only [usedInputs, hop] at hgi
        congr 1; apply List.map_congr_left; intro u hu
        exact heq u (fun h => hgi.1 (h ▸ hu)) (fun h => hgi.2 (h ▸ hu))
      | or =>
        simp only [usedInputs, hop] at hgi
        congr 1; apply List.map_congr_left; intro u hu
        exact heq u (fun h => hgi.1 (h ▸ hu)) (fun h => hgi.2 (h ▸ hu))
      | mod m =>
        simp only [usedInputs, hop] at hgi
        congr 1; apply List.map_congr_left; intro u hu
        exact heq u (fun h => hgi.1 (h ▸ hu)) (fun h => hgi.2 (h ▸ hu))
      | maj =>
        simp only [usedInputs, hop] at hgi
        congr 1; apply List.map_congr_left; intro u hu
        exact heq u (fun h => hgi.1 (h ▸ hu)) (fun h => hgi.2 (h ▸ hu))
    apply ih hrest
    · simp [hlen]
    · intro k hk1 hk2
      rw [list_getD_append_right, list_getD_append_right, hlen, hgeval]
      split_ifs with h1 h2
      · exact heq k hk1 hk2
      · rfl
      · rfl

theorem size_ge_add_two_of_restrict {n : ℕ} (f : (Fin (n + 1) → Bool) → Bool)
    (i : Fin (n + 1))
    (hdep : ∃ x : Fin n → Bool, f (insertBit i false x) ≠ f (insertBit i true x))
    (hnc0 : ∃ x1 x2 : Fin n → Bool, f (insertBit i false x1) ≠ f (insertBit i false x2))
    (hnc1 : ∃ x1 x2 : Fin n → Bool, f (insertBit i true x1) ≠ f (insertBit i true x2))
    (lb : ℕ)
    (hsub0 : ∀ t' : ℕ, HasCircuitSize n (fun x => f (insertBit i false x)) t' → lb ≤ t')
    (hsub1 : ∀ t' : ℕ, HasCircuitSize n (fun x => f (insertBit i true x)) t' → lb ≤ t') :
    ∀ t : ℕ, HasCircuitSize (n + 1) f t → lb + 2 ≤ t := by
  rintro t ⟨C, hfan, hsz, hev⟩
  have hgs : ∀ g ∈ C.gates, ValidGateOp g := hfan
  have hused : ∃ g ∈ C.gates, i.val ∈ usedInputs g := by
    by_contra hno
    push Not at hno
    have hout_ne : C.output ≠ i.val := by
      intro heq_out
      rcases hnc0 with ⟨x1, x2, hne⟩
      have hsim0 := foldl_stepGate_inv n (List.ofFn x1) List.length_ofFn C.gates hgs
        (List.ofFn (insertBit i false x1)) [] (initMap n i.val false) (initMap_simInv n i false x1)
      have hsim1 := foldl_stepGate_inv n (List.ofFn x2) List.length_ofFn C.gates hgs
        (List.ofFn (insertBit i false x2)) [] (initMap n i.val false) (initMap_simInv n i false x2)
      have hmi : (initMap n i.val false).getD i.val (.inl false) = .inl false := by
        rw [List.getD_eq_getElem _ _ (by simp [initMap]; omega)]; simp [initMap]
      have hfin := foldl_stepGate_preserves_const n C.gates ([], initMap n i.val false) i.val false (by simp [initMap]; omega) hmi
      have h1 : f (insertBit i false x1) = false := by
        rw [← hev (insertBit i false x1)]; unfold Circuit.eval Circuit.wires
        rw [hsim0.2.2.2 C.output, heq_out, hfin]; rfl
      have h2 : f (insertBit i false x2) = false := by
        rw [← hev (insertBit i false x2)]; unfold Circuit.eval Circuit.wires
        rw [hsim1.2.2.2 C.output, heq_out, hfin]; rfl
      exact hne (h1.trans h2.symm)
    rcases hdep with ⟨x0, hne⟩
    have h01 := wires_eq_of_unused i.val C.gates hno
      (List.ofFn (insertBit i false x0)) (List.ofFn (insertBit i true x0))
      (by simp) (by simp; omega) (by
        intro k hk
        by_cases hkn : k < n + 1
        · rw [List.getD_eq_getElem _ _ (by simp; omega), List.getD_eq_getElem _ _ (by simp; omega)]
          simp only [List.getElem_ofFn, insertBit, hk, dite_false]
        · rw [List.getD_eq_default _ _ (by simp; omega), List.getD_eq_default _ _ (by simp; omega)])
    have hsame_ev : C.eval (List.ofFn (insertBit i false x0)) = C.eval (List.ofFn (insertBit i true x0)) :=
      h01 C.output hout_ne
    rw [hev, hev] at hsame_ev
    exact hne hsame_ev
  obtain ⟨pre, g1, post, hsplit, hpre_un, hg1_u⟩ := list_split_first_used i.val C.gates hused
  let c : Bool := match g1.op with | .or => true | _ => false
  have hc_cond : (g1.op = .and → c = false) ∧ (g1.op = .or → c = true) := by
    cases hop : g1.op <;> simp [c, hop]
  have hnc_c : ∃ x1 x2 : Fin n → Bool, f (insertBit i c x1) ≠ f (insertBit i c x2) := by
    cases c with
    | false => exact hnc0
    | true => exact hnc1
  have hsub_c : ∀ t' : ℕ, HasCircuitSize n (fun x => f (insertBit i c x)) t' → lb ≤ t' := by
    cases c with
    | false => exact hsub0
    | true => exact hsub1
  set acc0 := pre.foldl (stepGate n) ([], initMap n i.val c) with hacc0_def
  set acc1 := stepGate n acc0 g1 with hacc1_def
  set res := post.foldl (stepGate n) acc1 with hres_def
  have hres_eq : C.gates.foldl (stepGate n) ([], initMap n i.val c) = res := by
    rw [hsplit, List.foldl_append, List.foldl_cons]
  have hsim : ∀ x : Fin n → Bool,
      SimInv n (List.ofFn x) (C.wires (List.ofFn (insertBit i c x))) res.1 res.2 := by
    intro x
    have h := foldl_stepGate_inv n (List.ofFn x) List.length_ofFn C.gates hgs
      (List.ofFn (insertBit i c x)) [] (initMap n i.val c) (initMap_simInv n i c x)
    simpa [Circuit.wires, hres_eq] using h
  have hmi : (initMap n i.val c).getD i.val (.inl false) = .inl c := by
    rw [List.getD_eq_getElem _ _ (by simp [initMap]; omega)]; simp [initMap]
  have hacc0_len : acc0.2.length = n + 1 + pre.length := by
    rw [hacc0_def, foldl_stepGate_map_len]; simp [initMap]
  have hacc0_i : acc0.2.getD i.val (.inl false) = .inl c :=
    foldl_stepGate_preserves_const n pre ([], initMap n i.val c) i.val c (by simp [initMap]; omega) hmi
  have hg1_v : ValidGateOp g1 := hgs g1 (by rw [hsplit]; simp)
  have hpost_v : ∀ g ∈ post, ValidGateOp g := fun g hg => hgs g (by rw [hsplit]; simp [hg])
  obtain ⟨b1, hacc1_g, hacc1_m⟩ := stepGate_const_out n acc0.1 acc0.2 g1 hg1_v i.val hg1_u c hacc0_i hc_cond
  have hacc1_len : acc1.2.length = n + 1 + pre.length + 1 := by
    rw [hacc1_def, hacc1_m, List.length_append, List.length_singleton, hacc0_len]
  have hacc1_i : acc1.2.getD i.val (.inl false) = .inl c := by
    rw [hacc1_def, hacc1_m, getD_of_lt_append _ _ _ i.val (by omega), hacc0_i]
  set w1 : ℕ := n + 1 + pre.length
  have hacc1_w1 : acc1.2.getD w1 (.inl false) = .inl b1 := by
    rw [hacc1_def, hacc1_m, list_getD_append_right]
    simp [hacc0_len, w1]
  cases hout : res.2.getD C.output (.inl false) with
  | inl b =>
    rcases hnc_c with ⟨x1, x2, hne⟩
    have h1 : f (insertBit i c x1) = b := by
      rw [← hev (insertBit i c x1), Circuit.eval, (hsim x1).2.2.2 C.output, hout]; rfl
    have h2 : f (insertBit i c x2) = b := by
      rw [← hev (insertBit i c x2), Circuit.eval, (hsim x2).2.2.2 C.output, hout]; rfl
    exact absurd (h1.trans h2.symm) hne
  | inr out' =>
    have hout_ne_i : C.output ≠ i.val := by
      intro heq_o
      have hfin := foldl_stepGate_preserves_const n post acc1 i.val c (by omega) hacc1_i
      rw [← hres_def, ← heq_o] at hfin; rw [hfin] at hout; cases hout
    have hout_ne_w1 : C.output ≠ w1 := by
      intro heq_o
      have hfin := foldl_stepGate_preserves_const n post acc1 w1 b1 (by omega) hacc1_w1
      rw [← hres_def, ← heq_o] at hfin; rw [hfin] at hout; cases hout
    have hpost_used : ∃ g2 ∈ post, i.val ∈ usedInputs g2 ∨ w1 ∈ usedInputs g2 := by
      by_contra hno
      push Not at hno
      rcases hdep with ⟨x0, hne⟩
      let w0_init := List.ofFn (insertBit i false x0)
      let w1_init := List.ofFn (insertBit i true x0)
      have hpre_eq := wires_eq_of_unused i.val pre hpre_un w0_init w1_init
        (by simp [w0_init, w1_init]) (by simp [w0_init]; omega) (by
          intro k hk
          by_cases hkn : k < n + 1
          · rw [List.getD_eq_getElem _ _ (by simp [w0_init]; omega), List.getD_eq_getElem _ _ (by simp [w1_init]; omega)]
            simp only [w0_init, w1_init, List.getElem_ofFn, insertBit, hk, dite_false]
          · rw [List.getD_eq_default _ _ (by simp [w0_init]; omega), List.getD_eq_default _ _ (by simp [w1_init]; omega)])
      let wf0 := pre.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun u => w.getD u false)]) w0_init
      let wf1 := pre.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun u => w.getD u false)]) w1_init
      have hlen_wf0 : wf0.length = w1 := by
        have := wires_length pre w0_init; simpa [Circuit.wires, wf0, w0_init, w1] using this
      have hlen_wf1 : wf1.length = w1 := by
        have := wires_length pre w1_init; simpa [Circuit.wires, wf1, w1_init, w1] using this
      let wg0 := wf0 ++ [g1.op.eval (g1.inputs.map fun u => wf0.getD u false)]
      let wg1 := wf1 ++ [g1.op.eval (g1.inputs.map fun u => wf1.getD u false)]
      have hwg_eq : ∀ k, k ≠ i.val → k ≠ w1 → wg0.getD k false = wg1.getD k false := by
        intro k hki hkw1
        simp only [wg0, wg1, list_getD_append_right, hlen_wf0, hlen_wf1, hkw1, ite_false]
        split_ifs
        · exact hpre_eq k hki
        · rfl
      have hpost_eq := wires_eq_of_unused2 i.val w1 post hno wg0 wg1 (by simp [wg0, wg1, hlen_wf0, hlen_wf1]) hwg_eq
      have hsame_ev : C.eval w0_init = C.eval w1_init := by
        unfold Circuit.eval Circuit.wires
        rw [hsplit, List.foldl_append, List.foldl_cons, List.foldl_append, List.foldl_cons]
        exact hpost_eq C.output hout_ne_i hout_ne_w1
      rw [hev, hev] at hsame_ev
      exact hne hsame_ev
    have hacc0_g_le : acc0.1.length ≤ pre.length := by
      have := foldl_stepGate_len_le n pre ([], initMap n i.val c)
      simpa [hacc0_def] using this
    have hacc1_g_le : acc1.1.length ≤ pre.length := by
      rw [hacc1_def, hacc1_g]; exact hacc0_g_le
    have hres_drop : res.1.length + 1 ≤ acc1.1.length + post.length := by
      rcases hpost_used with ⟨g2, hg2, hiu | hw1u⟩
      · exact foldl_stepGate_drops n post hpost_v i.val c acc1.1 acc1.2 (by omega) hacc1_i ⟨g2, hg2, hiu⟩
      · exact foldl_stepGate_drops n post hpost_v w1 b1 acc1.1 acc1.2 (by omega) hacc1_w1 ⟨g2, hg2, hw1u⟩
    have hlen_C : C.gates.length = pre.length + 1 + post.length := by
      rw [hsplit]; simp; omega
    have hC' : HasCircuitSize n (fun x => f (insertBit i c x)) res.1.length := by
      refine ⟨⟨res.1, out'⟩, (hsim (fun _ => false)).1, le_refl _, ?_⟩
      intro x
      dsimp only
      rw [← hev (insertBit i c x)]
      unfold Circuit.eval
      rw [(hsim x).2.2.2 C.output, hout]
      rfl
    have hlb := hsub_c res.1.length hC'
    have hsz' : C.gates.length ≤ t := hsz
    omega


theorem witnessFit : FanInTwo witness := by
  have legal : witness.gates.all (fun g => okOp g && decide (g.inputs.length ≤ 2)) = true := by
    decide +kernel
  intro g hg
  have passed := List.all_eq_true.mp legal g hg
  simp only [Bool.and_eq_true, decide_eq_true_eq] at passed
  exact ⟨by simpa only [Set.mem_insert_iff, Set.mem_singleton_iff] using okOpSound g passed.1, passed.2⟩

theorem upperHalf : HasCircuitSize 7 f_0 9 :=
  ⟨witness, witnessFit, by decide, by decide +kernel⟩

theorem f_3_eq_2_0 : (fun x : Fin 3 → Bool => f_3 (insertBit ⟨2, by omega⟩ false x)) = f_4 := by
  funext x
  revert x
  decide +kernel

theorem f_2_eq_2_0 : (fun x : Fin 4 → Bool => f_2 (insertBit ⟨2, by omega⟩ false x)) = f_3 := by
  funext x
  revert x
  decide +kernel

theorem f_1_eq_0_1 : (fun x : Fin 5 → Bool => f_1 (insertBit ⟨0, by omega⟩ true x)) = f_2 := by
  funext x
  revert x
  decide +kernel

theorem f_0_eq_0_1 : (fun x : Fin 6 → Bool => f_0 (insertBit ⟨0, by omega⟩ true x)) = f_1 := by
  funext x
  revert x
  decide +kernel

def F_lower_f_4_5 : List (List Nat) := LinkN.enc2 3 4 (LinkN.rowFun 3 f_4) (List.range (2 ^ 3))

def W_lower_f_4_5 : List Nat := [
0x16a0024e9a01140aac070b00082be978ada5ac468c00541ed547715a010d8a8895d6522cd944a964801cf6a0f1cc82063a0717c0018cb162ac5618f119a6000004b990067c15981d000561048060082be97804162f4457bc22fe4cc59b2870493d6c85000009d17a0c9502b06a0cfa5c00004b980067c15981c000559048060082b6968051ae1246884519e110000d41a4b56960092fe4a0be926000824c01782f4dfa9584419c01468b571aecb96a23d6fe494004ca05409d158d41a45ee950051aa1646884519e110698401aecba65b2c5b494d6a2385a48bc002314525e107180456096948061e61f47887c1ee1dc7a8765eca1d7a27e09800824a615df49c23a5d0008007d245094929262067303e2940061f618c7b85f1ea1787985d1e2170002001f0bbe938771ec0187aba31e6e8878ba15e89f80024a3346707c2061f467826d260ee3d8030f57463cdd10f1742bd13f04c004125423a02c4689cb19f2ec674ba99b2e83e6923a7a468c52a22a4748a51782400209e911c530288e90385272df89437d242ddc8797e0125f5ad17b6b23ed9a18165e0a59684b4fa11d2eada0b0b50232d3080b34170002f080104bbb9d88381525240c9166511a498929cc0d3a4a00826a7e09298423a5c5ea1e5778610008882539848a929140f9a4800826ba51f0e5824a9f3465e400252460118254ca234711d3d2300c3cc3e8f10f83e43c8f50ec3ddd22f650ebd13f04c0041254f9a12eee9a908fb66812d3ea304ac8a51a0006f8b496dcec9949308d20e4a4119251c404f489b89a00143e1cb1a566a68cbd19f2ec674ba99b2e8002764ca38846918ba6a4200413a1904a850003760500a966223a40ea8e199e40c2f48c0072374588aba8226e9c370030d6b08df99b37a6688f8c322e2f0000680d89b13a3c07904718bd1f58cc5c60a6d61092cd11c60161ba899c571870dc59c967702991800a1c6f8de1c07804768f0072374588aba8226e9c370030d6b088b8bc62d470003ba4ce9c139274994691cc3a670a9b03406c3786f9e011e2304728e8051aa0bc6982e1a20b46782c5988501200105746cbf93941e5e100940340028bcd1a04e95cd19424623a1178de45a351148c04442848d00722e2798fae663ab758dad4620aa4350031aecb814b2d0deb18cf97633a5d4cd97422a2ec898ba0009b03406c77499d382724e847a65118348e61d3385238c5a8e0051a212c698401aae7c67b9c5ac921692360008a1161781ac5f815d1b4a2b64280ce00a0a8008d56b634dac0d16ac35d970294a00950ab772180026522304c8b8bcd1a21edda8aa072b0804a01a001468ca122214246803919a30c5d613105521a80191da261bd751171c8454719131c4c7e8ba756449b5842665e601507a0f2745f80491f6741b59c98165f0299197d2705ec9b97926c001b1bc06a82c8031562b0690ce19a33d329cf068775438e01be378e61c25190342c0020af7322b5cc2b03dc0200000339a81c5f20013e00188b166a82c8031562b00108cd1875871cd124a1824700391ba2c45dd491575044dd3b1658c1b80186b5cc47c759191ca001e00680d89b0de1be3809d10731fa2eeace29a04502fc0006f780c5c8dd1600a34c170d105a33c160d56bcb310c8260020ae8a02542a8a4602221424680391913ec5d613105521a80191da261bd752756449b5842665e68048817e01247d9d06d672605978d765c0a596c0a64645c721151c644c710000d0eea871c037c6f0bc17a2f881a6537663d454208d400a34dcf0d173a33dce2d246c0006b1782f45f103228057450059c771a715c61c37167259d800a1c700df1bc0dc47689b9638a608d19422363007c8624508d91121b054d796984159a0bc0020040c5fe65398774c59770d5a24020ad90a2b2424ab908000571b1511,
0x14dcc3936b087814e836b39814c8c0050e791328ac4a82ac1b9e1550a7009e998d5a760ae9c8cfa6c8a46011a00e4544eb17582c41520680061ad61bc03448bcb922a2c28b6a5a4aa8ce954b3a050a818f72003a6d707f35b1f4824402b1034aac0715a0103d8030480043cea50f1a922c2991c672e3ed9a0d765c0a59695d6522cd9400764e12d478475000007a1561f093a760090989417b06e0d868d33a6c23c45889118239328ac4a848a936a7d321634c50407f011509005275eca017725c08c00824a8d7445a8d100a342db4cfb6c33adaccdb6a1ec01879d4a1e352426d4d1f350d160d34543248d0071eb531261ab48860c8b89e226271e12c9630b21dd2a5620a90ad0080d000ce339734acd47db342baca459b280d6b5025a8f22a33c002700dc1b133a6f23c5608e2509d893a54156230c6ea700415a09057821162d415b2025687e401000012ebc029f441823d050874122007b0061e223079885166ca003b275f4a657c2905eea21ae0fe000935272501f43d0adca81f0136a6d4409aa217b07e0009152704a49a3d6a628d7445a8d100a090008d0b6d33edb0ceb6b336da823a805ee1fc7b0061e752878d4909b520d2b351f6cd025a8f00092c04a454a03e1274ec49a8b5040f4a9600824a9508e9717d08d5de174002454a0128260f3a9400824a8c08e9717c0845de1700024549c128260f1a92018798751e21d07bbaf5ea9fc0024b0123e87c0f409b520030f11183cc428f50ec3ddd7afa532be1482f44fc132a304b4fa00100a0741091526a4e4a03e07d00949551c010475001253d2f70febd03c0f600c3cc2e8f10b8bbaa28f5a88001272454023e87c20741012926a4a099518030f30ea3c43a2f54f4120010474b83dc3000048a8042604a4943e87c0f45dd5140104951811d2e2f810cbbc2f00048a9382504c1eb510051a36e4685b899f6e0675b799b6dc6959a84d510bd8410004573b1268f9a860105780d15a031551d100800058b50166ca003b27006735aa8ee0012a0ada01011508110b0a64ad5008002ac5605920b013504028d706234c170d105a33c160001a8b36a002d1a0015665201aad7469b5a1aecb814b2d6ee438004ca05488c6717da7eeace29b445834c8d0072334f48ed3c22eea48aba8226e9d8d2d80009c0de1be380479e206fa7cea8e19b24143440006f788c6c8cd3d75871cdb24e1aa0018dbc40de4769e0092fed78beb5d2f6d70bcb5b302cbc004ca0543569d8092fed78be92c2f647cbc91e1a94cdc0a456fa8cc135380574e467d3645e379168d4454325148c023401c8b8d02334c18fae663ab758dad4630b34350030deb188a8bb2262e98bd1f0d2b253ab224e6c6d38b154dcc3936b086b83f9ad8fa2b40208ed1e23ece836b39302cbc6bb2e052cb4aeb2900ec9e05323382698df99b37a6680050e791328ac4a82acf09e053a000025d70053e800cf4209090818208d4a6809d190d3080b55202d246c0a51a8004508b1158d66b4d74030ce0574e40497f6bc5f5ae8d4a6e5ec9297924834422b7e472b511c0240026059782946a0026522e4568a1161589505581302aa7001058d3115f4bc56d2d00a7f5041272fc02505d352fad69af1022b40206900519f4d86bb2e2baca459b2800ec9c14a353024a4bd9252f24900022e4568a1160d09940a8ac4a82acdfc6a5370020ad2882547009d192d90a0b54222d207c0011422b0508b867d36486e009717e0120900097d6b45edac9796b00ad1b2d6098b4c200d2a6809e9998165e35d9702946a0011720b4568a26522c1a833a9a80105692012a385ae12d6a8451a0014000d619c35115a2c0500986953400a344288d3098b6526ad74880011622e1ac35067027a6601057b9915ae60001562b02c858009a64d40049f8564078004a82b682458d31,
0x12363248b89e22a2748989c630b21882a400099d3791c23c46115069ac401c8d8c923227c8b89e22a2748989c630b21882a40d000c35d6041157d00d42162d4004d5e458225158821f15347a87e5f0a417ba88099571289c049e6d9261ab38ce5c8ed1378554037d3e4eac8939b1b4e2c553730e4dac21332f36c0419af1026b83f8ad00823ece836b391f6cd0aeb29166ca20532337e6e4e09b037a6b800158a1cf22654ec950559e33c4ac34c18c0c823001c8d8d422e3408a8bb2262e98fae6636b518bac20009b13827445a4788e1562b082435d600082bc128ad040add022b53f68346e20b1a44600391b1a845c6811517644c5d31d5bac6d6a3175841a8018020001a6ae8073ec014fa0004ce9bd150086ba1b83626c4e09c91691e238d7db08b2160822af8072363508b8d02322f88a8bb2262e98dad462eb08350030d3575049f840c7b95901e56206858532166ca0001562b12a133a6f4541b83626c4e08b48f11c0135780391b1924646391713c4544e913138c616431054800133a6f2388a88f2080d357519b7c24409a9c17e72a8a8b09a20140aead0d5ab2684afa2f1bc8b46a22918046803919a30824fc2063dc014e8ab203cac40d0b0a64aacea008a8470cc011713c4544e9131383dc30200ab6c756eb1b5a8c5d613105521a80186954ae8140bbb30611801245a8867db499d6d066db3849518be0432ef0bc3d2ab35c1fcd6c7d3551dc568040f9aae719cb9a566a35d9715d6522cd9400764e12d478004a13b12724d0dc1b1362704e499e541562b047a6511c0995700497f21e5f48717b21a5e486376a40b36a002bab4356aca2f1bc8b46a2291808885091a00e605978d765c0a59691913e45c4f11513a44c4e00023c47188b1a62cc72650f51f0d740335a742802ad80519e1406884b1a61016c2515ac921692360008a11622e1ac35015d5aa7233dce22a2c20aa9d9a28665e5ad8d765c002650f51f0e85140066b4d75160d5ab34d46ad3b0574e467d36454584d100a342db46bb2e0528d4d296341421c004ec098be4ce19e334e8517228994d69ae8064583deac00a346dc8d0b7133edc0ceb6f336db8d2b350013b0260f9aae0105782515a0815ba0456a7ec0100000a7f5068904162207b0061e6234788845f6a557ca8c09000823d5540350858b506c0419af1022b402004d541f6cd0aeb29166ca003b27096a3c0024d9d81b83626c4e09c93395623c47265158950131272501e83e2ab53804f4cc6ad3b0574e467d3645e379168d44523008d00723227c8b89e22a2748989c63ab758dad462eb09882a9454584d100a0d400cd0b6d33edb034aa577660c7b00648a970ce95d336571ae0fe6b63e87987d1e21f0ad0085df49ce339734acd47db341aecb814b2d2baca5d02815eca00039d20009347a0f89d81303706c4d89c1392672ac4788e4ca2b12a100047aaa0187987d1e21f17b28008c00824d534442848d00722e2788a89d2262708cd1862eb09882a90d400c7bd520d2a94029fc4127e1001d377660daa8ee5680895901e556038ad00848b54505d411614c8e339734acd47db342baca459b2800ec9c25a8f00055a764a89945603706c4d89c13391e2389392804c49a3d07c009aa80187988d1ea218788841f21887b8601f6cd276b305f6a557ca8c09698977a5f0009112725044669100849aa600823a8009297d7b87f5dc180002084029342504c4883dea954f22e2788989c2334618bac1620a90340030d6b0de01a25ee1fcd100a495518d0b6d33edb0ceb6b336da8029fc4127e1031ee40074daa8ee5680895901e5620695580e2b40207b0061e752878d494175045853238ce5cd2b351f6cd0aeb29166ca003b27096a3c000f42ac3e1274ec9501312806e0d899d3611e49a47265158012916a88030d2b2435ac3,
0x159a871178de44c2d5120ab4442848d0074555892218322e2788a89d2262708cd6a63ab718c2c8628ad9892ad774a95882a40d000c35ade4a67287cd5738ce5d39b1b4dcc39353014d0be9332f36b83f8ad00809b5e48ed136c54448fb3a0dace47db34096cccaeb29166ca003b27814c8ce09c437e70cde9b800143a763c7790560ab0d69500ac3757a0a635002a0d12034c230d107233c190f600cb6128ad5480b45172cf44a8bc6f22616a890558f10c846803a2aac4bc536a4631a45c4f11513a44c4e119ad4c756e318590c515b3bc55cc4956b105483d4470f311a1a00186b5bcbed4d25037e1bebc1c672e9d5912736369b98726a6029a17d2665e6476bb8f976047d9d06d6723ed9a40a646704e21bf3866f4dc000a1d3b1e43c72b05586b02b09b5e5d51c338c8387291800e46dd9117752455d411374ec79751c13886fce19bd3840013a02b23cf208e06faf144c37bb3001438e01be3781348ed7700c3dc3b8f50ec3cc368f10c8bd13f2f34ecbc53684cadc8b928ad90a6835012b70482b00224b3442bc10bc1582ad0fcb1618082826a28a723529a02743234c230cf064b59242d5480b3d12acd4380aabab77ae82c5a82073d0804e6802000026b88f9a86014fa22d1a889055a2214246803a09acc8aab124832e918c6a4430645c4f11513a44c4e119ad4c6d69b18590ef95bbbc55cc4956bba54ac415224c3561a001bc2aa01ad6aa53394944e024e36a1beb49c672e9cd8da7162a9b98726d6109a980a685f499979b5c1fcd6c7d3551dc5680411dad0f12b091f6741b59c8fb66835d9702965a575948b365001d93c0a6466f4e11c13746fcdc800a1d3b0ab158951329e43c6aed5006ad3b59948014b2d001329bb2230555d4049812225fc8797d21c5ec8697921800100377ae94e013d331ab4ec15d396b83f9ad8fa2b402067d361aecb8aeb2900ec9c14a3500132915a2c2b12a0ab22845d5cc020ad0502bc12ab941aadd0220f130834482fd53cbed4a8004a0948583616c600c590f70935c9473a32d268805048004685b699f6d8675b599b6d411d402f910ebdc3f8f6ae0136b7a0ba826959a8fb66812d4c0002ac560592494a09487c2459d882126a2c49e026b88061ea1787885c5dc970230020935b479d4a000941290f8094935228fa0983dab80061e22107a87e1e61b47bbaf5f2a457ba885e69d80024d49e9247c0fa012136b78061ea1787885c5dc970230020935b47bd6c1e75287db34096a60004ec4103e12825249a9151784cadc018788941ea2397ea9e5f6a54002504a43e87b0f81e4126b6a967485c8d100a090008d0b6d33edb0ceb6b336da8d2b35096a6023a805ee1fc004ec41093517a500983deb629e5f82507800609000823a5c1ee18000245402130250fa4a43c87c0f45dd5aea1009a642c69895a010575948b36512a5a2a0818e8004f800632560ab3112335a9d51c33788306d918ac6c71708004e46f0df1c023c471e306fad2b858e8df4e6c6d289c038c02c3751338ae30e1b8b392cee05323001438e01be378f188ed680061bdd5069548c444f8004001b13386a384466b38061e22507b8901ea2397ea9e5f6a542400208e97079d4a5df49c26d641f350d2419748860d1556277cadddd2a54986ac3400378554035ad5418818025650df58d00d420134c858d314e6c6d38b154dcc39353014ccbcd299ca4a2701271b56c0418ad008789584e339723ece836b391f6cd025b332baca459b2800ec9e0532337a708e09ba37e6e4003c6a1cf226515895055904cec238462b300415f4bc56d2d000558ac20900c2c858004aca018788841ee2007a87e1e61b57ca915eea2179a7600093527a494123e87c04dac8eace29be45c3748d00722eea48aba8226e9d8e2e10009c8de1be380479e311c2301beb1807,
0x14b6810f0adab00012978d765c01d93829458ab80a80046289916cca4a21302524c48c9207d0f845268d279562b08a904ca815e352c88061e2230798851ea1d97d2925f0a257a27708c00824d8f0009312324809812927a514963e87c0f6b200187a87e1e61b4788645eea0d79a715e29a00024c48c9207d0f81ec126c780208ea2424a5f5f221d770600008042524449e131050f7b1c0385853255474c0400000a7d0019e8412201030774021807b0061ea1d87986d1e21917ba835e89f179a715e29a177a5f09000823a78000130252444989192424b1f43e1aeb5a00c2c8ac15673d635012b70482b002002000026990b17a22bde117f25c82843af851ce8cb4a2d484e06c58053e883047a091003d8030f50fc3cc368f10c8be94baf7506bcd38af14d012001047526e94b89796aa8bd252d90a033802b5c1fcd6c7d0d3080568040d765c575948b365001d93b7c460b49178001a132815251098129262464903e87c0d434693cab15895009514d8c000026a08033d082896a062425f80497b2566049197d240000bc37d6b4558ac0b200c011c0d8b00a33c280d3080b61252d245e09000827b12346c382b7648b86ea2c1a68ac6522817e89c5b225158468038d5b0845c5e11516244c53119b0ac7170b1a5b0c656831658cc555f31356ad707f35b1f45680406e0061a6c18d765c0a59695d65201d9386b5ce001e4a742b047933cec9501b134a6b4d89bd382729945588e58a00a34c230cf064b551dacf4400011222a1ac3406a027b12014678501a212c698401ab4ec6bb2e996cb16c24a5ac90415a375a48bc0022945a8bcc020604b6200082548209d14ad7096b401c80044c8b41402a1a361c030f11183cc428f70ee3d43b2fa524be144af44ee00127a514968187d0f808f61800009762014fa0033d08246420617a0018b86f00cd69aeb18233614000053e800cf42091908185e91800e46dd900975c0aa9d9171780026506f23c4488a11c62e019ad35d630356c20061ee1dc7a8761e61b4788645e89f979a765e29b426002093609259a2782b058b0c045145023a5c40e7a0010005df49c029f441212100d42012eb96aa400554ecbeb5d2f6d70bcb5b1a96047cd434623a1130b54482ad110a123401d155624986ad2419748c635221836b83f9ad8fa22e2788a89d226270ad0082335a8e339734acd47db34096ccc6bb2e052cb4aeb2900ec9d8fae5784b258c2c877cadd8a2b6778ab9892ad774a95882a40009a535bc94e8560ab2674de9b08f4ec9952a08e069b06028d195a3424fccf93e33a4f4cd93c73e9edcc261000bb922a4a40069114849b04014698461a20e4678325aa90168a2e59e8941500104e95812a145b560166d4000088d180284568946b2271a9604028d30b03442b8cf0ac0006b0d45b560093b7e47a824fc2b203c2c2992d5a5834c2917e012022a12d949a5f48717b21a5e486026002802ba376a400950a22f1bc8885091a00e8aab111713c4544e913138466b531d5b8c61643105481a00186b5bc1bebf2cda803569da756449cd8da6e61c9997995a010476be02baf6f1abb11f6741b59c98165e35d9702965a575948b3651029918009d943a654a82b0559e457f75470ce320e1ca4600391bafa45dd491575044dd3b1e5d4704e21bf3866f4e10004e84788e3c80df5f9d59c53908c0738000def218f91bafaba98f8e94eac89299ca38c02c3751338ae30e1b8b392cee05323382710df9c337a7080050e790476be1ca4a43a4e33ac63cba88e5784eac883757a23ecea0532300143a763c72b05586b4a87900aebd8981ec0190720d1ea258798951e22515c02915c0117ea9e15a09024002162d4023a5c56c808010005df49c04bae00a7d106053412121008301a8014698461a20e4678325b09456aa405a28b967a25,
0x11ef6896d58059b5008fb3a0dace605323000819074ec41480404d0e4040a06b0d441a0aed280722e2f08a8b12262988dbb2232ec58b2c662aaf989ab50009a535a6c0120ac8f11c0df692c824d1989245c24715cc656831557cc4d5aa4e36a3e6abbc4a7c3ed9a04b6669c58aa6e61c9a980a685f4940dfa4a3427180584daeef1ab43c0a3c1ba899c571870dc59c17146fdc49bd7113b5a49c967647d9d40a646002870f623b68c010494be11d2f245b341bad0a2d492b5acf8d1b3ce60a11a2014685b6a6d6109a980a685f499979a22436b36a004d75e67db619d6d666db511f6746959a84b66702991afd12ebe8482f50eebc433aee0c00010320e9d94390102841a3586a009414804158f7b45569178de4523008d0072323708b8d022a2ec898ba63ab758dad462eb08350030d368139b1b4e2c553730e4dac21353014d0be9332f346296d1121b23b6756d58059b5008fb3a0dace6053230014390102841a358158d44581bad0d8144c2d5120ab23401d155622322a48b89e22a2748989c628ad9892ad620a90002694d680933a6f1ac47911a300503508e069b400146984c19e128000d61a83416b59f00e46c5a91915245c4f11513a44c4e31456cc4956b105481a00186b5aaf10db1c672e93946ba22d46880511db3a1becd1a16da9c58aa6d6109a980a685f499979a444be3d80304800411ece0f9aae47d9d06d67212d99c0a6468b12422745c694a199f27c6749e99b2783ec318f50bc3cc2e8f10b8b5c25ad00720017e2f45e0e650720d098bbd0100905743a762fb1a367a899c17146fdc49bd7100028706e23b676899c17146fdc49bd710472cd86fb349d5912736369c58aa6d6109a980a685f49997991f6741b59cc0a64694d4da4b4ee91d32a444bc0017e2f45e0e65778090573b10750e41a8b423d9c00e4646e11b1a845c5431d5bac6d6a3125644545d9131741a801b17a3e1a5573c9392f04d0bbd31a719cb8009d8949252464d29b10727423c1b13827245a8343711cb3601c8b8bc22a2c4898a623a2908dbb2232ec58b2c662aaf989ab5622ab0002674d29ad360090564792286fb3400825a86092a0c23a82000bdc263a14996669d82b75c002650091ab6629d82b436b34178d4b2c88ca12010c0e65302ef4be12001047b288a0ac8f6b20e7ac69a272c9346624917091c572451483e6ab91b756c656831557cc4d5ab11558948e4a5037e938daa4a3427180584daeef1ab43c4a7cf028f06ea26715c61c3716705c51bf7126f5c411cb149d5912736369c58aa6e61c9b58426a6029a17d2665e6d707f35b1f4568043c8afe7259d91f6741b59c8fb66812d9995d6522cd9400764f02991800a1d3b2544ca2b055acb8875f0a39d19694164b8bf00970362cbdb572f2d5916a412fa4816b84b1a1631be23004800413d9505686c029f44565891395244a529ae0fe6b63e9048802b402166d40302cbc6bb2e2baca459b2800ec9dd0a845eea0dcea727369a414a1a0008892884c094931232481f43e254229994558ac1a309293c7b8d4b2c0e4685895a28a400226448359150d404f6551e026002dfa9597b6ae5e5ab025482b5c258d0b268acb13a15040ad2daf6100b6ac00b16a0820fa004000356c9009a8200cf42302f28b0b4b5c1fcd6c7d20e12e8284395a0103dac8206b0c605978d765c0a59695d6522cd9400764ee994e2fc536e89452f851200129a4b4a21302524c48c9207d0f845268d27cca2b12a0ab047b28ee8560042f54ac57bc22f2d54670052fe4a0698466fe8f16aa3b2b40201300104b630c0b2f1aecb8aeb29166ca014a3e0009442604a498919240fa1f08a4d1a4f2ac561154ca054824584a81a8342c9d3b05696d6d05a00132907a311ab648028cf7845fc8e0d308cb551db7b45409800825b18346c382b,
0x109468e6506f624c518bb186364798e8d4b6c00004bb10067e8029e2414345028b40001bd8a0066b2d798d919b6a00412daf04f62468d87056ec9170dd45834d158ca4502fd138b644a2b00006f624c518bb18636c746b0281a846eda000006808029d841836d018aa000c75892b655a01804119b676bd170dd4502fc0031763a350680d604a46ed923a6fc4996a0462f8024690052f24c0bf92d2f64ac6785070492d6c24a7009081200104f62468d8705686d171714585a51596244e5491294a446509d2297744a39d0a8473a9c9cda697329802400208ea257d88f5f221d06a024167e80100000a7615b8245580405600415ed3501db00136b966d40162d3cc0b2f1aecb814b2d166ca003b276be405ac0f56ae3c5290e94a037d270d549a331250c14922e1238ae48a29000310624c518bb18636c758f9561f03ea541591ee130251a39943508edb1468df4902d30805f0048d200a5ec8c97f22c5e4890cf064ded15379442b3d10026002096d78d1b0e89ca939d4e00ad2da302f28b8b8a2c2d28a0aca25294bc8383a6538e9149ba2514e793c39b4ce810f1046004010002dab00605978d765c0a5968494d000ceb2f00d0001ab00800cd642604a1ee93d28a5349691a651a31a892101db000a33c280d3080b61252d245e00117a291ac35068025b5e97d7706009000823d8640e7bd001d35600655580d15c01056b98000558590b01ee93d28a4b1f03e82504c488026d70a448963988aac49c6d4e300b1ed68c26d777894f83751338ae30e1b8b382e28dfb8937ae208e5ac05769507a1341882505a0140e7bd019dd40074c6ad98010d2d3ab224e6c6d38b154dcc3936b084d4c05342fa4ccbcd5c02856e0915a0205600615601055603056004162d3857b4c392cec8fb3a0dace425b331aecb814b2d166ca20532300143a654ec95055ed680104f62412d881a361d170dd45834d158ca4502fd138b644a2b08d00722e2f08a8b12262988cbb1638b858d2d8632b418b2c662aaf989ab50dd6ac6ad3b302cbc6bb2e052cb40006c99499e7627440483534a6b4d89bd382720124790302a2396b0030f30da3c4320f5a98bcd3b2f14da93cdb04cae0f1569b1a1a83ded522c488944e02d6b3ef1d6e31c1bc34419a2e49cb3911253394e089a37922a5f804bc95ca5f48717b21a5e48631e1d009800a30b023e6a1b76a400950a22616a89055a2214246803a2aac4930d5a4832e918c6a443064645491713c44c4e3c2592ef95bb1456cef15731255aee952b105481a00186bb52456d32cda803569d9c672e3ed9a04b666605978d765c0a5968004d81b2652694d699d3791e9d80a93a2724e00250120d2381bad580209aebc24a9508e9957d0905e219c000094048352384a4a03ded5002092a5423a6509a9917d0905e219d770601ed6a07ad4c4986ad24197784b35df2bb6323258a8b54568e113a2648c6356883819c0156ad2c778ac9898ab1a6148688515b293112a1e48860dc11346f2454bf009774aa4be9382f64dcbc936622285c2a554468501200104e959001d34623a1178de4523015580c23401c560044a6729289c049e6d9259a22323708b8d02262e85881215e0456d58059b500e3397096ccc59b28952c91e4ae763eb99e3ade63ab75e2ad5636b51e0ac362eb09561dc00e76c0026c4e09c93a11e41a470150284ce601348d61a89bd35cec0128088a06bb520187c8791e61b4788645e89f979a765e29b4265a71f6cd0004ec48a9492824d48e925252281e83dad45701f355c7db34096a60004ec48a9492824d1ec132d38030d6b0834aa462c2ed8889d00099d3606c0dc456d30072323708d8d422e3408a8bb2262e9165a163ab758dad462eb08350030df69034da04e6c6d38b154dcc3936b084d4c05342fa4ccbcd18a5b44486c8eda3,
0x10d57280186fad21a55bbc737eefccba515349253b2fa120bc83820c40c810f10006b2d847b84d38e9ad391bc37c7008f11c0d81a802dc9308eecbf9c2b8c806e29c672e9b5842665e6aac060ac008476bb9c17026fdc01bd6fe2c5a78af69a1b59c8b365001d93ca964d0299195d1eed607ab551da000ac808a1c136762452337200186b5a81a55b31a1a4c5459a0a400814f32b5042ab80a8ae0082b5cc008b8c70dc1118b84476ce8b169e1bedc158b2e9d5912736369c58aa6e61c9b58426a6029a17d2665e668805157b5a3e6ab9a16da67db619d6d666db511f6741b59c9a566a3ed9a04b6662cd9440a646002654ec9514387b84cb8e000029ea0067a5038be62eb08355674037155801855603056004162d3c57b4d166ca003b276b43e5aa8ed0012a0ac9c20d899d36119011718000053a200ce60006a8aa803008403714212d346e8a05fa0617ac5ae18002f4358bc17c2320ac6a91bb89451148c040e2f8001192f4358159782f846d8b5c331aef1592474cce6ca4b1315689512ace06c808ec046004010000494f400cfd2f40f082826a06a28b592424b3448b46a229180c6d6a3c1586c5d6106a0061a6e082aa765f5ae97b6b85e5ad8d4b80adc122af028ab0082ab0182b0020af69a026df2221424680391713cc42dd915b4c44edd06fb70688050f9aae719cb9a16da67db619d6d666db50b169e6959a8fb66812d998d765c2cd9400764ed8884b6020ad7c80b551da000ab4a82b29d2652694ce9bc8e11e4e53b03626c4e03dd3584c2317096e3c6380c706f250ad88b928ad90a683501002000014ec20909080c1b2d5480b3d12a4c35689055a2aac4719cbbc2592c49568004d299d3791c23c4615680800cad86a82b4e53b07b84c2361a6e0d746ed48015a5b40274402000461604019de44c2d5120ab4081bd795bd4555898a2b6624ab4340030d76fc12a145b560166d401aecb814b2d0009c1362720dc1b134a6b4ce9bc8e11e23071cd184c0949d08d8f755c020034ca446d51550d4b80351165bc636b50002704d89c93a0281a83588d8240d76fc6a22cb78c6d6a06a0061a6de825428bcc37acda80814f32ae02a2b8020d5b302b5cc0d765c0a5968002ad328590b01ee9a535a674de4708f11844671cd184c0941b8362704d89c93a11b0136f8e53c95ca9494fba62f4c78740480048c2c08474dc920cba2616a89055a2aac4ef95bb1456cc49568004d29ad33a6f2384788c2230503506b1c723668c2604a4e8bc834dbd0020aead0274ac8c47422f1bc8a4602dab00c7d7331d5bac5d610004d89c93a11b0503506b0244581aede02115c01056b985688000400000a7ad0588840e1e001d725f2a317aa7a49668824002782b0c23a5d732505118a223401d36b084a6729289c049e6d92218322e34205323792b9de3ade78ab558dad4774aa5ad0f90d400cac597996cf287b369dacc254b240d2a900006e0d89c1392744ce71c8f0b02244508e1a3098129b18f76c2018ab0b2230c42dd8030d6b0834aa462c2e98889c00099d3606c0dc44edd2a46222788b0070d000c35add23e384898d80009c9339182284703706c234c76dca685e01a02400208ea4d011d874a5c40200045e94801a025b0151065b74a037d268cc48e2b95b8245580408e0071580108dbb215ed3404d980554ec8b8bc22a2c4898a61a96d88cdb5162d3c59b2800ec9d8f2ea638b858d2d8632b418b2c662aaf989ab5622ab1b01056be405ac0f500099d34a6b4d89bd382724e83e07d4ca9505648f1563463dc2504c0df6e0b13a15088a91fad508e12001209a5a11d49007410015032fb11e0007b8ad2acd85288d5098128159a3498832db8072336d48ddb423b6c46bb2e052cb403b276be405ac0f522e2f08a8b12262980031063e5587c0fa9505647b84c,
0x10dc566ee802092a3023a655f0219788661e801879ddb49e6d9259a248c635e2ad5782b0dde2b20d400c34aad6262ad12a2559c0d9011d8008000019fa4141356b2481a97601557544576878dd91f355ce33971f6cd025b331aecb803b27952c9414a4716604c004ec9948b1bb2704ce9bc8e11e230d78043591ec46d3586e0d89b1392744d2ab4265dc0041253d0474cabd03aaf10ca00123a4a09413079ddb00c3cea50f5a88944e024f36c910c1bc75bcf156abba5521aae7b111420003622c2369c13926738e130250fa1e03d87c222bb5525279b648860de2ad5774aa5888a10d573d11d750577606add71aecb814a470003e1af0086b2ab5362724e81b934a6b4de4708f118994dd83622c2369c1339c709413078dd9b028985aa241568aab131456cc49568680061aedf8254288c52da22436b6ac02cda80001bb2704d89c93a06e0d89a535a674de4708f1182360a06b0d4057760010494e611d3324832e918c6bbe576ef15906a0061a556b9d2a2e6ca4b1516ac4c55a2745c89512ad0078b381b2043c4808ec00400000cfd20a09ab592402aa7668a1880764f2a592af30d82cc098009941287c22c6bc021acaad2369ac3706c4d89a4e384c1e2356eb96a3450c9d1a8d0900086a59f08e9717785d1a20e4790061e35256ba495a28b826dd50555d47ad4c1f350d279b64986ad2419748c63522183454325130b5444285e2ad3784b258c2c877cadd8a2b6778ab9dd2a5620a90340030d6b5138b154dcc39353014d0be9332f338c02dbbdd41ef734e2b87386e18e0b8537ee10deb83392cec36b391f6cd025b331aecba0532345834c0011ba1d3b2650080dcc6eeb0061e61b4788645e69d978a6d00091d248fa1e83d87c04dbaa0305600455571458b4f15ed35aa8ed2b165c59b2800ec9cabdad952d00bf0094015d0c09112fa438bd90d2f24300050e9d932804377ba96d18e2e1634b618cad062cb198aabe626ad4002694d69b137a704e40a06a0d62361bee980722e2f0898a662cb1989ab50dd7448a8cf635740002704e499c362694d84788e1182357486d11600e44edd31db72001362724ce1b08f1142304708d06eba201c8ada60deb608b8d02263380027023c1b08e1184ce9b08d31aba000c37ad80d2a918d8d36222840006c45899d3806a44446ee78791f0019148c01e2230798851ea1d88d0075f4a657c2905e89f9289c049e6d9259a222e3408a8bb2262e9e3ade78ab558dad4782b0d8bac20009b13827238e4788e1181ec3e82686bb9d44ce0b8a37ee24deb880deab1880a42397308cdc86ef5d1222635de17d00dc55700a15601055603056004162d3c57b4d6c0415af9016b03d5aa8ed2b165db1511012ebcaeb29166ca003b274eac8939b1b4e2c553730e4dac21353014d0be9332f309971cabdad952d048fb3a0dace6053230013b2874ca1ef734028cf07034c1a0d1066b41132ce43a092de0d5a760aee5a2616a89055b14576c49593bf32eef4c6a494ec91d36af20e0bc0342043c4808ec00400000cfd22f1bc8b46a2291808284391a00ebe14824f36c45c68113b74456d331d5baf156ab1b5a81bd633175841aae51c12fc6fcbe9bd2f8ee8c200975e719cb8d765c0a5968009d8915b0b635721b133a6f6ec9c08f1186bc019acaad1ee9d135a699949b13904d2397301b0d4ab4b3d128004588b9140d644a80c15dcba6809d0c8d509a34c230cf064b59242d5480b3d12acd4380aabaa2d1a889055a221424680391713c8aaaeb1b5a6c4956b105481a001913b74456d306fafcf24e4bc436c94d51a4e520bf04c2f910e83906a0b3f4824f8b5d1fa00800005b92562cb80975f3b59ed0f66c35d9702965b2a5921571e8001acb614d69c8de1be380019af3635723dc269c74e89b0362694e099d3791e6ec4626511c,
0xb05808bb1031ed00cc9203b064508d65433c050caa04b074949f66533d094cc205b084d8b167633e0d8cda875e581abd201aef802bb9ffaed00179ae911db4646da391968a3dda0ca86789cd8da7162a9b5842685f499979ccabc847d9d06d67302991800a1d794c1a45a92ee954b111423c2ed0f9aae88d0a24f36c8b46a04db9c092dfacda80f156ab1b5a81a80186fba6356cc1c672e022f011aba4476d18fb66812d99a756449cd8da7162a9b98726d6109a980a685f499979869bc6466f10f7b9b3b59e91f6741b59c8d765c0a596c0a646002874cabc87012857078eb718e0de09b7547ad4c45c935279b65b01446800578ab4d8d0d41a60e8678384589156822b7004b9bd91b414801029e656a0855701515c01056b98162d3c59b282b1778abdad952d00bf0094a6728be90e2f6434bc90c04c005bb520792b9415a5b04a8518f0e84616056d5801f350d66d404986ad2419748c6352218344c2d5120ab4442846ad98455588e3397784b25df2b7628ad9de2ae624ab5dd2a5620a90045e02357488eda34eac8939b1b4e2c553730e4dac21353014d0be9332f32337887bdcd23ece836b391f6cd025b33302cbc6bb2e052cb6053230013b2874ca0d378c0186b5a81a55b31a1a4c5459a0a400814f32b5042ab80a8ae0081bdd88ad730022f091db462c5a78b36509c58aa6a602562ef0f7b9a55ed6ca968a1b59cc0a646002874ec994466f15b3638b8589ab50dce095b8245580405600438571858b4f15ed3459b2800ec9cac5de952d148c5d24e6c6d38b154dac21342fa4ccbcc8dde023ece836b39814c8c0050e9d8470045e1ba63569d82b76435d9702965a9cd8da7162a9b98726d6109a980a685f41baefccb68f02991800a1d3b00411bbc17687cd571e3525279b648860c26dce78ab55dd2a9622284355cf44748015dd859b5008cb451aacfe545de2b37753ab224e6c6d38b154dcc3936b084d4c05342fa4ccbcd168d438c02d8ddd66ef7507bdcd23b44ce2b87386e18e0b8537ee10deb83392cec8fb3a0dace47db34096ccc6bb2e052cb605323000022874ca9d846c375dfb5a55acbccb6780027650e2b12a2ef07e1e97547cbb05eea21261ab49065d2318d0555d5e12c977caddde2ae0d000d115cf0d7738265dc55804056004233718e3397162d3c57b4d1f6cd059b28952c99af9012ba3ddac0f500070a6522c6ec0208da744d89c1390f60d89a535a674de4708f4ec]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem unsat_lower_f_4_5 : ¬ FormulaSat F_lower_f_4_5 :=
  checkW_sound F_lower_f_4_5 ((List.range 1297).map (· + 1)) 11 W_lower_f_4_5 (by decide +kernel)

theorem lower_f_4_5 : ∀ t : ℕ, HasCircuitSize 3 f_4 t → 5 ≤ t :=
  LinkN.size_of_unsat2 3 4 f_4 (List.range (2 ^ 3)) (fun _ h => List.mem_range.1 h) unsat_lower_f_4_5

theorem lower_f_3_6 : ∀ t : ℕ, HasCircuitSize 4 f_3 t → 6 ≤ t := by
  exact size_ge_add_one_of_restrict f_3 ⟨2, by omega⟩ false
    ⟨(fun k : Fin 3 => (1 : ℕ).testBit k.val), by decide⟩
    ⟨(fun k : Fin 3 => (3 : ℕ).testBit k.val), (fun k : Fin 3 => (0 : ℕ).testBit k.val), by decide⟩
    5 (by rw [f_3_eq_2_0]; exact lower_f_4_5)

theorem lower_f_2_7 : ∀ t : ℕ, HasCircuitSize 5 f_2 t → 7 ≤ t := by
  exact size_ge_add_one_of_restrict f_2 ⟨2, by omega⟩ false
    ⟨(fun k : Fin 4 => (1 : ℕ).testBit k.val), by decide⟩
    ⟨(fun k : Fin 4 => (3 : ℕ).testBit k.val), (fun k : Fin 4 => (0 : ℕ).testBit k.val), by decide⟩
    6 (by rw [f_2_eq_2_0]; exact lower_f_3_6)

theorem lower_f_1_8 : ∀ t : ℕ, HasCircuitSize 6 f_1 t → 8 ≤ t := by
  exact size_ge_add_one_of_restrict f_1 ⟨0, by omega⟩ true
    ⟨(fun k : Fin 5 => (3 : ℕ).testBit k.val), by decide⟩
    ⟨(fun k : Fin 5 => (3 : ℕ).testBit k.val), (fun k : Fin 5 => (0 : ℕ).testBit k.val), by decide⟩
    7 (by rw [f_1_eq_0_1]; exact lower_f_2_7)

theorem lower_f_0_9 : ∀ t : ℕ, HasCircuitSize 7 f_0 t → 9 ≤ t := by
  exact size_ge_add_one_of_restrict f_0 ⟨0, by omega⟩ true
    ⟨(fun k : Fin 6 => (7 : ℕ).testBit k.val), by decide⟩
    ⟨(fun k : Fin 6 => (7 : ℕ).testBit k.val), (fun k : Fin 6 => (0 : ℕ).testBit k.val), by decide⟩
    8 (by rw [f_0_eq_0_1]; exact lower_f_1_8)

end PEqualNP.Outside.V_meta_95476__k9.Helpers

theorem PEqualNP.Outside.V_meta_95476__k9 : (PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (158839976905141199905517549644391874559 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 9 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (158839976905141199905517549644391874559 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 9 ≤ t) :=
  ⟨PEqualNP.Outside.V_meta_95476__k9.Helpers.upperHalf, PEqualNP.Outside.V_meta_95476__k9.Helpers.lower_f_0_9⟩
