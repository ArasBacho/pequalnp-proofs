import Mathlib.Tactic.Push
import Mathlib.Tactic.Tauto
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_123197_aux

namespace Cofactor

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

abbrev BFn (n : ℕ) := (Fin n → Bool) → Bool

def wiresFrom (gs : List Gate) (w : List Bool) : List Bool :=
  gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) w

theorem wiresFrom_append (gs gs' : List Gate) (w : List Bool) :
    wiresFrom (gs ++ gs') w = wiresFrom gs' (wiresFrom gs w) := by
  simp [wiresFrom, List.foldl_append]

theorem wiresFrom_prefix (gs : List Gate) : ∀ w : List Bool,
    ∃ t : List Bool, wiresFrom gs w = w ++ t ∧ t.length = gs.length := by
  induction gs with
  | nil => intro w; exact ⟨[], by simp [wiresFrom], rfl⟩
  | cons g gs ih =>
    intro w
    obtain ⟨t, ht, hl⟩ := ih (w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)])
    refine ⟨g.op.eval (g.inputs.map fun i => w.getD i false) :: t, ?_, by simp [hl]⟩
    have : wiresFrom (g :: gs) w
        = wiresFrom gs (w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) := rfl
    rw [this, ht]; simp

theorem length_wiresFrom (gs : List Gate) (w : List Bool) :
    (wiresFrom gs w).length = w.length + gs.length := by
  obtain ⟨t, ht, hl⟩ := wiresFrom_prefix gs w
  rw [ht]; simp [hl]

theorem getD_wiresFrom (gs : List Gate) (w : List Bool) (i : ℕ) (h : i < w.length) :
    (wiresFrom gs w).getD i false = w.getD i false := by
  obtain ⟨t, ht, _⟩ := wiresFrom_prefix gs w
  rw [ht, List.getD_append _ _ _ _ h]

def Ok (g : Gate) : Prop :=
  g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2

theorem getD_snoc_ne {α : Type} (L : List α) (S d : α) (j : ℕ) (h : j ≠ L.length) :
    (L ++ [S]).getD j d = L.getD j d := by
  by_cases hj : j < L.length
  · exact List.getD_append _ _ _ _ hj
  · rw [List.getD_eq_default _ _ (by simp; omega), List.getD_eq_default _ _ (by omega)]

theorem getD_snoc_eq {α : Type} (L : List α) (S d : α) : (L ++ [S]).getD L.length d = S := by
  simp

theorem getD_snoc_len {α : Type} (L : List α) (S d : α) (k : ℕ) (h : L.length = k) :
    (L ++ [S]).getD k d = S := by
  subst h; simp

abbrev Stat := Sum Bool ℕ

def statVal (w : List Bool) : Stat → Bool
  | Sum.inl c => c
  | Sum.inr j => w.getD j false

def statValid (m : ℕ) : Stat → Prop
  | Sum.inl _ => True
  | Sum.inr j => j < m

def simpNot (m : ℕ) : List Stat → Option Gate × Stat
  | [] => (none, Sum.inl true)
  | Sum.inl c :: _ => (none, Sum.inl (!c))
  | Sum.inr j :: _ => (some ⟨GateOp.not, [j]⟩, Sum.inr m)

def simpAnd (m : ℕ) : List Stat → Option Gate × Stat
  | [] => (none, Sum.inl true)
  | [Sum.inl c] => (none, Sum.inl c)
  | [Sum.inr j] => (none, Sum.inr j)
  | [Sum.inl c, Sum.inl d] => (none, Sum.inl (c && d))
  | [Sum.inl c, Sum.inr j] => (none, bif c then Sum.inr j else Sum.inl false)
  | [Sum.inr j, Sum.inl c] => (none, bif c then Sum.inr j else Sum.inl false)
  | [Sum.inr j, Sum.inr k] => (some ⟨GateOp.and, [j, k]⟩, Sum.inr m)
  | _ => (none, Sum.inl false)

def simpOr (m : ℕ) : List Stat → Option Gate × Stat
  | [] => (none, Sum.inl false)
  | [Sum.inl c] => (none, Sum.inl c)
  | [Sum.inr j] => (none, Sum.inr j)
  | [Sum.inl c, Sum.inl d] => (none, Sum.inl (c || d))
  | [Sum.inl c, Sum.inr j] => (none, bif c then Sum.inl true else Sum.inr j)
  | [Sum.inr j, Sum.inl c] => (none, bif c then Sum.inl true else Sum.inr j)
  | [Sum.inr j, Sum.inr k] => (some ⟨GateOp.or, [j, k]⟩, Sum.inr m)
  | _ => (none, Sum.inl false)

def simplify (op : GateOp) (m : ℕ) (ins : List Stat) : Option Gate × Stat :=
  match op with
  | GateOp.and => simpAnd m ins
  | GateOp.or => simpOr m ins
  | GateOp.not => simpNot m ins
  | _ => (none, Sum.inl false)

def CleanG (m : ℕ) (g : Gate) : Prop :=
  (g.op = GateOp.not ∧ ∃ j, j < m ∧ g.inputs = [j]) ∨
  ((g.op = GateOp.and ∨ g.op = GateOp.or) ∧ ∃ j k, j < m ∧ k < m ∧ g.inputs = [j, k])

theorem cleanG_lt {m : ℕ} {g : Gate} (h : CleanG m g) : ∀ a ∈ g.inputs, a < m := by
  rcases h with ⟨_, j, hj, hin⟩ | ⟨_, j, k, hj, hk, hin⟩
  · intro a ha; simp [hin] at ha; omega
  · intro a ha; simp [hin] at ha; rcases ha with rfl | rfl <;> omega

def CleanL (n : ℕ) (gs : List Gate) : Prop :=
  ∀ p g, gs[p]? = some g → CleanG (n + p) g

theorem simplify_clean (op : GateOp) (m : ℕ) (ins : List Stat)
    (hv : ∀ s ∈ ins, statValid m s) :
    ∀ g ∈ (simplify op m ins).1, CleanG m g := by
  intro g hg
  cases op <;> simp only [simplify] at hg
  · rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨c, l⟩⟩⟩ <;> (try cases a) <;> (try cases b) <;>
      simp [simpAnd] at hg
    subst hg
    exact Or.inr ⟨Or.inl rfl, _, _, hv (Sum.inr _) (by simp), hv (Sum.inr _) (by simp), rfl⟩
  · rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨c, l⟩⟩⟩ <;> (try cases a) <;> (try cases b) <;>
      simp [simpOr] at hg
    subst hg
    exact Or.inr ⟨Or.inr rfl, _, _, hv (Sum.inr _) (by simp), hv (Sum.inr _) (by simp), rfl⟩
  · rcases ins with _ | ⟨a, l⟩ <;> (try cases a) <;> simp [simpNot] at hg
    subst hg
    exact Or.inl ⟨rfl, _, hv (Sum.inr _) (by simp), rfl⟩
  · simp at hg
  · simp at hg

theorem simplify_sound (op : GateOp) (hop : op = GateOp.and ∨ op = GateOp.or ∨ op = GateOp.not)
    (w : List Bool) (ins : List Stat) (hlen : ins.length ≤ 2)
    (hv : ∀ s ∈ ins, statValid w.length s) :
    statValid (w.length + (simplify op w.length ins).1.toList.length) (simplify op w.length ins).2 ∧
    statVal (wiresFrom (simplify op w.length ins).1.toList w) (simplify op w.length ins).2
      = op.eval (ins.map (statVal w)) := by
  rcases hop with rfl | rfl | rfl
  · rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨d, l⟩⟩⟩
    · simp [simplify, simpAnd, statValid, statVal, GateOp.eval]
    · cases a <;> simp_all [simplify, simpAnd, statValid, statVal, GateOp.eval, wiresFrom]
    · cases a <;> cases b <;> (try rename_i c e; cases c) <;> (try cases e) <;>
        simp_all [simplify, simpAnd, statValid, statVal, GateOp.eval, wiresFrom]
    · simp at hlen
  · rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨d, l⟩⟩⟩
    · simp [simplify, simpOr, statValid, statVal, GateOp.eval]
    · cases a <;> simp_all [simplify, simpOr, statValid, statVal, GateOp.eval, wiresFrom]
    · cases a <;> cases b <;> (try rename_i c e; cases c) <;> (try cases e) <;>
        simp_all [simplify, simpOr, statValid, statVal, GateOp.eval, wiresFrom]
    · simp at hlen
  · rcases ins with _ | ⟨a, l⟩
    · simp [simplify, simpNot, statValid, statVal, GateOp.eval]
    · cases a <;> simp_all [simplify, simpNot, statValid, statVal, GateOp.eval, wiresFrom]

def elimStep (n : ℕ) (acc : List Stat × List Gate) (g : Gate) : List Stat × List Gate :=
  (acc.1 ++ [(simplify g.op (n + acc.2.length)
      (g.inputs.map fun i => acc.1.getD i (Sum.inl false))).2],
    acc.2 ++ (simplify g.op (n + acc.2.length)
      (g.inputs.map fun i => acc.1.getD i (Sum.inl false))).1.toList)

def elim (n : ℕ) (gs : List Gate) (acc : List Stat × List Gate) : List Stat × List Gate :=
  gs.foldl (elimStep n) acc

theorem elim_cons (n : ℕ) (g : Gate) (gs : List Gate) (acc : List Stat × List Gate) :
    elim n (g :: gs) acc = elim n gs (elimStep n acc g) := rfl

theorem toList_length_le {α : Type} (o : Option α) : o.toList.length ≤ 1 := by
  cases o <;> simp

theorem elim_len (n : ℕ) (gs : List Gate) : ∀ acc : List Stat × List Gate,
    (elim n gs acc).2.length ≤ acc.2.length + gs.length := by
  induction gs with
  | nil => intro acc; simp [elim]
  | cons g gs ih =>
    intro acc
    have h1 := ih (elimStep n acc g)
    have h2 : (elimStep n acc g).2.length ≤ acc.2.length + 1 := by
      simp only [elimStep, List.length_append]
      have := toList_length_le (simplify g.op (n + acc.2.length)
        (g.inputs.map fun i => acc.1.getD i (Sum.inl false))).1
      omega
    rw [elim_cons, List.length_cons]; omega

theorem statValid_mono {m m' : ℕ} (h : m ≤ m') : ∀ s : Stat, statValid m s → statValid m' s
  | Sum.inl _, _ => trivial
  | Sum.inr _, hj => lt_of_lt_of_le hj h

theorem statVal_append (w t : List Bool) : ∀ s : Stat, statValid w.length s →
    statVal (w ++ t) s = statVal w s
  | Sum.inl _, _ => rfl
  | Sum.inr _, hj => List.getD_append _ _ _ _ hj

def Inv (n : ℕ) (y : List Bool) (w : List Bool) (acc : List Stat × List Gate) : Prop :=
  acc.1.length = w.length ∧ ∀ i : ℕ,
    statValid (n + acc.2.length) (acc.1.getD i (Sum.inl false)) ∧
    statVal (wiresFrom acc.2 y) (acc.1.getD i (Sum.inl false)) = w.getD i false

theorem inv_elim (n : ℕ) (y : List Bool) (hy : y.length = n) (gs : List Gate) :
    ∀ (w : List Bool) (acc : List Stat × List Gate), (∀ g ∈ gs, Ok g) → Inv n y w acc →
      Inv n y (wiresFrom gs w) (elim n gs acc) := by
  induction gs with
  | nil => intro w acc _ h; exact h
  | cons g gs ih =>
    intro w acc hok h
    apply ih (w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) (elimStep n acc g)
      (fun g' hg' => hok g' (List.mem_cons_of_mem _ hg'))
    obtain ⟨hl, hi⟩ := h
    set w' := wiresFrom acc.2 y with hw'
    have lw' : w'.length = n + acc.2.length := by rw [hw', length_wiresFrom, hy]
    set ins := g.inputs.map fun i => acc.1.getD i (Sum.inl false) with hins
    have hgok := hok g List.mem_cons_self
    have hs := simplify_sound g.op hgok.1 w' ins (by simpa [hins] using hgok.2)
      (by
        intro s hs
        obtain ⟨a, _, rfl⟩ := List.mem_map.1 hs
        rw [lw']; exact (hi a).1)
    rw [lw'] at hs
    set r := simplify g.op (n + acc.2.length) ins with hr
    have hvals : ins.map (statVal w') = g.inputs.map fun i => w.getD i false := by
      rw [hins, List.map_map]
      apply List.map_congr_left
      intro a _
      exact (hi a).2
    have hnew : wiresFrom (acc.2 ++ r.1.toList) y = wiresFrom r.1.toList w' := by
      rw [wiresFrom_append]
    obtain ⟨t, ht, _⟩ := wiresFrom_prefix r.1.toList w'
    refine ⟨by simp [elimStep, hl], ?_⟩
    intro i
    show statValid (n + (acc.2 ++ r.1.toList).length) ((acc.1 ++ [r.2]).getD i (Sum.inl false)) ∧
      statVal (wiresFrom (acc.2 ++ r.1.toList) y) ((acc.1 ++ [r.2]).getD i (Sum.inl false)) = _
    rw [hnew, List.length_append, ← Nat.add_assoc]
    by_cases hil : i = acc.1.length
    · subst hil
      rw [getD_snoc_eq, hl, getD_snoc_eq]
      exact ⟨hs.1, by rw [hs.2, hvals]⟩
    · rw [getD_snoc_ne _ _ _ _ hil, getD_snoc_ne _ _ _ _ (by omega)]
      refine ⟨statValid_mono (by omega) _ (hi i).1, ?_⟩
      rw [ht, statVal_append _ _ _ (by rw [lw']; exact (hi i).1)]
      exact (hi i).2

theorem elim_clean (n : ℕ) (gs : List Gate) : ∀ acc : List Stat × List Gate,
    (∀ g ∈ gs, Ok g) → (∀ i, statValid (n + acc.2.length) (acc.1.getD i (Sum.inl false))) →
    CleanL n acc.2 → CleanL n (elim n gs acc).2 := by
  induction gs with
  | nil => intro acc _ _ hc; exact hc
  | cons g gs ih =>
    intro acc hok hv hc
    have hstep := ih (elimStep n acc g) (fun g' hg' => hok g' (List.mem_cons_of_mem _ hg'))
    apply hstep
    · intro i
      set ins := g.inputs.map fun i => acc.1.getD i (Sum.inl false) with hins
      have hgok := hok g List.mem_cons_self
      have hs := simplify_sound g.op hgok.1 (List.replicate (n + acc.2.length) false) ins
        (by simpa [hins] using hgok.2)
        (by
          intro s hs
          obtain ⟨a, _, rfl⟩ := List.mem_map.1 hs
          simpa using hv a)
      simp only [List.length_replicate] at hs
      show statValid (n + (acc.2 ++ _).length) ((acc.1 ++ [_]).getD i (Sum.inl false))
      rw [List.length_append, ← Nat.add_assoc]
      by_cases hil : i = acc.1.length
      · subst hil; rw [getD_snoc_eq]; exact hs.1
      · rw [getD_snoc_ne _ _ _ _ hil]; exact statValid_mono (by omega) _ (hv i)
    · intro p g' hp
      simp only [elimStep] at hp
      by_cases hlt : p < acc.2.length
      · rw [List.getElem?_append_left hlt] at hp
        exact hc p g' hp
      · rw [List.getElem?_append_right (by omega)] at hp
        set r := simplify g.op (n + acc.2.length)
          (g.inputs.map fun i => acc.1.getD i (Sum.inl false)) with hr
        cases ho : r.1 with
        | none => simp [ho] at hp
        | some g0 =>
          rw [ho] at hp
          have hp0 : p - acc.2.length = 0 := by
            have := (List.getElem?_eq_some_iff.1 hp).1
            simp at this; omega
          have hpeq : p = acc.2.length := by omega
          rw [hp0] at hp
          simp at hp
          subst hp
          rw [hpeq]
          exact simplify_clean g.op (n + acc.2.length) _ (by
            intro s hs
            obtain ⟨a, _, rfl⟩ := List.mem_map.1 hs
            exact hv a) g0 (by rw [← hr, ho]; rfl)

def val (gs : List Gate) (n : ℕ) (a : ℕ) : BFn n :=
  fun x => (wiresFrom gs (List.ofFn x)).getD a false

theorem val_input (gs : List Gate) (n : ℕ) (i : Fin n) : val gs n i = fun x => x i := by
  funext x
  unfold val
  rw [getD_wiresFrom _ _ _ (by simp)]
  simp

theorem split_at {α : Type} (gs : List α) (p : ℕ) (g : α) (hp : gs[p]? = some g) :
    ∃ pre post, gs = pre ++ g :: post ∧ pre.length = p := by
  have hlt : p < gs.length := (List.getElem?_eq_some_iff.1 hp).1
  have hget : gs[p] = g := (List.getElem?_eq_some_iff.1 hp).2
  refine ⟨gs.take p, gs.drop (p + 1), ?_, by simp; omega⟩
  have h1 : gs = gs.take p ++ gs.drop p := (List.take_append_drop p gs).symm
  have h2 : gs.drop p = gs[p] :: gs.drop (p + 1) := List.drop_eq_getElem_cons hlt
  exact h1.trans (by rw [h2, hget])

theorem val_gate (n : ℕ) (gs : List Gate) (p : ℕ) (g : Gate) (hp : gs[p]? = some g)
    (hlt : ∀ a ∈ g.inputs, a < n + p) (x : Fin n → Bool) :
    val gs n (n + p) x = g.op.eval (g.inputs.map fun a => val gs n a x) := by
  obtain ⟨pre, post, rfl, hlen⟩ := split_at gs p g hp
  unfold val
  have h1 : wiresFrom (pre ++ g :: post) (List.ofFn x) = wiresFrom post
      (wiresFrom pre (List.ofFn x) ++
        [g.op.eval (g.inputs.map fun i => (wiresFrom pre (List.ofFn x)).getD i false)]) := by
    rw [wiresFrom_append]; rfl
  have hl : (wiresFrom pre (List.ofFn x)).length = n + p := by
    rw [length_wiresFrom]; simp [hlen]
  rw [h1, getD_wiresFrom _ _ _ (by simp [hl]), getD_snoc_len _ _ _ _ hl]
  congr 1
  apply List.map_congr_left
  intro a ha
  have hal := hlt a ha
  have e1 := getD_wiresFrom post (wiresFrom pre (List.ofFn x) ++
        [g.op.eval (g.inputs.map fun i => (wiresFrom pre (List.ofFn x)).getD i false)]) a
        (by simp [hl]; omega)
  rw [e1, List.getD_append _ _ _ _ (by omega)]

def initId (n : ℕ) : List Stat := List.ofFn fun i : Fin n => Sum.inr (i : ℕ)

theorem inv_initId (n : ℕ) (y : Fin n → Bool) :
    Inv n (List.ofFn y) (List.ofFn y) (initId n, []) := by
  refine ⟨by simp [initId], ?_⟩
  intro i
  by_cases hlt : i < n
  · simp [initId, hlt, statValid, statVal, wiresFrom]
  · rw [List.getD_eq_default _ _ (by simp [initId]; omega),
        List.getD_eq_default _ _ (by simp; omega)]
    exact ⟨trivial, rfl⟩

theorem exists_clean (n : ℕ) (f : BFn n) (s : ℕ)
    (hnc : ∃ y y' : Fin n → Bool, f y ≠ f y') (h : HasCircuitSize n f s) :
    ∃ gs o, CleanL n gs ∧ gs.length ≤ s ∧ o < n + gs.length ∧ ∀ x, val gs n o x = f x := by
  obtain ⟨C, ok, hsz, hev⟩ := h
  have hsz' : C.gates.length ≤ s := hsz
  set acc := elim n C.gates (initId n, []) with hacc
  have hinv : ∀ y : Fin n → Bool, Inv n (List.ofFn y) (wiresFrom C.gates (List.ofFn y)) acc :=
    fun y => inv_elim n _ (by simp) C.gates _ _ ok (inv_initId n y)
  have hcl : CleanL n acc.2 := by
    apply elim_clean n C.gates (initId n, []) ok
    · intro i
      by_cases hlt : i < n
      · simp [initId, hlt, statValid]
      · rw [List.getD_eq_default _ _ (by simp [initId]; omega)]; trivial
    · intro p g hp; simp at hp
  have hlen : acc.2.length ≤ s := by
    have := elim_len n C.gates (initId n, [])
    rw [← hacc] at this
    simp only [List.length_nil, zero_add] at this
    omega
  cases hst : acc.1.getD C.output (Sum.inl false) with
  | inl c =>
    exfalso
    obtain ⟨y, y', hne⟩ := hnc
    apply hne
    have e1 := ((hinv y).2 C.output).2
    have e2 := ((hinv y').2 C.output).2
    rw [hst] at e1 e2
    have h1 : (wiresFrom C.gates (List.ofFn y)).getD C.output false = f y := hev y
    have h2 : (wiresFrom C.gates (List.ofFn y')).getD C.output false = f y' := hev y'
    rw [← h1, ← h2, ← e1, ← e2]; rfl
  | inr j =>
    have hj : j < n + acc.2.length := by
      obtain ⟨y, _, _⟩ := hnc
      have := ((hinv y).2 C.output).1
      rw [hst] at this
      exact this
    refine ⟨acc.2, j, hcl, hlen, hj, ?_⟩
    intro x
    have e1 := ((hinv x).2 C.output).2
    rw [hst] at e1
    exact e1.trans (hev x)

def kept {α : Type} (b : Bool) (x : α) (xs : List α) : List α :=
  if b then x :: xs else xs

def Run {α : Type} (inv : α → α) (meet join : α → α → α) (y : α) (t : ℕ) (ws : List α) : Prop :=
  ∀ P : ℕ → List α → Prop, P 0 [y] →
    (∀ {s xs zs}, List.Perm xs zs → P s xs → P s zs) →
    (∀ {s a r} (neg save : Bool), P s ((if neg then inv a else a) :: kept save a r) →
      P (s+1) (a :: r)) →
    (∀ {s a b r} (c ka kb : Bool),
      P s ((if c then meet a b else join a b) :: kept ka a (kept kb b r)) →
      P (s+1) (a :: b :: r)) → P t ws

theorem Run.done {α inv meet join y} : @Run α inv meet join y 0 [y] := fun _ d _ _ _ => d

theorem Run.perm {α inv meet join y s xs zs} (p : List.Perm xs zs)
    (h : @Run α inv meet join y s xs) : Run inv meet join y s zs :=
  fun P d q u b => q p (h P d q u b)

theorem Run.one {α inv meet join y s a r} (neg save : Bool)
    (h : @Run α inv meet join y s ((if neg then inv a else a) :: kept save a r)) :
    Run inv meet join y (s+1) (a :: r) := fun P d q u b => u neg save (h P d q u b)

theorem Run.two {α inv meet join y s a b r} (c ka kb : Bool)
    (h : @Run α inv meet join y s ((if c then meet a b else join a b) :: kept ka a (kept kb b r))) :
    Run inv meet join y (s+1) (a :: b :: r) := fun P d q u v => v c ka kb (h P d q u v)

theorem Run.fold {α inv meet join y} {P : ∀ t ws, @Run α inv meet join y t ws → Prop}
    (done : P 0 [y] Run.done)
    (perm : ∀ {s xs zs} (hp : List.Perm xs zs) (h : Run inv meet join y s xs),
      P s xs h → P s zs (Run.perm hp h))
    (one : ∀ {s a r} (neg save : Bool)
      (h : Run inv meet join y s ((if neg then inv a else a) :: kept save a r)),
      P _ _ h → P _ _ (Run.one neg save h))
    (two : ∀ {s a b r} (c ka kb : Bool)
      (h : Run inv meet join y s ((if c then meet a b else join a b) :: kept ka a (kept kb b r))),
      P _ _ h → P _ _ (Run.two c ka kb h))
    {t ws} (h : Run inv meet join y t ws) : P t ws h := by
  have hex := h (fun s xs => ∃ h' : Run inv meet join y s xs, P s xs h')
    ⟨Run.done, done⟩
    (fun hp ⟨h', ih⟩ => ⟨Run.perm hp h', perm hp h' ih⟩)
    (fun n k ⟨h', ih⟩ => ⟨Run.one n k h', one n k h' ih⟩)
    (fun c a b ⟨h', ih⟩ => ⟨Run.two c a b h', two c a b h' ih⟩)
  exact hex.elim fun _ hp => hp

theorem kept_map {α β : Type} (e : α → β) (b : Bool) (x : α) (xs : List α) :
    (kept b x xs).map e = kept b (e x) (xs.map e) := by cases b <;> simp [kept]

theorem mem_kept {α : Type} (b : Bool) (x a : α) (xs : List α) :
    a ∈ kept b x xs ↔ (b = true ∧ a = x) ∨ a ∈ xs := by cases b <;> simp [kept]

theorem nodup_kept {α : Type} (b : Bool) (x : α) (xs : List α) (h : xs.Nodup) (hx : x ∉ xs) :
    (kept b x xs).Nodup := by
  cases b
  · simpa [kept] using h
  · simpa [kept] using And.intro hx h

theorem Run.map {α β : Type} (e : α → β) {inv : α → α} {meet join : α → α → α}
    {inv' : β → β} {meet' join' : β → β → β}
    (hi : ∀ a, e (inv a) = inv' (e a)) (hm : ∀ a b, e (meet a b) = meet' (e a) (e b))
    (hj : ∀ a b, e (join a b) = join' (e a) (e b))
    {y : α} {s : ℕ} {ws : List α} (h : Run inv meet join y s ws) :
    Run inv' meet' join' (e y) s (ws.map e) := by
  induction h using Run.fold with
  | done => exact Run.done
  | perm hp _ ih => exact Run.perm (hp.map e) ih
  | @one s a rest neg save _ ih =>
    have e1 : ((if neg then inv a else a) :: kept save a rest).map e
        = (if neg then inv' (e a) else e a) :: kept save (e a) (rest.map e) := by
      cases neg <;> simp [kept_map, hi]
    rw [e1] at ih
    exact Run.one neg save ih
  | @two s a b rest conj ka kb _ ih =>
    have e1 : ((if conj then meet a b else join a b) :: kept ka a (kept kb b rest)).map e
        = (if conj then meet' (e a) (e b) else join' (e a) (e b))
            :: kept ka (e a) (kept kb (e b) (rest.map e)) := by
      cases conj <;> simp [kept_map, hm, hj]
    rw [e1] at ih
    exact Run.two conj ka kb ih

def Reach (n : ℕ) (gs : List Gate) (o a : ℕ) : Prop :=
  ∀ P : ℕ → Prop, P o →
    (∀ q g, gs[q]? = some g → P (n + q) → ∀ u ∈ g.inputs, P u) → P a

theorem reach_self (n : ℕ) (gs : List Gate) (o : ℕ) : Reach n gs o o :=
  fun _ ho _ => ho

theorem reach_step {n : ℕ} {gs : List Gate} {o q u : ℕ} {g : Gate}
    (hq : gs[q]? = some g) (hr : Reach n gs o (n + q)) (hu : u ∈ g.inputs) :
    Reach n gs o u :=
  fun P ho hs => hs q g hq (hr P ho hs) u hu

theorem reach_cases {n : ℕ} {gs : List Gate} {o a : ℕ} (h : Reach n gs o a) :
    a = o ∨ ∃ q g, gs[q]? = some g ∧ a ∈ g.inputs ∧ Reach n gs o (n + q) := by
  apply h (fun x => x = o ∨ ∃ q g, gs[q]? = some g ∧ x ∈ g.inputs ∧ Reach n gs o (n + q))
  · exact Or.inl rfl
  · intro q g hq hP u hu
    refine Or.inr ⟨q, g, hq, hu, ?_⟩
    rcases hP with rfl | ⟨q', g', hq', hin', hr'⟩
    · exact reach_self n gs (n + q)
    · exact reach_step hq' hr' hin'

def Live (n : ℕ) (gs : List Gate) (o p a : ℕ) : Prop :=
  a = o ∨ ∃ q, p ≤ q ∧ ∃ g, gs[q]? = some g ∧ a ∈ g.inputs ∧ Reach n gs o (n + q)

open Classical in
noncomputable def liveList (gs : List Gate) (n o p : ℕ) : List ℕ :=
  (List.range (n + p)).filter (fun a => decide (Live n gs o p a))

theorem mem_liveList (gs : List Gate) (n o p a : ℕ) :
    a ∈ liveList gs n o p ↔ a < n + p ∧ Live n gs o p a := by
  simp [liveList]

theorem nodup_liveList (gs : List Gate) (n o p : ℕ) : (liveList gs n o p).Nodup :=
  List.Nodup.filter _ List.nodup_range

abbrev invF {n : ℕ} : BFn n → BFn n := fun a x => !a x
abbrev meetF {n : ℕ} : BFn n → BFn n → BFn n := fun a b x => a x && b x
abbrev joinF {n : ℕ} : BFn n → BFn n → BFn n := fun a b x => a x || b x

theorem live_succ_reach (n : ℕ) (gs : List Gate) (o : ℕ) (hcl : CleanL n gs)
    (p : ℕ) (g : Gate) (hg : gs[p]? = some g) (hr : Reach n gs o (n + p)) (a : ℕ) :
    a ∈ liveList gs n o (p + 1) ↔
      a = n + p ∨ (a ∈ liveList gs n o p ∧ (a ∈ g.inputs → Live n gs o (p + 1) a)) := by
  rw [mem_liveList, mem_liveList]
  constructor
  · rintro ⟨hlt, hl⟩
    by_cases ha : a = n + p
    · exact Or.inl ha
    · refine Or.inr ⟨⟨by omega, ?_⟩, fun _ => hl⟩
      rcases hl with h | ⟨q, hq, g', hg', hin, hrq⟩
      · exact Or.inl h
      · exact Or.inr ⟨q, by omega, g', hg', hin, hrq⟩
  · rintro (rfl | ⟨⟨hlt, hl⟩, himp⟩)
    · refine ⟨by omega, ?_⟩
      rcases reach_cases hr with h | ⟨q, g', hg', hin, hrq⟩
      · exact Or.inl h
      · refine Or.inr ⟨q, ?_, g', hg', hin, hrq⟩
        have := cleanG_lt (hcl q g' hg') _ hin
        omega
    · refine ⟨by omega, ?_⟩
      rcases hl with h | ⟨q, hq, g', hg', hin, hrq⟩
      · exact Or.inl h
      · by_cases hqp : q = p
        · subst hqp
          rw [hg] at hg'
          cases hg'
          exact himp hin
        · exact Or.inr ⟨q, by omega, g', hg', hin, hrq⟩

theorem live_succ_dead (n : ℕ) (gs : List Gate) (o : ℕ)
    (p : ℕ) (hnr : ¬ Reach n gs o (n + p)) (a : ℕ) :
    a ∈ liveList gs n o (p + 1) ↔ a ∈ liveList gs n o p := by
  rw [mem_liveList, mem_liveList]
  constructor
  · rintro ⟨hlt, hl⟩
    have hne : a ≠ n + p := by
      rintro rfl
      rcases hl with rfl | ⟨q, _, g', hg', hin, hrq⟩
      · exact hnr (reach_self n gs _)
      · exact hnr (reach_step hg' hrq hin)
    refine ⟨by omega, ?_⟩
    rcases hl with h | ⟨q, hq, g', hg', hin, hrq⟩
    · exact Or.inl h
    · exact Or.inr ⟨q, by omega, g', hg', hin, hrq⟩
  · rintro ⟨hlt, hl⟩
    refine ⟨by omega, ?_⟩
    rcases hl with h | ⟨q, hq, g', hg', hin, hrq⟩
    · exact Or.inl h
    · by_cases hqp : q = p
      · subst hqp; exact absurd hrq hnr
      · exact Or.inr ⟨q, by omega, g', hg', hin, hrq⟩

open Classical in
theorem run_live (n : ℕ) (gs : List Gate) (o : ℕ) (hcl : CleanL n gs) (ho : o < n + gs.length) :
    ∀ d p, p + d = gs.length →
      ∃ d', d' ≤ d ∧
        Run (invF (n := n)) meetF joinF (val gs n o) d' ((liveList gs n o p).map (val gs n)) := by
  intro d
  induction d with
  | zero =>
    intro p hp
    have hperm : [o].Perm (liveList gs n o p) := by
      refine (List.perm_ext_iff_of_nodup (List.nodup_singleton o) (nodup_liveList _ _ _ _)).2 ?_
      intro a
      rw [mem_liveList, List.mem_singleton]
      constructor
      · rintro rfl; exact ⟨by omega, Or.inl rfl⟩
      · rintro ⟨_, h | ⟨q, hq, g', hg', _, _⟩⟩
        · exact h
        · have := (List.getElem?_eq_some_iff.1 hg').1; omega
    exact ⟨0, le_rfl, Run.perm (hperm.map (val gs n)) Run.done⟩
  | succ d ih =>
    intro p hp
    have hplt : p < gs.length := by omega
    obtain ⟨g, hg⟩ : ∃ g, gs[p]? = some g := ⟨gs[p], List.getElem?_eq_getElem hplt⟩
    obtain ⟨d', hd', IH⟩ := ih (p + 1) (by omega)
    by_cases hr : Reach n gs o (n + p)
    · have hstep := live_succ_reach n gs o hcl p g hg hr
      have hin : ∀ a ∈ g.inputs, a ∈ liveList gs n o p := fun a ha =>
        (mem_liveList _ _ _ _ _).2 ⟨cleanG_lt (hcl p g hg) a ha, Or.inr ⟨p, le_rfl, g, hg, ha, hr⟩⟩
      have hnew : ∀ a ∈ liveList gs n o p, a ≠ n + p := fun a ha =>
        Nat.ne_of_lt ((mem_liveList _ _ _ _ _).1 ha).1
      have hvg := val_gate n gs p g hg (cleanG_lt (hcl p g hg))
      have hnd0 := nodup_liveList gs n o p
      have single : ∀ (j : ℕ) (neg : Bool), (∀ a, a ∈ g.inputs ↔ a = j) →
          val gs n (n + p) = (if neg then invF (val gs n j) else val gs n j) →
          Run (invF (n := n)) meetF joinF (val gs n o) (d' + 1)
            ((liveList gs n o p).map (val gs n)) := by
        intro j neg hmem hval
        have hj := hin j ((hmem j).2 rfl)
        have hp1 : (liveList gs n o p).Perm (j :: (liveList gs n o p).erase j) :=
          List.perm_cons_erase hj
        have hnr : ((liveList gs n o p).erase j).Nodup := hnd0.erase j
        have hp2 : (liveList gs n o (p + 1)).Perm
            ((n + p) :: kept (decide (Live n gs o (p + 1) j)) j ((liveList gs n o p).erase j)) := by
          refine (List.perm_ext_iff_of_nodup (nodup_liveList _ _ _ _) ?_).2 ?_
          · refine List.nodup_cons.2 ⟨?_, nodup_kept _ _ _ hnr (by simp [hnd0.mem_erase_iff])⟩
            rw [mem_kept]
            rintro (⟨_, h⟩ | h)
            · exact hnew j hj h.symm
            · exact hnew _ (List.mem_of_mem_erase h) rfl
          · intro a
            rw [hstep a, List.mem_cons, mem_kept, hnd0.mem_erase_iff, hmem a]
            simp only [decide_eq_true_eq]
            constructor
            · rintro (h | ⟨h1, h2⟩)
              · exact Or.inl h
              · by_cases haj : a = j
                · exact Or.inr (Or.inl ⟨haj ▸ h2 haj, haj⟩)
                · exact Or.inr (Or.inr ⟨haj, h1⟩)
            · rintro (h | ⟨h1, rfl⟩ | ⟨h1, h2⟩)
              · exact Or.inl h
              · exact Or.inr ⟨hj, fun _ => h1⟩
              · exact Or.inr ⟨h2, fun h => absurd h h1⟩
        have IH' := Run.perm (hp2.map (val gs n)) IH
        rw [List.map_cons, kept_map, hval] at IH'
        exact Run.perm (hp1.map (val gs n)).symm (Run.one neg _ IH')
      refine ⟨d' + 1, by omega, ?_⟩
      rcases hcl p g hg with ⟨hop, j, hj, hinp⟩ | ⟨hop, j, k, hj, hk, hinp⟩
      · apply single j true
        · intro a; simp [hinp]
        · funext x; rw [hvg x, hop, hinp]; simp [GateOp.eval]
      · by_cases hjk : j = k
        · subst hjk
          apply single j false
          · intro a; simp [hinp]
          · funext x; rw [hvg x, hinp]; rcases hop with hop | hop <;> rw [hop] <;> simp [GateOp.eval]
        · have hjm := hin j (by simp [hinp])
          have hkm := hin k (by simp [hinp])
          have hke : k ∈ (liveList gs n o p).erase j :=
            (hnd0.mem_erase_iff).2 ⟨fun e => hjk e.symm, hkm⟩
          have hnr : ((liveList gs n o p).erase j).Nodup := hnd0.erase j
          have hnr2 : (((liveList gs n o p).erase j).erase k).Nodup := hnr.erase k
          have hp1 : (liveList gs n o p).Perm
              (j :: k :: ((liveList gs n o p).erase j).erase k) :=
            (List.perm_cons_erase hjm).trans ((List.perm_cons_erase hke).cons j)
          have hmr : ∀ a, a ∈ ((liveList gs n o p).erase j).erase k ↔
              a ≠ k ∧ a ≠ j ∧ a ∈ liveList gs n o p := by
            intro a; rw [hnr.mem_erase_iff, hnd0.mem_erase_iff]
          have hp2 : (liveList gs n o (p + 1)).Perm
              ((n + p) :: kept (decide (Live n gs o (p + 1) j)) j
                (kept (decide (Live n gs o (p + 1) k)) k
                  (((liveList gs n o p).erase j).erase k))) := by
            refine (List.perm_ext_iff_of_nodup (nodup_liveList _ _ _ _) ?_).2 ?_
            · refine List.nodup_cons.2 ⟨?_, nodup_kept _ _ _ (nodup_kept _ _ _ hnr2 ?_) ?_⟩
              · rw [mem_kept, mem_kept]
                rintro (⟨_, h⟩ | ⟨_, h⟩ | h)
                · exact hnew j hjm h.symm
                · exact hnew k hkm h.symm
                · exact hnew _ ((hmr _).1 h).2.2 rfl
              · rw [hmr]; simp
              · rw [mem_kept, hmr]
                rintro (⟨_, h⟩ | h)
                · exact hjk h
                · exact h.2.1 rfl
            · intro a
              rw [hstep a, List.mem_cons, mem_kept, mem_kept, hmr a]
              simp only [decide_eq_true_eq, hinp, List.mem_cons, List.not_mem_nil, or_false]
              constructor
              · rintro (h | ⟨h1, h2⟩)
                · exact Or.inl h
                · by_cases haj : a = j
                  · exact Or.inr (Or.inl ⟨haj ▸ h2 (Or.inl haj), haj⟩)
                  · by_cases hak : a = k
                    · exact Or.inr (Or.inr (Or.inl ⟨hak ▸ h2 (Or.inr hak), hak⟩))
                    · exact Or.inr (Or.inr (Or.inr ⟨hak, haj, h1⟩))
              · rintro (h | ⟨h1, rfl⟩ | ⟨h1, rfl⟩ | ⟨h1, h2, h3⟩)
                · exact Or.inl h
                · exact Or.inr ⟨hjm, fun _ => h1⟩
                · exact Or.inr ⟨hkm, fun _ => h1⟩
                · exact Or.inr ⟨h3, fun h => by rcases h with h | h <;> contradiction⟩
          have IH' := Run.perm (hp2.map (val gs n)) IH
          have hval : val gs n (n + p) = (if decide (g.op = GateOp.and)
              then meetF (val gs n j) (val gs n k) else joinF (val gs n j) (val gs n k)) := by
            funext x; rw [hvg x, hinp]
            rcases hop with hop | hop <;> rw [hop] <;> simp [GateOp.eval]
          rw [List.map_cons, kept_map, kept_map, hval] at IH'
          exact Run.perm (hp1.map (val gs n)).symm (Run.two _ _ _ IH')
    · have hp : (liveList gs n o (p + 1)).Perm (liveList gs n o p) :=
        (List.perm_ext_iff_of_nodup (nodup_liveList _ _ _ _) (nodup_liveList _ _ _ _)).2
          (live_succ_dead n gs o p hr)
      exact ⟨d', by omega, Run.perm (hp.map (val gs n)) IH⟩

theorem exists_run {n : ℕ} (f : BFn n) (hnc : ∃ y y' : Fin n → Bool, f y ≠ f y') (s : ℕ)
    (h : HasCircuitSize n f s) :
    ∃ s', s' ≤ s ∧ ∃ ws : List (BFn n),
      ws.Sublist (List.ofFn fun (i : Fin n) => (fun x : Fin n → Bool => x i)) ∧
      Run (invF (n := n)) meetF joinF f s' ws := by
  obtain ⟨gs, o, hcl, hlen, ho, hev⟩ := exists_clean n f s hnc h
  obtain ⟨d', hd', hrun⟩ := run_live n gs o hcl ho gs.length 0 (by omega)
  refine ⟨d', by omega, (liveList gs n o 0).map (val gs n), ?_, ?_⟩
  · have e : (List.ofFn fun (i : Fin n) => (fun x : Fin n → Bool => x i))
        = (List.range n).map (val gs n) := by
      apply List.ext_getElem
      · simp
      · intro i h1 h2
        simp only [List.getElem_ofFn, List.getElem_map, List.getElem_range]
        exact (val_input gs n ⟨i, by simpa using h1⟩).symm
    rw [e]
    exact (List.filter_sublist).map _
  · have hf : val gs n o = f := funext hev
    rw [← hf]
    exact hrun

theorem run_len {α inv meet join y s xs} (h : @Run α inv meet join y s xs) :
    xs.length ≤ s + 1 := by
  induction h using Run.fold with
  | done => simp
  | perm hp _ ih => rwa [← hp.length_eq]
  | one neg save h ih => cases save <;> simp_all [kept] <;> omega
  | two conj ka kb h ih => cases ka <;> cases kb <;> simp_all [kept] <;> omega

abbrev NatRun (m : Nat) := Run (· ^^^ m) (· &&& ·) (· ||| ·)

theorem run_bits {m y s xs} (h : NatRun m y s xs) (i j : Nat)
    (hm : m.testBit i = m.testBit j)
    (hw : ∀ w ∈ xs, w.testBit i = w.testBit j) : y.testBit i = y.testBit j := by
  induction h using Run.fold with
  | done => exact hw _ (by simp)
  | perm hp _ ih => exact ih (fun w h => hw w (hp.mem_iff.1 h))
  | one neg save h ih =>
    apply ih
    have ha := hw _ List.mem_cons_self
    intro w hmem
    cases neg <;> cases save <;> simp only [Bool.false_eq_true, ite_false, ite_true,
      kept, List.mem_cons] at hmem <;>
      first | (rcases hmem with rfl | hr; exact ha; exact hw _ (by simp [hr]))
            | (rcases hmem with rfl | hr; simp [ha, hm]; exact hw _ (by simp [hr]))
  | two conj ka kb h ih =>
    apply ih
    have ha := hw _ List.mem_cons_self
    have hb := hw _ (List.mem_cons_of_mem _ List.mem_cons_self)
    intro w hmem
    cases conj <;> cases ka <;> cases kb <;> simp only [Bool.false_eq_true,
      ite_false, ite_true, kept, List.mem_cons] at hmem <;>
      rcases hmem with rfl | hr <;> first | simp [ha, hb] | exact hw _ (by simp only [List.mem_cons]; tauto)

theorem keep_perm {α : Type} {xs ys : List α} (p : xs.Perm ys) (b : Bool) (a : α) :
    (kept b a xs).Perm (kept b a ys) := by cases b <;> simpa [kept] using p

def tagU (ws : List Nat) (a : Nat) (neg ka : Bool) :=
  4 * ws.idxOf a + 2 * neg.toNat + ka.toNat

def tagB (ws : List Nat) (a b : Nat) (conj ka kb : Bool) :=
  let j := ws.idxOf b
  48 + 8 * (j*(j+1)/2 + ws.idxOf a) + 4 * conj.toNat + 2 * ka.toNat + kb.toNat

def next (m : Nat) (slack : Nat) (ws : List Nat) (f : Nat → List Nat → Bool) : Bool :=
  ws.any fun a =>
    let ra := ws.erase a
    (slack ≥ 1 && ([false,true].any fun neg =>
      let w := if neg then a ^^^ m else a
      f (tagU ws a neg false) (w :: ra) || (slack ≥ 2 && f (tagU ws a neg true) (w :: a :: ra)))) ||
    ra.any fun b =>
      a ≤ b && (let r := ra.erase b
        [false,true].any fun conj =>
          let w := if conj then a &&& b else a ||| b
          f (tagB ws a b conj false false) (w :: r) || (slack ≥ 1 && (f (tagB ws a b conj true false) (w :: a :: r) || f (tagB ws a b conj false true) (w :: b :: r))) ||
            (slack ≥ 2 && f (tagB ws a b conj true true) (w :: a :: b :: r)))

theorem next_one {m y a rest} {neg save : Bool} {s ws} (p : (a :: rest).Perm ws)
    (h : NatRun m y s ((if neg then a ^^^ m else a) :: kept save a rest))
    (f : Nat → List Nat → Bool)
    (hf : ∀ (t : Nat) ys, NatRun m y s ys → f t ys = true) :
    next (m) (s+2-ws.length) ws f = true := by
  have ha := p.mem_iff.1 List.mem_cons_self
  have pr : rest.Perm (ws.erase a) := (p.trans (List.perm_cons_erase ha)).cons_inv
  have hh := run_len h
  have hl := p.length_eq
  simp only [List.length_cons] at hl hh
  have hsl : 1 ≤ s+2-ws.length := by cases save <;> simp [kept] at hh <;> omega
  apply List.any_eq_true.2 ⟨a, ha, ?_⟩
  rw [Bool.or_eq_true]; left
  rw [Bool.and_eq_true]; refine ⟨decide_eq_true hsl, ?_⟩
  apply List.any_eq_true.2 ⟨neg, by cases neg <;> simp, ?_⟩
  have ht (t : Nat) := hf t _ (Run.perm ((keep_perm pr save a).cons _) h)
  cases save with
  | false => simp [kept] at ht; simp [ht]
  | true =>
    simp [kept] at ht hh
    have hsl2 : 2 ≤ s+2-ws.length := by omega
    simp [ht, hsl2]

theorem next_two_sorted {m y a b rest} {conj ka kb : Bool} {s ws} (hab : a ≤ b)
    (p : (a :: b :: rest).Perm ws)
    (h : NatRun m y s
      ((if conj then a &&& b else a ||| b) :: kept ka a (kept kb b rest)))
    (f : Nat → List Nat → Bool)
    (hf : ∀ (t : Nat) ys, NatRun m y s ys → f t ys = true) :
    next (m) (s+2-ws.length) ws f = true := by
  have ha := p.mem_iff.1 List.mem_cons_self
  have pp := (p.trans (List.perm_cons_erase ha)).cons_inv
  have hb := pp.mem_iff.1 List.mem_cons_self
  have pr := (pp.trans (List.perm_cons_erase hb)).cons_inv
  have hh := run_len h
  have hl := p.length_eq
  simp only [List.length_cons] at hl hh
  apply List.any_eq_true.2 ⟨a, ha, ?_⟩
  rw [Bool.or_eq_true]; right
  apply List.any_eq_true.2 ⟨b, hb, ?_⟩
  rw [Bool.and_eq_true]; refine ⟨decide_eq_true hab, ?_⟩
  apply List.any_eq_true.2 ⟨conj, by cases conj <;> simp, ?_⟩
  have ht (t : Nat) := hf t _ (Run.perm ((keep_perm (keep_perm pr kb b) ka a).cons _) h)
  cases ka <;> cases kb <;> simp [kept] at ht hh <;>
    simp only [ht, Bool.true_or, Bool.or_true, Bool.and_true, Bool.true_and] <;>
    first | (simp [show 2 ≤ s+2-ws.length by omega]) | (simp [show 1 ≤ s+2-ws.length by omega])

theorem next_two {m y a b rest} {conj ka kb : Bool} {s ws}
    (p : (a :: b :: rest).Perm ws)
    (h : NatRun m y s
      ((if conj then a &&& b else a ||| b) :: kept ka a (kept kb b rest)))
    (f : Nat → List Nat → Bool)
    (hf : ∀ (t : Nat) ys, NatRun m y s ys → f t ys = true) :
    next (m) (s+2-ws.length) ws f = true := by
  rcases le_total a b with hab | hba
  · exact next_two_sorted hab p h f hf
  · apply next_two_sorted (conj := conj) (ka := kb) (kb := ka) hba ((List.Perm.swap _ _ _).trans p) _ f hf
    have he : (if conj then a &&& b else a ||| b) = (if conj then b &&& a else b ||| a) := by
      cases conj <;> simp [Nat.and_comm, Nat.or_comm]
    rw [he] at h
    apply Run.perm (List.Perm.cons _ ?_) h
    cases ka <;> cases kb <;> simp [kept]
    exact List.Perm.swap _ _ _

theorem zero_done {α inv meet join y t ws} (h : @Run α inv meet join y t ws) :
    t = 0 → ws = [y] := by
  induction h using Run.fold with
  | done => simp
  | perm p h ih => intro ht; rw [ih ht] at p; exact List.perm_singleton.1 p.symm
  | one => simp
  | two => simp

theorem next_complete {m y t ws} (h : NatRun m y t ws) :
    ∀ s, t = s+1 → ∀ zs, ws.Perm zs → ∀ f : Nat → List Nat → Bool,
      (∀ (t : Nat) ys, NatRun m y s ys → f t ys = true) →
      next (m) (s+2-zs.length) zs f = true := by
  induction h using Run.fold with
  | done => simp
  | perm p h ih => intro s he zs q; exact ih s he zs (p.trans q)
  | one neg save h ih => intro s he zs p f hf; cases he; exact next_one p h f hf
  | two conj ka kb h ih => intro s he zs p f hf; cases he; exact next_two p h f hf

def pt (n : ℕ) (v : ℕ) : Fin n → Bool := fun i => v.testBit i

def encL {n : ℕ} (a : BFn n) : List ℕ → ℕ
  | [] => 0
  | v :: t => Nat.bit (a (pt n v)) (encL a t)

theorem encL_testBit {n : ℕ} (a : BFn n) : ∀ (l : List ℕ) (j : ℕ),
    (encL a l).testBit j = (l.map fun v => a (pt n v)).getD j false
  | [], j => by simp [encL]
  | v :: t, 0 => by simp [encL, Nat.testBit_bit_zero]
  | v :: t, j + 1 => by simp [encL, Nat.testBit_bit_succ, encL_testBit a t j]

theorem encL_inv {n : ℕ} (a : BFn n) (l : List ℕ) :
    encL (invF a) l = encL a l ^^^ (2 ^ l.length - 1) := by
  apply Nat.eq_of_testBit_eq
  intro j
  rw [Nat.testBit_xor, Nat.testBit_two_pow_sub_one, encL_testBit, encL_testBit]
  by_cases h : j < l.length
  · simp [h]
  · rw [List.getD_eq_default _ _ (by simp; omega), List.getD_eq_default _ _ (by simp; omega)]
    simp [h]

theorem encL_and {n : ℕ} (a b : BFn n) (l : List ℕ) :
    encL (meetF a b) l = encL a l &&& encL b l := by
  apply Nat.eq_of_testBit_eq
  intro j
  rw [Nat.testBit_and, encL_testBit, encL_testBit, encL_testBit]
  by_cases h : j < l.length
  · simp [h]
  · rw [List.getD_eq_default _ _ (by simp; omega), List.getD_eq_default _ _ (by simp; omega),
      List.getD_eq_default _ _ (by simp; omega)]
    rfl

theorem encL_or {n : ℕ} (a b : BFn n) (l : List ℕ) :
    encL (joinF a b) l = encL a l ||| encL b l := by
  apply Nat.eq_of_testBit_eq
  intro j
  rw [Nat.testBit_or, encL_testBit, encL_testBit, encL_testBit]
  by_cases h : j < l.length
  · simp [h]
  · rw [List.getD_eq_default _ _ (by simp; omega), List.getD_eq_default _ _ (by simp; omega),
      List.getD_eq_default _ _ (by simp; omega)]
    rfl

theorem bits_le {m y s ws} (h : NatRun m y s ws) (hl : ws.length = s+1) (i j : Nat)
    (hw : ∀ a ∈ ws, a.testBit i ≤ a.testBit j) : y.testBit i ≤ y.testBit j := by
  induction h using Run.fold with
  | done => exact hw _ (by simp)
  | perm hp _ ih =>
    exact ih (hp.length_eq.trans hl) (fun a ha => hw a (hp.mem_iff.1 ha))
  | one neg save h ih =>
    have hh := run_len h
    cases save <;> simp [kept] at hh hl <;> omega
  | two conj ka kb h ih =>
    have hh := run_len h
    cases ka <;> cases kb <;> simp [kept] at hh hl <;> try omega
    apply ih (by simp [kept]; omega)
    have ha := hw _ List.mem_cons_self
    have hb := hw _ (List.mem_cons_of_mem _ List.mem_cons_self)
    intro a had
    simp only [kept, Bool.false_eq_true, ite_false, List.mem_cons] at had
    rcases had with rfl | ht
    · cases conj <;> simp only [ite_true, Bool.false_eq_true, ite_false, Nat.testBit_or, Nat.testBit_and] <;>
        first | exact Bool.or_le_or ha hb | exact Bool.and_le_and ha hb | grind
    · exact hw _ (by simp [ht])

theorem extend_run {α inv meet join y s t a r} (h : @Run α inv meet join y s (a::r))
    (hle : s ≤ t) : Run inv meet join y t (a::r) := by
  induction t, hle using Nat.le_induction with
  | base => exact h
  | succ t hle ih => exact Run.one false false ih

open Classical in
theorem run_nil {α inv meet join y t} (h : @Run α inv meet join y t []) : False := by
  have key : ∀ t ws, @Run α inv meet join y t ws → ws ≠ [] := by
    intro t ws h
    induction h using Run.fold with
    | done => simp
    | perm hp _ ih => exact fun he => ih (List.Perm.eq_nil (he ▸ hp))
    | one => simp
    | two => simp
  exact key t [] h rfl

def isort (l : List ℕ) : List ℕ := l.insertionSort (· ≤ ·)

inductive BT where
  | lf : BT
  | nd : BT → List ℕ → BT → BT

def leqL : List ℕ → List ℕ → Bool
  | [], [] => true
  | a :: s, b :: t => Nat.beq a b && leqL s t
  | _, _ => false

theorem leqL_eq : ∀ a b : List ℕ, leqL a b = true → a = b
  | [], [], _ => rfl
  | a :: s, b :: t, h => by
      simp only [leqL, Bool.and_eq_true] at h
      rw [Nat.eq_of_beq_eq_true h.1, leqL_eq s t h.2]
  | [], _ :: _, h => by simp [leqL] at h
  | _ :: _, [], h => by simp [leqL] at h

theorem leqL_self : ∀ a : List ℕ, leqL a a = true
  | [] => rfl
  | a :: s => by simp [leqL, leqL_self s]

def ltL : List ℕ → List ℕ → Bool
  | [], [] => false
  | [], _ :: _ => true
  | _ :: _, [] => false
  | a :: s, b :: t => Nat.blt a b || (Nat.beq a b && ltL s t)

def BT.mem : BT → List ℕ → Bool
  | .lf, _ => false
  | .nd l k r, x => leqL x k || (if ltL x k then l.mem x else r.mem x)

def BT.toList : BT → List (List ℕ)
  | .lf => []
  | .nd l k r => l.toList ++ k :: r.toList

theorem BT.mem_toList : ∀ (T : BT) (x : List ℕ), T.mem x = true → x ∈ T.toList
  | .lf, x, h => by simp [BT.mem] at h
  | .nd l k r, x, hm => by
      simp only [BT.mem, Bool.or_eq_true] at hm
      simp only [BT.toList, List.mem_append, List.mem_cons]
      rcases hm with he | hm
      · exact Or.inr (Or.inl (leqL_eq x k he))
      · split at hm
        · exact Or.inl (BT.mem_toList l x hm)
        · exact Or.inr (Or.inr (BT.mem_toList r x hm))

theorem all_app {α : Type} {p : α → Bool} {A B : List α} (ha : A.all p = true) (hb : B.all p = true) :
    (A ++ B).all p = true := by
  rw [List.all_append, ha, hb]; rfl

theorem cover {p : List ℕ → List (ℕ × ℕ) → Bool} (T : BT) (L : List (List ℕ × List (ℕ × ℕ)))
    (hK : T.toList = L.map Prod.fst) (hL : L.all (fun kh => p kh.1 kh.2) = true) :
    ∀ x, T.mem x = true → ∃ h, p x h = true := by
  intro x hx
  have h1 := BT.mem_toList T x hx
  rw [hK, List.mem_map] at h1
  obtain ⟨kh, hkh, rfl⟩ := h1
  exact ⟨kh.2, List.all_eq_true.1 hL kh hkh⟩

def accD (d : ℕ) : List ℕ → ℕ
  | [] => 0
  | w :: t => Nat.lor (Nat.xor w (Nat.shiftRight w d)) (accD d t)

def accM (q : ℕ) : List ℕ → ℕ
  | [] => 0
  | w :: t => bif Nat.testBit w q then accM q t else Nat.lor w (accM q t)

theorem accD_of (d i : ℕ) : ∀ (ws : List ℕ) (w : ℕ), w ∈ ws → w.testBit i ≠ w.testBit (d + i) →
    (accD d ws).testBit i = true
  | [], w, hw, _ => by simp at hw
  | u :: t, w, hw, hne => by
      have e : accD d (u :: t) = (u ^^^ (u >>> d)) ||| accD d t := rfl
      rw [e, Nat.testBit_or, Nat.testBit_xor, Nat.testBit_shiftRight, Bool.or_eq_true]
      rcases List.mem_cons.1 hw with rfl | hw'
      · left; cases h1 : w.testBit i <;> cases h2 : w.testBit (d + i) <;> simp_all
      · right; exact accD_of d i t w hw' hne

theorem accM_of (q p : ℕ) : ∀ (ws : List ℕ) (w : ℕ), w ∈ ws → w.testBit p = true →
    w.testBit q = false → (accM q ws).testBit p = true
  | [], w, hw, _, _ => by simp at hw
  | u :: t, w, hw, hp, hq => by
      rcases List.mem_cons.1 hw with rfl | hw'
      · have e : accM q (w :: t) = w ||| accM q t := by simp [accM, hq]
        rw [e, Nat.testBit_or, hp, Bool.true_or]
      · have ih := accM_of q p t w hw' hp hq
        cases hu : Nat.testBit u q
        · have e : accM q (u :: t) = u ||| accM q t := by simp [accM, hu]
          rw [e, Nat.testBit_or, ih, Bool.or_true]
        · have e : accM q (u :: t) = accM q t := by simp [accM, hu]
          rw [e, ih]

theorem land_sub {R X i : ℕ} (h : Nat.beq (Nat.land R X) R = true) (hi : R.testBit i = true) :
    X.testBit i = true := by
  have he : (R &&& X) = R := Nat.eq_of_beq_eq_true h
  have h2 := congrArg (fun z => Nat.testBit z i) he
  simp only [Nat.testBit_and, hi, Bool.true_and] at h2
  exact h2

theorem land_of {R X : ℕ} (h : ∀ i, R.testBit i = true → X.testBit i = true) :
    Nat.beq (Nat.land R X) R = true := by
  have he : (R &&& X) = R := by
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_and]
    cases hi : R.testBit i
    · rfl
    · rw [h i hi]; rfl
  exact Nat.beq_eq_true_eq _ _ ▸ he

def distOK (pD : List (ℕ × ℕ)) (ws : List ℕ) : Bool :=
  pD.all fun dr => Nat.beq (Nat.land dr.2 (accD dr.1 ws)) dr.2

def monoOK (pM : List (ℕ × ℕ)) (ws : List ℕ) : Bool :=
  pM.all fun qp => Nat.beq (Nat.land qp.2 (accM qp.1 ws)) qp.2

def via (y : ℕ) (pD pM : List (ℕ × ℕ)) (t : ℕ) (ws : List ℕ) : Bool :=
  Nat.ble ws.length (t + 1) && (t != 0 || leqL ws [y]) && distOK pD ws &&
    (ws.length != t + 1 || monoOK pM ws)

def prsOK (m y : ℕ) (pD pM : List (ℕ × ℕ)) : Bool :=
  pD.all (fun dr => Nat.beq (Nat.land dr.2 (Nat.xor y (Nat.shiftRight y dr.1))) dr.2 &&
    Nat.beq (Nat.land dr.2 (Nat.xor m (Nat.shiftRight m dr.1))) 0) &&
  pM.all (fun qp => Nat.beq (Nat.land qp.2 y) qp.2 && !Nat.testBit y qp.1)

theorem land_zero {R X i : ℕ} (h : Nat.beq (Nat.land R X) 0 = true) (hi : R.testBit i = true) :
    X.testBit i = false := by
  have he : (R &&& X) = 0 := Nat.eq_of_beq_eq_true h
  have h2 := congrArg (fun z => Nat.testBit z i) he
  simp only [Nat.testBit_and, hi, Bool.true_and, Nat.zero_testBit] at h2
  exact h2

theorem via_sound {m y : ℕ} {pD pM : List (ℕ × ℕ)} (hp : prsOK m y pD pM = true) {t : ℕ}
    {ws : List ℕ} (h : NatRun m y t ws) : via y pD pM t ws = true := by
  simp only [prsOK, Bool.and_eq_true, List.all_eq_true] at hp
  have hl := run_len h
  simp only [via, Bool.and_eq_true, Bool.or_eq_true]
  refine ⟨⟨⟨by rw [Nat.ble_eq]; exact hl, ?_⟩, ?_⟩, ?_⟩
  · rcases Nat.eq_zero_or_pos t with rfl | ht
    · right; rw [zero_done h rfl]; exact leqL_self _
    · left; simp only [bne_iff_ne, ne_eq]; omega
  · simp only [distOK, List.all_eq_true]
    intro dr hdr
    apply land_of
    intro i hi
    have h12 := hp.1 dr hdr
    have hy : (y ^^^ (y >>> dr.1)).testBit i = true := land_sub h12.1 hi
    have hmx : (m ^^^ (m >>> dr.1)).testBit i = false := land_zero h12.2 hi
    simp only [Nat.testBit_xor, Nat.testBit_shiftRight] at hy hmx
    have hmm : m.testBit i = m.testBit (dr.1 + i) := by
      cases h1 : m.testBit i <;> cases h2 : m.testBit (dr.1 + i) <;> simp_all
    by_contra hc
    have hall : ∀ w ∈ ws, w.testBit i = w.testBit (dr.1 + i) := by
      intro w hw
      by_contra hne
      exact hc (accD_of dr.1 i ws w hw hne)
    have := run_bits h i (dr.1 + i) hmm hall
    rw [this] at hy; simp at hy
  · by_cases hlen : ws.length = t + 1
    · right
      simp only [monoOK, List.all_eq_true]
      intro qp hqp
      have h1 := hp.2 qp hqp
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at h1
      apply land_of
      intro p hpP
      have hyp : y.testBit p = true := land_sub h1.1 hpP
      by_contra hc
      have hle : ∀ w ∈ ws, w.testBit p ≤ w.testBit qp.1 := by
        intro w hw
        cases h2 : w.testBit p
        · exact Bool.false_le _
        · cases h3 : w.testBit qp.1
          · exact absurd (accM_of qp.1 p ws w hw h2 h3) hc
          · exact le_refl _
      have := bits_le h hlen p qp.1 hle
      rw [hyp, h1.2] at this
      exact absurd this (by decide)
    · left; simpa using hlen

def actL : List ℕ → ℕ → ℕ
  | [], _ => 0
  | p :: ps, w => Nat.bit (w.testBit p) (actL ps w)

theorem actL_testBit : ∀ (pi : List ℕ) (w k : ℕ),
    (actL pi w).testBit k = (pi[k]?.map w.testBit).getD false
  | [], w, k => by simp [actL]
  | p :: ps, w, 0 => by simp [actL, Nat.testBit_bit_zero]
  | p :: ps, w, k + 1 => by simp [actL, Nat.testBit_bit_succ, actL_testBit ps w k]

theorem actL_and (pi : List ℕ) (a b : ℕ) : actL pi (a &&& b) = actL pi a &&& actL pi b := by
  apply Nat.eq_of_testBit_eq; intro k
  rw [Nat.testBit_and, actL_testBit, actL_testBit, actL_testBit]
  cases pi[k]? <;> simp [Nat.testBit_and]

theorem actL_or (pi : List ℕ) (a b : ℕ) : actL pi (a ||| b) = actL pi a ||| actL pi b := by
  apply Nat.eq_of_testBit_eq; intro k
  rw [Nat.testBit_or, actL_testBit, actL_testBit, actL_testBit]
  cases pi[k]? <;> simp [Nat.testBit_or]

theorem actL_xor (pi : List ℕ) (a b : ℕ) : actL pi (a ^^^ b) = actL pi a ^^^ actL pi b := by
  apply Nat.eq_of_testBit_eq; intro k
  rw [Nat.testBit_xor, actL_testBit, actL_testBit, actL_testBit]
  cases pi[k]? <;> simp [Nat.testBit_xor]

theorem run_act {m y : ℕ} (pi : List ℕ) (hm : actL pi m = m) (hy : actL pi y = y) {t : ℕ}
    {ws : List ℕ} (h : NatRun m y t ws) : NatRun m y t (ws.map (actL pi)) := by
  have h2 := Run.map (actL pi) (inv' := (· ^^^ m)) (meet' := (· &&& ·)) (join' := (· ||| ·))
    (fun a => by simp only [actL_xor, hm]) (fun a b => actL_and pi a b) (fun a b => actL_or pi a b) h
  rwa [hy] at h2

def symOK (m y : ℕ) (G : List (List ℕ)) : Bool :=
  G.all fun pi => Nat.beq (actL pi m) m && Nat.beq (actL pi y) y

theorem symOK_mem {m y : ℕ} {G : List (List ℕ)} (hG : symOK m y G = true) {pi : List ℕ}
    (hpi : pi ∈ G) : actL pi m = m ∧ actL pi y = y := by
  have := List.all_eq_true.1 hG pi hpi
  simp only [Bool.and_eq_true] at this
  exact ⟨Nat.eq_of_beq_eq_true this.1, Nat.eq_of_beq_eq_true this.2⟩

def hfind (G : List (List ℕ)) (T : BT) (t : ℕ) (h : List (ℕ × ℕ)) (tag : ℕ) (ys : List ℕ) : Bool :=
  match h.lookup tag with
  | some j =>
    match G[j]? with
    | some pi => T.mem (t :: isort (ys.map (actL pi)))
    | none => false
  | none => false

theorem hfind_false {m y : ℕ} {G : List (List ℕ)} (hG : symOK m y G = true) (T : BT) (t : ℕ)
    (ih : ∀ ws, NatRun m y t ws → T.mem (t :: isort ws) = false)
    (h : List (ℕ × ℕ)) (tag : ℕ) {ys : List ℕ} (hys : NatRun m y t ys) : hfind G T t h tag ys = false := by
  unfold hfind
  split
  · split
    · rename_i pi hpi
      have hmem : pi ∈ G := List.mem_of_getElem? hpi
      obtain ⟨hm, hy⟩ := symOK_mem hG hmem
      exact ih _ (run_act pi hm hy hys)
    · rfl
  · rfl

def stepOK (m y : ℕ) (pD pM : List (ℕ × ℕ)) (G : List (List ℕ)) (T : BT) :
    List ℕ → List (ℕ × ℕ) → Bool
  | [], _ => false
  | 0 :: _, _ => false
  | (t + 1) :: es, h => !(next m (t + 2 - es.length) es
      (fun tag ys => via y pD pM t ys && !T.mem (t :: isort ys) && !hfind G T t h tag ys))

theorem closure_sound {m y : ℕ} {pD pM : List (ℕ × ℕ)} {G : List (List ℕ)} (T : BT)
    (hp : prsOK m y pD pM = true) (hG : symOK m y G = true)
    (hT : ∀ x, T.mem x = true → ∃ h, stepOK m y pD pM G T x h = true) :
    ∀ t ws, NatRun m y t ws → T.mem (t :: isort ws) = false := by
  intro t
  induction t with
  | zero =>
    intro ws _
    cases hm : T.mem (0 :: isort ws)
    · rfl
    · obtain ⟨h, hs⟩ := hT _ hm
      simp [stepOK] at hs
  | succ t ih =>
    intro ws hw
    cases hm : T.mem ((t + 1) :: isort ws)
    · rfl
    · obtain ⟨h, hs⟩ := hT _ hm
      simp only [stepOK, Bool.not_eq_true'] at hs
      have hperm : (isort ws).Perm ws := List.perm_insertionSort _ _
      have hr : NatRun m y (t + 1) (isort ws) := Run.perm hperm.symm hw
      have hn := next_complete hr t rfl (isort ws) (List.Perm.refl _)
        (fun tag ys => via y pD pM t ys && !T.mem (t :: isort ys) && !hfind G T t h tag ys)
        (fun tag ys hys => by simp [via_sound hp hys, ih ys hys, hfind_false hG T t ih h tag hys])
      rw [hn] at hs; cases hs

def rootOK (y : ℕ) (pD pM : List (ℕ × ℕ)) (G : List (List ℕ)) (T : BT) (cap : ℕ) (zs : List ℕ) : Bool :=
  !via y pD pM cap zs || T.mem (cap :: isort zs) || G.any (fun pi => T.mem (cap :: isort (zs.map (actL pi))))

theorem cert_core {m y : ℕ} {xs : List ℕ} {pD pM : List (ℕ × ℕ)} {G : List (List ℕ)} {T : BT} {cap : ℕ}
    (hp : prsOK m y pD pM = true) (hG : symOK m y G = true)
    (hT : ∀ x, T.mem x = true → ∃ h, stepOK m y pD pM G T x h = true)
    (hi : xs.sublists.all (rootOK y pD pM G T cap) = true)
    {s' : ℕ} (hs' : s' ≤ cap) {ws : List ℕ} (hsub : ws.Sublist xs) (hr : NatRun m y s' ws) : False := by
  have hmem := List.all_eq_true.1 hi _ (List.mem_sublists.2 hsub)
  revert hr hmem
  cases ws with
  | nil => intro hr _; exact run_nil hr
  | cons a r =>
    intro hr hmem
    have hcap : NatRun m y cap (a :: r) := extend_run hr hs'
    have hd := via_sound hp hcap
    have hc := closure_sound T hp hG hT cap (a :: r) hcap
    have hg : (G.any fun pi => T.mem (cap :: isort ((a :: r).map (actL pi)))) = false := by
      rw [List.any_eq_false]
      intro pi hpi
      obtain ⟨hm, hy⟩ := symOK_mem hG hpi
      rw [closure_sound T hp hG hT cap _ (run_act pi hm hy hcap)]
      simp
    unfold rootOK at hmem
    rw [hd, hc, hg] at hmem
    simp at hmem

theorem lb_cert {n : ℕ} (f : BFn n) (l : List ℕ) (m y : ℕ) (xs : List ℕ)
    (pD pM : List (ℕ × ℕ)) (G : List (List ℕ)) (T : BT) (cap lb : ℕ)
    (hlb : cap + 1 = lb)
    (hm : m = 2 ^ l.length - 1)
    (hy : encL f l = y)
    (hxs : (List.ofFn fun (i : Fin n) => (fun x : Fin n → Bool => x i)).map
      (fun a => encL a l) = xs)
    (hnc : ∃ a b : Fin n → Bool, f a ≠ f b)
    (hp : prsOK m y pD pM = true) (hG : symOK m y G = true)
    (hT : ∀ x, T.mem x = true → ∃ h, stepOK m y pD pM G T x h = true)
    (hi : xs.sublists.all (rootOK y pD pM G T cap) = true) :
    ∀ s, HasCircuitSize n f s → lb ≤ s := by
  intro s h
  by_contra hlt
  obtain ⟨s', hs', ws, hsub, hrun⟩ := exists_run f hnc s h
  have hr : NatRun m (encL f l) s' (ws.map fun a => encL a l) :=
    Run.map (fun a : BFn n => encL a l) (fun a => by rw [hm]; exact encL_inv a l)
      (fun a b => encL_and a b l) (fun a b => encL_or a b l) hrun
  rw [hy] at hr
  have hsub' : (ws.map fun a => encL a l).Sublist xs := by rw [← hxs]; exact hsub.map _
  exact cert_core hp hG hT hi (by omega) hsub' hr

def idx6 (x : Fin 6 → Bool) : ℕ :=
  (if x 0 then 2 ^ 0 else 0) + (if x 1 then 2 ^ 1 else 0) + (if x 2 then 2 ^ 2 else 0) +
    (if x 3 then 2 ^ 3 else 0) + (if x 4 then 2 ^ 4 else 0) + (if x 5 then 2 ^ 5 else 0)

theorem sum_eq (x : Fin 6 → Bool) : (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0) = idx6 x := by
  rw [Fin.sum_univ_six]; rfl

namespace R0

namespace B0

def L_ : List ℕ := [7,9,11,13,14,15,17,22,26,27,28,29,30,33,35,37,38,39,41,54,58,60]
def M_ : ℕ := 4194303
def Y_ : ℕ := 973424
def XS_ : List ℕ := [453231,1790901,2858169,3415870,3678144,4186112]
def PD_ : List (ℕ × ℕ) := [(1,636744),(2,879852),(3,459070),(5,44195),(12,669),(7,18372),(17,23),(4,145367),(8,5290)]
def PM_ : List (ℕ × ℕ) := [(0,973424),(20,973424),(2,973424),(21,973424),(13,973424),(16,973424)]
def G_ : List (List ℕ) := [[0,1,3,2,4,5,6,7,10,11,8,9,12,13,15,14,16,17,18,19,21,20]]

def z0 : ℕ := 453231
def z1 : ℕ := 2858169
def z2 : ℕ := 1790901
def z3 : ℕ := 3678144
def z4 : ℕ := 3415870
def z5 : ℕ := 4186112
def z6 : ℕ := 725169
def z7 : ℕ := 453184
def z8 : ℕ := 3940350
def z9 : ℕ := 2624
def z10 : ℕ := 1336134
def z11 : ℕ := 450560
def z12 : ℕ := 4194240
def z13 : ℕ := 8191
def z14 : ℕ := 1053492
def z15 : ℕ := 778433
def z16 : ℕ := 3923901
def z17 : ℕ := 516159
def z18 : ℕ := 1790772
def z19 : ℕ := 1785856
def z20 : ℕ := 3741072
def z21 : ℕ := 4188736
def z22 : ℕ := 148005
def z23 : ℕ := 4194110
def z24 : ℕ := 3672640
def z25 : ℕ := 2858745
def z26 : ℕ := 742069
def z27 : ℕ := 3940158
def z28 : ℕ := 1577856
def z29 : ℕ := 3670016
def z30 : ℕ := 4128751
def z31 : ℕ := 4188783
def z32 : ℕ := 1579968
def z33 : ℕ := 3415934
def z34 : ℕ := 4120576
def z35 : ℕ := 1317694
def z36 : ℕ := 1790129
def z37 : ℕ := 3891189
def z38 : ℕ := 4153279
def z39 : ℕ := 264750
def z40 : ℕ := 3940288
def z41 : ℕ := 4194048
def z42 : ℕ := 4191157
def z43 : ℕ := 2096127
def z44 : ℕ := 3604351
def z45 : ℕ := 2088960
def z46 : ℕ := 3407872
def z47 : ℕ := 3153664
def z48 : ℕ := 3412788
def z49 : ℕ := 3907577
def z50 : ℕ := 3940222
def z51 : ℕ := 4128704
def z52 : ℕ := 4193465
def z53 : ℕ := 4169663
def z54 : ℕ := 3415096
def z55 : ℕ := 1793013
def z56 : ℕ := 3145471
def z57 : ℕ := 182829
def z58 : ℕ := 1725349
def z59 : ℕ := 3137536
def z60 : ℕ := 2858040
def z61 : ℕ := 4153150
def z62 : ℕ := 4123247
def z63 : ℕ := 3677952
def z64 : ℕ := 3915776
def z65 : ℕ := 4191028
def z66 : ℕ := 4194303
def z67 : ℕ := 150117
def z68 : ℕ := 412207
def z69 : ℕ := 1790000
def z70 : ℕ := 4168889
def z71 : ℕ := 1200949
def z72 : ℕ := 4144
def z73 : ℕ := 4193336
def z74 : ℕ := 4177920
def z75 : ℕ := 2850816
def z76 : ℕ := 3678016
def z77 : ℕ := 4145152
def z78 : ℕ := 741553
def z79 : ℕ := 3678080
def z80 : ℕ := 458751
def z81 : ℕ := 2629312
def z82 : ℕ := 2403402
def z83 : ℕ := 1790773
def z84 : ℕ := 4123200
def z85 : ℕ := 4186047
def z86 : ℕ := 3923129
def z87 : ℕ := 453166
def z88 : ℕ := 4194175
def z89 : ℕ := 4190256
def z90 : ℕ := 8128
def z91 : ℕ := 524480
def z92 : ℕ := 2855089
def z93 : ℕ := 2858681
def z94 : ℕ := 3596288
def z95 : ℕ := 4191632
def z96 : ℕ := 1572864
def z97 : ℕ := 1047295
def z98 : ℕ := 262206
def z99 : ℕ := 1040384
def z100 : ℕ := 516096
def z101 : ℕ := 2874553
def z102 : ℕ := 3153728
def z103 : ℕ := 3415854
def z104 : ℕ := 4161536
def z105 : ℕ := 1043183
def z106 : ℕ := 1575488
def z107 : ℕ := 3153724
def z108 : ℕ := 527040
def z109 : ℕ := 531136
def z110 : ℕ := 2560
def z111 : ℕ := 3932160
def z112 : ℕ := 457343
def z113 : ℕ := 778240
def z114 : ℕ := 3416063
def z115 : ℕ := 4188672
def z116 : ℕ := 453221
def z117 : ℕ := 1577908
def z118 : ℕ := 3940286
def z119 : ℕ := 2858233
def z120 : ℕ := 3598959
def z121 : ℕ := 3412016
def z122 : ℕ := 4194112
def z123 : ℕ := 977647
def z124 : ℕ := 981743
def z125 : ℕ := 759993
def z126 : ℕ := 4190385
def z127 : ℕ := 4186624
def z128 : ℕ := 4186950
def z129 : ℕ := 3923965
def z130 : ℕ := 2367038
def z131 : ℕ := 3906745
def z132 : ℕ := 3120313
def z133 : ℕ := 3677120
def z134 : ℕ := 1790645
def z135 : ℕ := 4191104
def z136 : ℕ := 3743696
def z137 : ℕ := 3440510
def z138 : ℕ := 4193279
def z139 : ℕ := 453359
def z140 : ℕ := 1725365
def z141 : ℕ := 5520
def z142 : ℕ := 7998
def z143 : ℕ := 147456
def z144 : ℕ := 213045
def z145 : ℕ := 1786405
def z146 : ℕ := 1790897
def z147 : ℕ := 3415860
def z148 : ℕ := 3678207
def z149 : ℕ := 3825600
def z150 : ℕ := 3563326
def z151 : ℕ := 453230
def z152 : ℕ := 3678192
def z153 : ℕ := 737409
def z154 : ℕ := 2055103
def z155 : ℕ := 3891136
def z156 : ℕ := 3414846
def z157 : ℕ := 2875069
def z158 : ℕ := 4190976
def z159 : ℕ := 3604286
def z160 : ℕ := 2094005
def z161 : ℕ := 2628736
def z162 : ℕ := 3413310
def z163 : ℕ := 5045
def z164 : ℕ := 268862
def z165 : ℕ := 524287
def z166 : ℕ := 1790900
def z167 : ℕ := 3825637
def z168 : ℕ := 3563327
def z169 : ℕ := 1774513
def z170 : ℕ := 1774517
def z171 : ℕ := 1790389
def z172 : ℕ := 3153716
def z173 : ℕ := 518783
def z174 : ℕ := 4191679
def z175 : ℕ := 4128767
def z176 : ℕ := 3151120
def z177 : ℕ := 4194293
def z178 : ℕ := 1049408
def z179 : ℕ := 453120
def z180 : ℕ := 3120831
def z181 : ℕ := 1315636
def z182 : ℕ := 1343487
def z183 : ℕ := 2091631
def z184 : ℕ := 3735552
def z185 : ℕ := 4186175
def z186 : ℕ := 4188718
def z187 : ℕ := 3678196
def z188 : ℕ := 742325
def z189 : ℕ := 741557
def z190 : ℕ := 1335296
def z191 : ℕ := 3678160
def z192 : ℕ := 3932097
def z193 : ℕ := 2030575
def z194 : ℕ := 262144
def z195 : ℕ := 3415808
def z196 : ℕ := 4194302
def z197 : ℕ := 1053440
def z198 : ℕ := 4150197
def z199 : ℕ := 4153343
def z200 : ℕ := 2023424
def z201 : ℕ := 188481
def z202 : ℕ := 270142
def z203 : ℕ := 720896
def z204 : ℕ := 3940334
def z205 : ℕ := 3415868
def z206 : ℕ := 1315638
def z207 : ℕ := 4191504
def z208 : ℕ := 3964870
def z209 : ℕ := 3144889
def z210 : ℕ := 453247
def z211 : ℕ := 2671
def z212 : ℕ := 1794047
def z213 : ℕ := 1642896
def z214 : ℕ := 1831925
def z215 : ℕ := 2061303
def z216 : ℕ := 2094015
def z217 : ℕ := 4194287
def z218 : ℕ := 4194237
def z219 : ℕ := 1048832
def z220 : ℕ := 4186305
def z221 : ℕ := 1311494
def z222 : ℕ := 4005822
def z223 : ℕ := 4194239
def z224 : ℕ := 3145728
def z225 : ℕ := 270402
def z226 : ℕ := 1825725
def z227 : ℕ := 3920821
def z228 : ℕ := 1315646
def z229 : ℕ := 4186944
def z230 : ℕ := 4169534
def z231 : ℕ := 65552
def z232 : ℕ := 450607
def z233 : ℕ := 528512
def z234 : ℕ := 3675520
def z235 : ℕ := 1040639
def z236 : ℕ := 3669823
def z237 : ℕ := 1502063
def z238 : ℕ := 786431
def z239 : ℕ := 1065732
def z240 : ℕ := 974848
def z241 : ℕ := 4194174
def z242 : ℕ := 3469134
def z243 : ℕ := 3883008
def z244 : ℕ := 4186661
def z245 : ℕ := 532416
def z246 : ℕ := 2104376
def z247 : ℕ := 2053047
def z248 : ℕ := 1580992
def z249 : ℕ := 2859007
def z250 : ℕ := 3432254
def z251 : ℕ := 3743743
def z252 : ℕ := 451109
def z253 : ℕ := 4136895
def z254 : ℕ := 24640
def z255 : ℕ := 3604335
def z256 : ℕ := 264814
def z257 : ℕ := 287302
def z258 : ℕ := 1790848
def z259 : ℕ := 1048576
def z260 : ℕ := 1506175
def z261 : ℕ := 3888053
def z262 : ℕ := 3889077
def z263 : ℕ := 780993
def z264 : ℕ := 73727
def z265 : ℕ := 4186368
def z266 : ℕ := 2053045
def z267 : ℕ := 1792949
def z268 : ℕ := 1318718
def z269 : ℕ := 4186128
def z270 : ℕ := 4186176
def z271 : ℕ := 2858235
def z272 : ℕ := 1790965
def z273 : ℕ := 2882809
def z274 : ℕ := 3675008
def z275 : ℕ := 131105
def z276 : ℕ := 589952
def z277 : ℕ := 3874801
def z278 : ℕ := 3410478
def z279 : ℕ := 3891125
def z280 : ℕ := 2089927
def z281 : ℕ := 3907321
def z282 : ℕ := 5567
def z283 : ℕ := 182893
def z284 : ℕ := 191041
def z285 : ℕ := 412206
def z286 : ℕ := 444975
def z287 : ℕ := 521663
def z288 : ℕ := 1823669
def z289 : ℕ := 4185918
def z290 : ℕ := 725681
def z291 : ℕ := 3677888
def z292 : ℕ := 3907513
def z293 : ℕ := 3120315
def z294 : ℕ := 3128571
def z295 : ℕ := 3866561
def z296 : ℕ := 165929
def z297 : ℕ := 286726
def z298 : ℕ := 1565567
def z299 : ℕ := 742065
def z300 : ℕ := 1317684
def z301 : ℕ := 3670848
def z302 : ℕ := 3934784
def z303 : ℕ := 3934830
def z304 : ℕ := 2854960
def z305 : ℕ := 2080768
def z306 : ℕ := 3841984
def z307 : ℕ := 3579710
def z308 : ℕ := 1044657
def z309 : ℕ := 3940336
def z310 : ℕ := 712897
def z311 : ℕ := 3481406
def z312 : ℕ := 757937
def z313 : ℕ := 245821
def z314 : ℕ := 3672576
def z315 : ℕ := 2096117
def z316 : ℕ := 1786368
def z317 : ℕ := 3604350
def z318 : ℕ := 725040
def z319 : ℕ := 2087871
def z320 : ℕ := 3415614
def z321 : ℕ := 3842025
def z322 : ℕ := 3907001
def z323 : ℕ := 2048000
def z324 : ℕ := 4187136
def z325 : ℕ := 4193024
def z326 : ℕ := 1577780
def z327 : ℕ := 1790641
def z328 : ℕ := 3579711
def z329 : ℕ := 4011474
def z330 : ℕ := 4660
def z331 : ℕ := 150127
def z332 : ℕ := 152501
def z333 : ℕ := 253953
def z334 : ℕ := 254015
def z335 : ℕ := 254145
def z336 : ℕ := 453167
def z337 : ℕ := 3741119
def z338 : ℕ := 1266485
def z339 : ℕ := 529024
def z340 : ℕ := 4169727
def z341 : ℕ := 737280
def z342 : ℕ := 4194047
def z343 : ℕ := 778369
def z344 : ℕ := 779207
def z345 : ℕ := 1052720
def z346 : ℕ := 1055488
def z347 : ℕ := 1056767
def z348 : ℕ := 1069876
def z349 : ℕ := 1310720
def z350 : ℕ := 1335558
def z351 : ℕ := 2056192
def z352 : ℕ := 4186884
def z353 : ℕ := 3964864
def z354 : ℕ := 1336263
def z355 : ℕ := 1339214
def z356 : ℕ := 1501807
def z357 : ℕ := 1564991
def z358 : ℕ := 3929553
def z359 : ℕ := 4005694
def z360 : ℕ := 453312
def z361 : ℕ := 445039
def z362 : ℕ := 526912
def z363 : ℕ := 453220
def z364 : ℕ := 3858368
def z365 : ℕ := 3596094
def z366 : ℕ := 757945
def z367 : ℕ := 180224
def z368 : ℕ := 180773
def z369 : ℕ := 267582
def z370 : ℕ := 1043055
def z371 : ℕ := 451108
def z372 : ℕ := 2091584
def z373 : ℕ := 2875065
def z374 : ℕ := 3120825
def z375 : ℕ := 456080
def z376 : ℕ := 528560
def z377 : ℕ := 770177
def z378 : ℕ := 3448638
def z379 : ℕ := 1818624
def z380 : ℕ := 1820713
def z381 : ℕ := 1823677
def z382 : ℕ := 1825789
def z383 : ℕ := 3333949
def z384 : ℕ := 3596095
def z385 : ℕ := 3858349
def z386 : ℕ := 3858413
def z387 : ℕ := 3918381
def z388 : ℕ := 3920049
def z389 : ℕ := 3922877
def z390 : ℕ := 3923772
def z391 : ℕ := 3923840
def z392 : ℕ := 3923893
def z393 : ℕ := 3923904
def z394 : ℕ := 3923957
def z395 : ℕ := 3923967
def z396 : ℕ := 4182965
def z397 : ℕ := 4186045
def z398 : ℕ := 4186111
def z399 : ℕ := 727793
def z400 : ℕ := 741941
def z401 : ℕ := 2268217
def z402 : ℕ := 2792617
def z403 : ℕ := 3412532
def z404 : ℕ := 782577
def z405 : ℕ := 2050606
def z406 : ℕ := 2053055
def z407 : ℕ := 2055167
def z408 : ℕ := 1317438
def z409 : ℕ := 2857145
def z410 : ℕ := 1579712
def z411 : ℕ := 1579840
def z412 : ℕ := 1725236
def z413 : ℕ := 1725237
def z414 : ℕ := 3415864
def z415 : ℕ := 2858041
def z416 : ℕ := 2858168
def z417 : ℕ := 4193408
def z418 : ℕ := 3414836
def z419 : ℕ := 4128512
def z420 : ℕ := 4087614
def z421 : ℕ := 3120889
def z422 : ℕ := 453375
def z423 : ℕ := 1790967
def z424 : ℕ := 7167
def z425 : ℕ := 8127
def z426 : ℕ := 8175
def z427 : ℕ := 24769
def z428 : ℕ := 25414
def z429 : ℕ := 32767
def z430 : ℕ := 65599
def z431 : ℕ := 71056
def z432 : ℕ := 133729
def z433 : ℕ := 147489
def z434 : ℕ := 147968
def z435 : ℕ := 148004
def z436 : ℕ := 150053
def z437 : ℕ := 150061
def z438 : ℕ := 150080
def z439 : ℕ := 152117
def z440 : ℕ := 191087
def z441 : ℕ := 218037
def z442 : ℕ := 262692
def z443 : ℕ := 264704
def z444 : ℕ := 264768
def z445 : ℕ := 271174
def z446 : ℕ := 287558
def z447 : ℕ := 395823
def z448 : ℕ := 412271
def z449 : ℕ := 453165
def z450 : ℕ := 475199
def z451 : ℕ := 516143
def z452 : ℕ := 516158
def z453 : ℕ := 516223
def z454 : ℕ := 516351
def z455 : ℕ := 595344
def z456 : ℕ := 676517
def z457 : ℕ := 3899392
def z458 : ℕ := 3907517
def z459 : ℕ := 3907520
def z460 : ℕ := 3144895
def z461 : ℕ := 4190901
def z462 : ℕ := 778449
def z463 : ℕ := 1055540
def z464 : ℕ := 1070005
def z465 : ℕ := 1200933
def z466 : ℕ := 1200948
def z467 : ℕ := 1317678
def z468 : ℕ := 4193086
def z469 : ℕ := 1336068
def z470 : ℕ := 1336070
def z471 : ℕ := 1338182
def z472 : ℕ := 1401686
def z473 : ℕ := 1573376
def z474 : ℕ := 1577088
def z475 : ℕ := 1577728
def z476 : ℕ := 1579904
def z477 : ℕ := 4193216
def z478 : ℕ := 1720320
def z479 : ℕ := 2095871
def z480 : ℕ := 3677312
def z481 : ℕ := 3891185
def z482 : ℕ := 4194297
def z483 : ℕ := 1790720
def z484 : ℕ := 2095999
def z485 : ℕ := 3891188
def z486 : ℕ := 1790885
def z487 : ℕ := 1827009
def z488 : ℕ := 1827265
def z489 : ℕ := 1926086
def z490 : ℕ := 2026095
def z491 : ℕ := 2057030
def z492 : ℕ := 3148288
def z493 : ℕ := 3150592
def z494 : ℕ := 3153919
def z495 : ℕ := 3410432
def z496 : ℕ := 3603327
def z497 : ℕ := 3940340
def z498 : ℕ := 3433286
def z499 : ℕ := 3434310
def z500 : ℕ := 3661887
def z501 : ℕ := 3890165
def z502 : ℕ := 3678145
def z503 : ℕ := 3702720
def z504 : ℕ := 3740944
def z505 : ℕ := 3741056
def z506 : ℕ := 3741137
def z507 : ℕ := 3765712
def z508 : ℕ := 3809249
def z509 : ℕ := 3891133
def z510 : ℕ := 3924161
def z511 : ℕ := 3948482
def z512 : ℕ := 3957574
def z513 : ℕ := 4003216
def z514 : ℕ := 4027798
def z515 : ℕ := 4028374
def z516 : ℕ := 4128574
def z517 : ℕ := 4128639
def z518 : ℕ := 4128768
def z519 : ℕ := 4136766
def z520 : ℕ := 4153333
def z521 : ℕ := 4186660
def z522 : ℕ := 4193269
def z523 : ℕ := 4194100
def z524 : ℕ := 4194108
def z525 : ℕ := 4194159
def z526 : ℕ := 4194229
def z527 : ℕ := 4185273
def E : BT := BT.lf
def N (l : BT) (k : List ℕ) (r : BT) : BT := BT.nd l k r
def Q (k : List ℕ) : BT := BT.nd BT.lf k BT.lf
set_option maxRecDepth 100000 in
def S_0 : BT := (N (N (N (N (N (Q [3,z7,z69,z1,z8]) [3,z7,z18,z60,z8] (Q [3,z7,z18,z1,z8])) [3,z7,z83,z1,z8] (N (Q [3,z7,z2,z1,z50]) [3,z7,z2,z25,z27] (Q [3,z7,z2,z25,z50]))) [3,z360,z2,z1,z8] (N (N (Q [4,193,z7,z2,z1,z8]) [4,z9,z11,z18,z1,z8] (Q [4,z9,z11,z2,z1,z27])) [4,z9,z11,z2,z1,z50] (N (Q [4,z9,z11,z2,z25,z27]) [4,z9,z7,z2,z1,z27] E))) [4,z9,z7,z2,z1,z50] (N (N (N (Q [4,z9,z240,z2,z1,z4]) [4,z72,z0,z6,z3,z74] (Q [4,z13,z7,z2,z1,z27])) [4,z361,z6,z4,z3,z5] (N (Q [4,z11,z362,z2,z1,z4]) [4,z179,z2,z1,z27] (Q [4,z7,z0,z18,z1,z8]))) [4,z7,z0,z2,z1,z50] (N (N (Q [4,z7,z6,z4,z3,z64]) [4,z7,z299,z75,z4,z3] (Q [4,z7,z14,z19,z1,z8])) [4,z7,z300,z19,z1,z3] (N (Q [4,z7,z106,z2,z1,z4]) [4,z7,z69,z1,z4,z3] E)))) [4,z7,z18,z2,z1,z8] (N (N (N (N (Q [4,z7,z18,z60,z4,z3]) [4,z7,z18,z1,z4,z3] (Q [4,z7,z18,z1,z4,z8])) [4,z7,z18,z1,z3,z8] (N (Q [4,z7,z18,z1,z8]) [4,z7,z18,z1,z8,z5] (Q [4,z7,z18,z1,z8,z23]))) [4,z7,z18,z1,z8,z12] (N (N (Q [4,z7,z83,z1,z4,z3]) [4,z7,z2,z1,z4,z301] (Q [4,z7,z2,z1,z4,z24])) [4,z7,z2,z1,z4,z76] (N (Q [4,z7,z2,z1,z4,z302]) [4,z7,z2,z1,z4,z303] E))) [4,z7,z2,z1,z4,z50] (N (N (N (Q [4,z7,z2,z1,z33,z29]) [4,z7,z2,z1,z33,z24] (Q [4,z7,z2,z1,z24,z50])) [4,z7,z2,z1,z3,z27] (N (Q [4,z7,z2,z1,z3,z50]) [4,z7,z2,z1,z37,z27] (Q [4,z7,z2,z1,z27,z8]))) [4,z7,z2,z1,z50] (N (N (Q [4,z7,z2,z1,z50,z5]) [4,z7,z2,z1,z50,z21] (Q [4,z7,z2,z1,z50,z31])) [4,z7,z2,z1,z50,z12] (N (Q [4,z7,z2,z1,z8,z61]) [4,z7,z2,z1,z8,z65] E)))))
set_option maxRecDepth 100000 in
def S_1 : BT := (N (N (N (N (N (Q [4,z7,z2,z1,z8,z241]) [4,z7,z2,z1,z8,z88] (Q [4,z7,z2,z25,z4,z29])) [4,z7,z2,z25,z4,z24] (N (Q [4,z363,z2,z304,z4,z3]) [4,z0,z6,z14,z3,z74] (Q [4,z0,z6,z305,z4,z3]))) [4,z0,z6,z107,z3,z74] (N (N (Q [4,z0,z6,z121,z3,z64]) [4,z0,z6,z4,z3,z74] (Q [4,z0,z6,z4,z364,z5])) [4,z0,z6,z4,z64,z40] (N (Q [4,z0,z6,3465022,z3,z5]) [4,z0,z6,z365,z3,z5] E))) [4,z0,z78,z4,z306,z5] (N (N (N (Q [4,z0,z78,z307,z3,z5]) [4,z0,774321,z4,z3,z5] (Q [4,z0,z308,z4,z3,z64])) [4,z0,z14,z305,z1,z3] (N (Q [4,z0,z69,z60,z54,z3]) [4,z0,z69,z1,z8,z12] (Q [4,z0,z18,z60,z8,z12]))) [4,z0,z18,z1,z8,z51] (N (N (Q [4,z0,z18,z1,z8,z21]) [4,z0,z18,z1,z8,z12] (Q [4,z0,z83,z1,z8,z12])) [4,z0,z2,z1,z33,z84] (N (Q [4,z0,z2,z1,z50,z84]) [4,z0,z2,z1,z50,z51] E)))) [4,z0,z2,z1,z50,z21] (N (N (N (N (Q [4,z0,z2,z1,z50,z122]) [4,z0,z2,z1,z50,z12] (Q [4,z0,z2,z1,z309,z89])) [4,z0,z2,z25,z4,z84] (N (Q [4,z0,z2,z25,z27,z21]) [4,z0,z2,z25,z27,z12] (Q [4,z0,z2,z25,z50,z21]))) [4,z0,z121,z3,z64] (N (N (Q [4,z360,z2,z1,z4,z3]) [4,z139,z2,z1,z8,z12] (Q [4,z108,z240,z2,z1,z4])) [4,z109,z240,z2,z1,z4] (N (Q [4,715457,z2,z1,z5]) [4,z263,z2,z1,z34] E))) [4,z2,z1,z162,z34] (N (N (N (Q [4,z2,z1,z4,4123136]) [4,z2,z1,z33,z84] (Q [4,z2,z1,z50,z84])) [4,z2,z25,z4,z84] (N (Q [4,z2,z4,z281,z84]) [5,193,z7,z2,z1,z4,z3] (Q [5,193,z0,z2,z1,z4,z51]))) [5,193,z0,z2,z1,z8,z12] (N (N (Q [5,255,z179,z2,z1,z4,z3]) [5,z110,z2,z1,z4,z34] (Q [5,z9,z264,z2,z1,z4])) [5,z9,z11,z0,z2,z1,z27] (N (Q [5,z9,z11,z96,z2,z1,z4]) [5,z9,z11,z18,z1,z4,z3] E)))))
set_option maxRecDepth 100000 in
def S_2 : BT := (N (N (N (N (N (Q [5,z9,z11,z2,z1,z4,z24]) [5,z9,z11,z2,z1,z4,z63] (Q [5,z9,z11,z2,z1,z4,z111])) [5,z9,z11,z2,z1,z4,z27] (N (Q [5,z9,z11,z2,z1,z4,z34]) [5,z9,z11,z2,z1,z33,z29] (Q [5,z9,z11,z2,z1,z29,z27]))) [5,z9,z11,z2,z1,z3,z27] (N (N (Q [5,z9,z11,z2,z1,z27]) [5,z9,z11,z2,z1,z27,z5] (Q [5,z9,z11,z2,z1,z8,z23])) [5,z9,z11,z2,z25,z4,z29] (N (Q [5,z9,z7,z2,z1,z4,z29]) [5,z9,z7,z2,z1,z4,z24] E))) [5,z9,z0,z140,z1,z4,z5] (N (N (N (Q [5,z9,z0,z18,z1,z8,z5]) [5,z9,z0,z2,z200,z1,z4] (Q [5,z9,z0,z2,z1,z4,z34])) [5,z9,z0,z2,z1,z4,z84] (N (Q [5,z9,z0,z2,z1,z33,z34]) [5,z9,z0,z2,z1,z27,z5] (Q [5,z9,z0,z2,z1,z27,z21]))) [5,z9,z0,z2,z1,z27,z12] (N (N (Q [5,z9,z0,z2,z1,z50,z5]) [5,z9,z0,z2,z1,z50,z21] (Q [5,z9,z0,z2,z25,z4,z34])) [5,z9,z0,z2,z25,z27,z5] (N (Q [5,z9,z17,z2,z1,z4,z34]) [5,z9,z310,z2,z1,z5] E)))) [5,z9,z15,z2,z1,z34] (N (N (N (N (Q [5,z9,z123,z2,z1,z4,z5]) [5,z9,z124,z2,z1,z4,z5] (Q [5,z9,z10,z2,z4,z34])) [5,z9,z2,z200,z1,z4] (N (Q [5,z9,z2,z1,z4,z34]) [5,z9,z2,z1,z4,z84] (Q [5,z9,z2,z1,z33,z34]))) [5,z9,z2,z1,z311,z5] (N (N (Q [5,z9,z2,z25,z4,z34]) [5,z72,z0,z6,z3,z85,z5] (Q [5,z72,z0,z2,z1,z40,z5])) [5,z72,z0,z2,z180,z3,z5] (N (Q [5,z163,z7,z2,z1,z4,z3]) [5,z141,z7,z2,z1,z4,z3] E))) [5,z282,z7,z2,z1,z4,z3] (N (N (N (Q [5,z142,z0,z2,z1,z40,z5]) [5,z90,z7,z2,z1,z4,z3] (Q [5,z90,z0,z2,z1,z4,z34])) [5,z90,z0,z2,z1,z4,z51] (N (Q [5,z90,z0,z2,z1,z27,z5]) [5,z13,z57,z6,z4,z3] (Q [5,z13,z11,z2,z1,z4,z24]))) [5,z13,z179,z2,z1,z4,z3] (N (N (Q [5,z13,z7,z28,z2,z1,z4]) [5,z13,z7,z2,z1,z4,z29] (Q [5,z13,z7,z2,z1,z4,z3])) [5,z13,z7,z2,z1,z4,z8] (N (Q [5,z13,z7,z2,z1,z4,z51]) [5,z13,z0,z58,z1,z4,z12] E)))))
set_option maxRecDepth 100000 in
def S_3 : BT := (N (N (N (N (N (Q [5,z13,z0,z2,z1,z27,z12]) [5,68176,z2,z1,z4,z5] (Q [5,z264,z0,z2,z1,z4,z51])) [5,z143,z0,z312,z4,z3,z5] (N (Q [5,z22,z0,z312,z4,z3,z5]) [5,z22,z0,z366,z4,z3,z5] (Q [5,z22,z0,z125,z35,z3,z5]))) [5,z22,z0,z125,z32,z4,z5] (N (N (Q [5,z22,z0,z125,z45,z4,z3]) [5,z22,z0,z125,z4,z3,z5] (Q [5,z22,z0,z35,z32,z1,z5])) [5,z22,z0,z35,z45,z1,z3] (N (Q [5,z67,z0,z125,z4,z3,z5]) [5,z367,z0,z6,z4,z3,z5] E))) [5,z368,z0,z6,z4,z3,z5] (N (N (N (Q [5,z57,z225,z6,z4,z3,z5]) [5,z57,z0,z6,z4,z3,z5] (Q [5,z57,z17,z6,z4,z5])) [5,z57,z6,z15,z3,z5] (N (Q [5,z57,z6,z97,z4,z3,z5]) [5,z57,z6,z4,z79,z5] (Q [5,z57,z6,z4,z3,z5]))) [5,z57,z36,z4,z3,z5] (N (N (Q [5,z57,z2,z54,z3,z5]) [5,z57,z2,z4,z3,z73] (Q [5,z57,z4,z242,z3,z5])) [5,z57,z4,z3,z5,z126] (N (Q [5,z283,z0,z6,z4,z3,z5]) [5,z283,z6,z4,z3,z5] E)))) [5,z201,z108,z2,z1,z5] (N (N (N (N (Q [5,z284,z91,z2,z1,z5]) [5,z144,z0,z366,z4,z3,z5] (Q [5,z144,z0,z125,z4,z3,z5])) [5,z144,z0,z32,z1,z4,z5] (N (Q [5,z313,z0,z6,z4,z3,z5]) [5,z98,z0,z18,z1,z3,z5] (Q [5,z98,z0,z2,z1,z3,z41]))) [5,266288,z0,z2,z1,z3,z5] (N (N (Q [5,266302,z0,z2,z1,z3,z5]) [5,z369,z0,z2,z1,z24,z5] (Q [5,z369,z0,z2,z1,z3,z5])) [5,z164,z0,z109,z2,z1,z5] (N (Q [5,z164,z0,z6,z3,z16,z5]) [5,z164,z0,z26,z1,z3,z5] E))) [5,z164,z0,z99,z2,z1,z3] (N (N (N (Q [5,z164,z0,z2,z1,z3,z5]) [5,z164,z112,z2,z1,z3,z5] (Q [5,269118,z0,z2,z1,z3,z5])) [5,z202,z0,z2,z1,z3,z5] (N (Q [5,z285,z18,z1,z3,z5]) [5,z68,z18,z1,z3,z5] (Q [5,z68,z2,z60,z3,z5]))) [5,z286,z0,z6,z4,z3,z5] (N (N (Q [5,z286,z6,z4,z3,z5]) [5,z361,z2,z1,z4,z3,z5] (Q [5,z11,z0,z6,z4,z3,z64])) [5,z11,z0,z78,z75,z4,z3] (N (Q [5,z11,z0,z181,z19,z1,z3]) [5,z11,z0,z106,z2,z1,z4] E)))))
set_option maxRecDepth 100000 in
def S_4 : BT := (N (N (N (N (N (Q [5,z11,z0,z18,z60,z4,z3]) [5,z11,z0,z18,z1,z4,z3] (Q [5,z11,z0,z18,z1,z3,z8])) [5,z11,z0,z83,z1,z4,z3] (N (Q [5,z11,z0,z2,z1,z4,z24]) [5,z11,z0,z2,z1,z4,z76] (Q [5,z11,z0,z2,z1,z24,z50]))) [5,z11,z0,z2,z1,z3,z27] (N (N (Q [5,z11,z0,z2,z1,z3,z50]) [5,z11,z139,z2,z1,z4,z3] (Q [5,z11,z287,z2,z1,z4])) [5,z11,z108,z2,z1,z4,z5] (N (Q [5,z11,z109,z2,z1,z4,z5]) [5,z11,z15,z2,z1,z24] E))) [5,z11,z370,z2,z1,z4,z3] (N (N (N (Q [5,z11,z10,z2,z4,z24]) [5,z11,z106,z2,z1,z4] (Q [5,z11,z2,z1,z4,z314])) [5,z11,z2,z1,z4,z24] (N (Q [5,z11,z2,z1,z4,z84]) [5,z11,z2,z1,z24,z50] (Q [5,z11,z2,z4,z24,z281]))) [5,z371,z0,z2,z304,z4,z3] (N (N (Q [5,z179,z2,z1,z4,z29]) [5,z179,z2,z1,z4,z63] (Q [5,z7,z0,z18,z1,z4,z3])) [5,z7,z0,z2,z1,z4,z24] (N (Q [5,z7,z0,z2,z1,z3,z27]) [5,z7,z0,z2,z1,z8,z23] E)))) [5,z7,z80,z2,z1,z4,z3] (N (N (N (N (Q [5,z7,z165,z2,z1,z4,z3]) [5,z7,z91,z2,z1,z4,z5] (Q [5,z7,z203,z2,z1,z4,z3])) [5,z7,z6,z19,z1,z4,z3] (N (Q [5,z7,z6,z4,z3,z16,z5]) [5,z7,z299,z1,z4,z3,z5] (Q [5,z7,z26,z1,z4,z3,z5]))) [5,z7,z113,z2,z1,z4,z3] (N (N (Q [5,z7,z15,z2,z1,z8,z5]) [5,z7,z14,z19,z1,z4,z3] (Q [5,z7,z14,z2,z1,z8,z5])) [5,z7,z300,z2,z1,z3,z5] (N (Q [5,z7,z35,z2,z1,z3,z5]) [5,z7,z182,z2,z1,z4,z3] E))) [5,z7,z96,z2,z1,z4,z3] (N (N (N (Q [5,z7,z32,z2,z1,z4,z5]) [5,z7,z19,z2,z1,z4,z3] (Q [5,z7,z19,z2,z1,z4,z8])) [5,z7,z19,z315,z1,z4,z3] (N (Q [5,z7,z316,z2,z1,z4,z3]) [5,z7,z145,z2,z1,z4,z3] (Q [5,z7,z36,z1,z4,z3,z5]))) [5,z7,z18,z2,z1,z4,z3] (N (N (Q [5,z7,z18,z1,z4,z3]) [5,z7,z18,z1,z4,z3,z5] (Q [5,z7,z18,z1,z4,z3,z23])) [5,z7,z18,z1,z4,z3,z12] (N (Q [5,z7,z146,z1,z4,z3,z5]) [5,z7,z166,z1,z4,z3,z5] E)))))
set_option maxRecDepth 100000 in
def S_5 : BT := (N (N (N (N (N (Q [5,z7,z2,z372,z1,z4,z3]) [5,z7,z2,z183,z1,z4,z3] (Q [5,z7,z2,z1,z48,z3,z5])) [5,z7,z2,z1,z147,z3,z5] (N (Q [5,z7,z2,z1,z4,z114,z3]) [5,z7,z2,z1,z4,z29,z3] (Q [5,z7,z2,z1,z4,z29,z37]))) [5,z7,z2,z1,z4,z29,z8] (N (N (Q [5,z7,z2,z1,z4,z24]) [5,z7,z2,z1,z4,z24,z3] (Q [5,z7,z2,z1,z4,z24,z5])) [5,z7,z2,z1,z4,z24,z21] (N (Q [5,z7,z2,z1,z4,z24,z31]) [5,z7,z2,z1,z4,z24,z12] E))) [5,z7,z2,z1,z4,z63,z3] (N (N (N (Q [5,z7,z2,z1,z4,z3,z184]) [5,z7,z2,z1,z4,z3,z243] (Q [5,z7,z2,z1,z4,z3,z64])) [5,z7,z2,z1,z4,z3,z111] (N (Q [5,z7,z2,z1,z4,z3,z27]) [5,z7,z2,z1,z4,z3,z34] (Q [5,z7,z2,z1,z4,z3,z84]))) [5,z7,z2,z1,z4,z3,z62] (N (N (Q [5,z7,z2,z1,z4,z3,z77]) [5,z7,z2,z1,z4,z3,z61] (Q [5,z7,z2,z1,z4,z3,z5])) [5,z7,z2,z1,z4,z3,z185] (N (Q [5,z7,z2,z1,z4,z3,z127]) [5,z7,z2,z1,z4,z3,z244] E)))) [5,z7,z2,z1,z4,z3,z128] (N (N (N (N (Q [5,z7,z2,z1,z4,z3,z115]) [5,z7,z2,z1,z4,z3,z186] (Q [5,z7,z2,z1,z4,z3,z21])) [5,z7,z2,z1,z4,z3,z31] (N (Q [5,z7,z2,z1,z4,z3,z65]) [5,z7,z2,z1,z4,z3,z41] (Q [5,z7,z2,z1,z4,z3,z23]))) [5,z7,z2,z1,z4,z3,z122] (N (N (Q [5,z7,z2,z1,z4,z3,z241]) [5,z7,z2,z1,z4,z3,z88] (Q [5,z7,z2,z1,z4,z187,z5])) [5,z7,z2,z1,z4,z148,z5] (N (Q [5,z7,z2,z1,z4,z149,z5]) [5,z7,z2,z1,z4,z167,z5] E))) [5,z7,z2,z1,z4,z111,z8] (N (N (N (Q [5,z7,z2,z1,z4,z40,z5]) [5,z7,z2,z1,z4,z204,z5] (Q [5,z7,z2,z1,z4,z8,z5])) [5,z7,z2,z1,z4,z8,z21] (N (Q [5,z7,z2,z1,z4,z8,z31]) [5,z7,z2,z1,z4,z8,z23] (Q [5,z7,z2,z1,z4,z34]))) [5,z7,z2,z1,z33,z3,z5] (N (N (Q [5,z7,z2,z1,z33,z3,z21]) [5,z7,z2,z1,z150,z3,z5] (Q [5,z7,z2,z1,z317,z8,z5])) [5,z7,z2,z1,z44,z8,z5] (N (Q [5,z7,z2,z1,z29,z3,z27]) [5,z7,z2,z1,z3,z27] E)))))
set_option maxRecDepth 100000 in
def S_6 : BT := (N (N (N (N (N (Q [5,z7,z2,z1,z3,z27,z12]) [5,z7,z2,z1,z3,z8,z23] (Q [5,z7,z2,z1,z27,z5])) [5,z7,z2,z1,z8,z5,z23] (N (Q [5,z7,z2,z1,z8,z23]) [5,z7,z2,z1,z8,z23,z12] (Q [5,z7,z2,z25,z4,z3,z5]))) [5,z7,z2,z25,z4,z3,z21] (N (N (Q [5,z7,z2,z373,z4,z3,z5]) [5,z7,z2,z374,z4,z3,z5] (Q [5,453185,z2,z1,z4,z3,z5])) [5,453190,z2,z1,z4,z3,z5] (N (Q [5,453191,z2,z1,z4,z3,z5]) [5,453198,z2,z1,z4,z3,z5] E))) [5,453199,z2,z1,z4,z3,z5] (N (N (N (Q [5,453217,z2,z1,z4,z3,z5]) [5,z363,z2,z1,z4,z3,z5] (Q [5,z116,z2,z92,z4,z3,z5])) [5,z116,z2,2858161,z4,z3,z5] (N (Q [5,z116,z2,z1,z48,z3,z5]) [5,z116,z2,z1,z147,z3,z5] (Q [5,z116,z2,z1,z4,z3,z5]))) [5,z116,z2,z1,z4,z3,z21] (N (N (Q [5,z116,z55,z1,z4,z3,z5]) [5,453229,z2,z1,z4,z3,z5] (Q [5,z151,z18,z1,z4,z3,z5])) [5,z151,z166,z1,z4,z3,z5] (N (Q [5,z151,z2,z1,z4,z3,z5]) [5,z151,z2,z1,z4,z3,z21] E)))) [5,z151,z2,z1,z33,z3,z5] (N (N (N (N (Q [5,z0,z375,z2,z1,z4,z3]) [5,z0,458688,z2,z1,z4,z3] (Q [5,z0,z100,z18,z1,z4,z3])) [5,z0,z100,z2,z1,z4,z24] (N (Q [5,z0,z100,z2,z1,z3,z27]) [5,z0,524224,z2,z1,z4,z3] (Q [5,z0,z91,z2,z1,z4,z21]))) [5,z0,z91,z2,z1,z4,z41] (N (N (Q [5,z0,z362,z2,z1,z4,z5]) [5,z0,z108,z99,z2,z1,z4] (Q [5,z0,z108,z2,z1,z4,z5])) [5,z0,z108,z2,z1,z8,z5] (N (Q [5,z0,z108,z2,z25,z4,z5]) [5,z0,z376,z4,z3,z16,z5] E))) [5,z0,z109,z6,z4,z16,z5] (N (N (N (Q [5,z0,z109,z26,z1,z4,z5]) [5,z0,z109,z99,z2,z1,z4] (Q [5,z0,z109,z2,z1,z4,z5])) [5,z0,z109,z2,z25,z4,z5] (N (Q [5,z0,z245,z188,z1,z4,z5]) [5,z0,z245,z2,z1,z4,z5] (Q [5,z0,676533,z1,z4,z3,z5]))) [5,z0,z318,z4,z3,z16,z5] (N (N (Q [5,z0,z6,z377,z4,z3,z5]) [5,z0,z6,776893,z4,z3,z5] (Q [5,z0,z6,z99,z4,z3,z16])) [5,z0,z6,z14,z3,z85,z5] (N (Q [5,z0,z6,z35,z3,z16,z5]) [5,z0,z6,z32,z4,z16,z5] E)))))
set_option maxRecDepth 100000 in
def S_7 : BT := (N (N (N (N (N (Q [5,z0,z6,z2,z4,z3,z74]) [5,z0,z6,z2,z4,z306,z5] (Q [5,z0,z6,z2,z378,z3,z5])) [5,z0,z6,z2,z307,z3,z5] (N (Q [5,z0,z6,z379,z4,z3,z5]) [5,z0,z6,z380,z4,z3,z5] (Q [5,z0,z6,z288,z4,z3,z5]))) [5,z0,z6,z381,z4,z3,z5] (N (N (Q [5,z0,z6,z226,z4,z3,z5]) [5,z0,z6,z382,z4,z3,z5] (Q [5,z0,z6,z319,z4,z3,z5])) [5,z0,z6,z45,z4,z3,z16] (N (Q [5,z0,z6,z107,z3,z85,z5]) [5,z0,z6,3198732,z4,z3,z5] E))) [5,z0,z6,z383,z4,z3,z5] (N (N (N (Q [5,z0,z6,z46,z4,z3,z64]) [5,z0,z6,z121,z3,z16,z5] (Q [5,z0,z6,z48,z3,z16,z5])) [5,z0,z6,z205,z3,z16,z5] (N (Q [5,z0,z6,z4,z384,z3,z5]) [5,z0,z6,z4,z24,z16,z5] (Q [5,z0,z6,z4,z3,z385,z5]))) [5,z0,z6,z4,z3,z386,z5] (N (N (Q [5,z0,z6,z4,z3,z64,z5]) [5,z0,z6,z4,z3,z64,z126] (Q [5,z0,z6,z4,z3,z64,z12])) [5,z0,z6,z4,z3,z387,z5] (N (Q [5,z0,z6,z4,z3,z388,z5]) [5,z0,z6,z4,z3,z227,z5] E)))) [5,z0,z6,z4,z3,z389,z5] (N (N (N (N (Q [5,z0,z6,z4,z3,z390,z5]) [5,z0,z6,z4,z3,z391,z5] (Q [5,z0,z6,z4,z3,z392,z5])) [5,z0,z6,z4,z3,z16,z34] (N (Q [5,z0,z6,z4,z3,z16,z74]) [5,z0,z6,z4,z3,z16,z5] (Q [5,z0,z6,z4,z3,z16,z21]))) [5,z0,z6,z4,z3,z16,z89] (N (N (Q [5,z0,z6,z4,z3,z16,z41]) [5,z0,z6,z4,z3,z393,z5] (Q [5,z0,z6,z4,z3,z394,z5])) [5,z0,z6,z4,z3,z129,z5] (N (Q [5,z0,z6,z4,z3,z395,z5]) [5,z0,z6,z4,z3,z38,z74] E))) [5,z0,z6,z4,z3,z74] (N (N (N (Q [5,z0,z6,z4,z3,z74,z85]) [5,z0,z6,z4,z3,z74,z5] (Q [5,z0,z6,z4,z3,z396,z5])) [5,z0,z6,z4,z3,z289,z5] (N (Q [5,z0,z6,z4,z3,z397,z5]) [5,z0,z6,z4,z3,z85,z5] (Q [5,z0,z6,z4,z3,z398,z5]))) [5,z0,z6,z4,z152,z16,z5] (N (N (Q [5,z0,z6,z4,z16,z40,z5]) [5,z0,z6,z33,z3,z16,z5] (Q [5,z0,z6,z3,z16,z27,z5])) [5,z0,z6,z3,z289,z5] (N (Q [5,z0,z290,z4,z3,z16,z5]) [5,z0,z290,z4,z3,z129,z5] E)))))
set_option maxRecDepth 100000 in
def S_8 : BT := (N (N (N (N (N (Q [5,z0,z153,z312,z4,z3,z5]) [5,z0,z78,2366520,z1,z3,z5] (Q [5,z0,z78,z75,z4,z3,z5])) [5,z0,z78,z1,z59,z4,z3] (N (Q [5,z0,z78,z1,z4,z3,z5]) [5,z0,z78,z101,z4,z3,z5] (Q [5,z0,z78,z4,z3,z49,z5]))) [5,z0,z78,z4,z3,z16,z5] (N (N (Q [5,z0,z78,z4,z3,z53,z5]) [5,z0,z189,2366526,z1,z3,z5] (Q [5,z0,z189,z1,z59,z4,z3])) [5,z0,z189,z1,z4,z3,z5] (N (Q [5,z0,z189,z4,z3,z49,z5]) [5,z0,741940,z1,z4,z3,z5] E))) [5,z0,z400,z60,z4,z3,z5] (N (N (N (Q [5,z0,z400,z1,z4,z3,z5]) [5,z0,z299,z1,z4,z3,z5] (Q [5,z0,z26,z125,z4,z3,z5])) [5,z0,z26,z99,z1,z4,z3] (N (Q [5,z0,z26,z35,z1,z3,z5]) [5,z0,z26,z32,z1,z4,z5] (Q [5,z0,z26,z45,z1,z4,z3]))) [5,z0,z26,z246,z3,z53,z5] (N (N (Q [5,z0,z26,z401,z4,z3,z5]) [5,z0,z26,z130,z81,z1,z5] (Q [5,z0,z26,z130,z1,z59,z3])) [5,z0,z26,z130,z1,z3,z5] (N (Q [5,z0,z26,z130,z3,z49,z5]) [5,z0,z26,z81,z1,z59,z4] E)))) [5,z0,z26,z81,z1,z4,z5] (N (N (N (N (Q [5,z0,z26,z81,z25,z4,z5]) [5,z0,z26,z81,z4,z49,z5] (Q [5,z0,z26,z402,z4,z3,z5])) [5,z0,z26,2852905,z4,z3,z5] (N (Q [5,z0,z26,z92,z4,z3,z5]) [5,z0,z26,z60,z4,z3,z5] (Q [5,z0,z26,z1,z59,z4,z3]))) [5,z0,z26,z1,z403,z3,z5] (N (N (Q [5,z0,z26,z1,z48,z3,z5]) [5,z0,z26,z1,z54,z3,z5] (Q [5,z0,z26,z1,z320,z3,z5])) [5,z0,z26,z1,z4,z24,z5] (N (Q [5,z0,z26,z1,z4,z291,z5]) [5,z0,z26,z1,z4,z3,z34] E))) [5,z0,z26,z1,z4,z3,z5] (N (N (N (Q [5,z0,z26,z1,z4,z3,z265]) [5,z0,z26,z1,z4,z3,z21] (Q [5,z0,z26,z1,z4,z3,z73])) [5,z0,z26,z1,z4,z3,z41] (N (Q [5,z0,z26,z1,z4,z40,z5]) [5,z0,z26,z1,z33,z3,z5] (Q [5,z0,z26,z1,z3,z27,z5]))) [5,z0,z26,z93,z4,z3,z5] (N (N (Q [5,z0,z26,z25,z4,z3,z5]) [5,z0,z26,z101,z4,z3,z5] (Q [5,z0,z26,z59,z4,z3,z49])) [5,z0,z26,z4,z3,z321,z5] (N (Q [5,z0,z26,z4,z3,z131,z5]) [5,z0,z26,z4,z3,z322,z5] E)))))
set_option maxRecDepth 100000 in
def S_9 : BT := (N (N (N (N (N (Q [5,z0,z26,z4,z3,z49,z5]) [5,z0,z26,z4,z3,z86,z5] (Q [5,z0,z26,z4,z3,z70,z5])) [5,z0,z188,761017,z4,z3,z5] (N (Q [5,z0,z188,z1,z4,z3,z5]) [5,z0,z188,z1,z4,z40,z5] (Q [5,z0,z188,z4,z3,z70,z5]))) [5,z0,744181,z1,z4,z3,z5] (N (N (Q [5,z0,z113,z2,z1,z48,z3]) [5,z0,z113,z2,z1,z4,z40] (Q [5,z0,z15,z2,z1,z8,z21])) [5,z0,z15,z2,z1,z8,z41] (N (Q [5,z0,z263,z2,z1,z8,z5]) [5,z0,z404,z4,z3,z16,z5] E))) [5,z0,786686,z2,z1,z3,z5] (N (N (N (Q [5,z0,z240,z2,z1,z4,z3]) [5,z0,995571,z4,z3,z16,z5] (Q [5,z0,z99,z2,z1,z4,z3])) [5,z0,z308,z4,z3,z16,z5] (N (Q [5,z0,z14,z32,z1,z38,z5]) [5,z0,z14,z19,z1,z3,z104] (Q [5,z0,z14,z19,z1,z40,z5]))) [5,z0,z14,z19,z1,z8,z12] (N (N (Q [5,z0,z14,z2,z1,z3,z74]) [5,z0,z14,z2,z1,z40,z5] (Q [5,z0,z14,z2,z1,z8,z21])) [5,z0,z14,z2,z132,z3,z5] (N (Q [5,z0,z14,z2,z293,z3,z5]) [5,z0,z14,z323,z1,z3,z5] E)))) [5,z0,z14,z405,z1,z3,z5] (N (N (N (N (Q [5,z0,z14,z266,z1,z3,z5]) [5,z0,z14,z247,z1,z3,z5] (Q [5,z0,z14,z406,z1,z3,z5])) [5,z0,z14,z154,z1,z3,z5] (N (Q [5,z0,z14,z407,z1,z3,z5]) [5,z0,z14,z319,z1,z3,z5] (Q [5,z0,z14,z45,z1,z3,z38]))) [5,z0,z71,z32,z1,z4,z5] (N (N (Q [5,z0,z71,z45,z1,z4,z3]) [5,z0,z181,z19,z1,z3,z5] (Q [5,z0,z181,z2,z45,z1,z3])) [5,z0,z181,z2,z1,z3,z5] (N (Q [5,z0,z181,z266,z1,z3,z5]) [5,z0,z206,z19,z1,z3,z5] E))) [5,z0,z206,z2,z1,z3,z5] (N (N (N (Q [5,z0,z206,z247,z1,z3,z5]) [5,z0,z228,z2,z45,z1,z3] (Q [5,z0,z228,z2,z1,z3,z5])) [5,z0,1316920,z2,z1,z3,z5] (N (Q [5,z0,z408,z36,z1,z3,z5]) [5,z0,z408,z2,z1,z3,z5] (Q [5,z0,z300,z2,z1,z3,z5]))) [5,z0,1317692,z2,z1,z3,z5] (N (N (Q [5,z0,z35,z32,z2,z45,z1]) [5,z0,z35,z32,z2,z1,z5] (Q [5,z0,z35,z32,z55,z1,z5])) [5,z0,z35,z32,z1,z37,z5] (N (Q [5,z0,z35,z58,z1,z3,z5]) [5,z0,z35,z145,z1,z3,z5] E)))))
set_option maxRecDepth 100000 in
def S_10 : BT := (N (N (N (N (N (Q [5,z0,z35,z18,z1,z3,z5]) [5,z0,z35,z2,z45,z1,z3] (Q [5,z0,z35,z2,z81,z1,z5])) [5,z0,z35,z2,z92,z3,z5] (N (Q [5,z0,z35,z2,2857016,z3,z5]) [5,z0,z35,z2,z409,z3,z5] (Q [5,z0,z35,z2,z60,z3,z5]))) [5,z0,z35,z2,z1,z59,z3] (N (N (Q [5,z0,z35,z2,z1,z24,z5]) [5,z0,z35,z2,z1,z133,z5] (Q [5,z0,z35,z2,z1,z3,z34])) [5,z0,z35,z2,z1,z3,z5] (N (Q [5,z0,z35,z2,z1,z3,z324]) [5,z0,z35,z2,z1,z3,z21] E))) [5,z0,z35,z2,z1,z3,z325] (N (N (N (Q [5,z0,z35,z2,z1,z3,z41]) [5,z0,z35,z2,z1,z40,z5] (Q [5,z0,z35,z2,z25,z3,z5])) [5,z0,z35,z267,z1,z3,z5] (N (Q [5,z0,z35,z55,z1,z3,z5]) [5,z0,z35,z266,z1,z3,z5] (Q [5,z0,z35,z45,z1,z3,z37]))) [5,z0,1317758,z2,z1,z3,z5] (N (N (Q [5,z0,z268,z2,z1,z3,z5]) [5,z0,z190,z2,z60,z4,z3] (Q [5,z0,z106,z2,z45,z1,z4])) [5,z0,z106,z2,z1,z4,z5] (N (Q [5,z0,z106,z2,z1,z4,z21]) [5,z0,z106,z2,z1,z4,z12] E)))) [5,z0,z106,z2,z1,z50,z5] (N (N (N (N (Q [5,z0,z106,z55,z1,z4,z5]) [5,z0,1575872,z2,z1,z4,z5] (Q [5,z0,z326,z1,z3,z38,z5])) [5,z0,z28,z2,z1,z33,z21] (N (Q [5,z0,z28,z2,z25,z4,z21]) [5,z0,z28,z55,z1,z4,z21] (Q [5,z0,z117,z1,z4,z155,z5]))) [5,z0,z117,z1,z168,z3,z5] (N (N (Q [5,z0,z117,z1,z3,z61,z5]) [5,z0,z410,z36,z1,z4,z5] (Q [5,z0,z410,z2,z1,z4,z5])) [5,z0,z411,z18,z1,z4,z5] (N (Q [5,z0,z411,z2,z1,z4,z5]) [5,z0,z32,z36,z1,z4,z5] E))) [5,z0,z32,z18,z1,z4,z5] (N (N (N (Q [5,z0,z32,z2,z200,z1,z4]) [5,z0,z32,z2,z45,z1,z4] (Q [5,z0,z32,z2,z92,z4,z5])) [5,z0,z32,z2,z409,z4,z5] (N (Q [5,z0,z32,z2,z60,z4,z5]) [5,z0,z32,z2,z1,z59,z4] (Q [5,z0,z32,z2,z1,z48,z5]))) [5,z0,z32,z2,z1,z156,z5] (N (N (Q [5,z0,z32,z2,z1,z54,z5]) [5,z0,z32,z2,z1,z4,z34] (Q [5,z0,z32,z2,z1,z4,z5])) [5,z0,z32,z2,z1,z4,z324] (N (Q [5,z0,z32,z2,z1,z4,z21]) [5,z0,z32,z2,z1,z4,z325] E)))))
set_option maxRecDepth 100000 in
def S_11 : BT := (N (N (N (N (N (Q [5,z0,z32,z2,z1,z33,z5]) [5,z0,z32,z2,z1,z27,z5] (Q [5,z0,z32,z2,z25,z4,z5])) [5,z0,z32,z267,z1,z4,z5] (N (Q [5,z0,z32,z55,z45,z1,z4]) [5,z0,z32,z55,z1,z4,z5] (Q [5,z0,z32,z55,z1,z4,z21]))) [5,z0,z32,z55,z1,z33,z5] (N (N (Q [5,z0,z32,z55,z25,z4,z5]) [5,z0,z248,z2,z1,z4,z5] (Q [5,z0,1594292,z1,z4,z3,z5])) [5,z0,1594293,z1,z4,z3,z5] (N (Q [5,z0,1659828,z1,z4,z3,z5]) [5,z0,1659829,z1,z4,z3,z5] E))) [5,z0,z412,z1,z4,z3,z34] (N (N (N (Q [5,z0,z412,z1,z4,z3,z5]) [5,z0,z413,z1,z4,z3,z5] (Q [5,z0,z413,z1,z3,z27,z5])) [5,z0,z58,z1,z4,z41] (N (Q [5,z0,1725364,z1,z4,z3,z5]) [5,z0,z140,2792633,z4,z3,z5] (Q [5,z0,z140,z1,z102,z4,z5]))) [5,z0,z140,z1,z4,z3,z34] (N (N (Q [5,z0,z140,z1,z4,z3,z5]) [5,z0,z169,z157,z4,z3,z5] (Q [5,z0,z170,z1,z4,z3,z74])) [5,z0,z19,z92,z48,z3] (N (Q [5,z0,z69,z60,z4,z3,z5]) [5,z0,z69,z60,z4,z3,z73] E)))) [5,z0,z69,z1,z54,z3] (N (N (N (N (Q [5,z0,z69,z1,z54,z3,z5]) [5,z0,z69,z1,z54,z3,z73] (Q [5,z0,z69,z1,z4,z3,z5])) [5,z0,z69,z1,z4,z3,z89] (N (Q [5,z0,z69,z1,z4,z3,z73]) [5,z0,z69,z1,z4,z3,z12] (Q [5,z0,z69,z1,z4,z3,4194296]))) [5,z0,z69,z1,z3,z8,z5] (N (N (Q [5,z0,z69,z1,z3,z8,z73]) [5,z0,1790001,z1,z4,z3,z5] (Q [5,z0,1790128,z1,z4,z3,z5])) [5,z0,z36,z45,z1,z4,z3] (N (Q [5,z0,z36,z92,z4,z3,z5]) [5,z0,z36,z60,z4,z3,z5] E))) [5,z0,z36,z1,z59,z4,z3] (N (N (N (Q [5,z0,z36,z1,z121,z3,z5]) [5,z0,z36,z1,z48,z3,z5] (Q [5,z0,z36,z1,z54,z3,z5])) [5,z0,z36,z1,z54,z3,z73] (N (Q [5,z0,z36,z1,z54,z3,z23]) [5,z0,z36,z1,z320,z3,z5] (Q [5,z0,z36,z1,z414,z3,z5]))) [5,z0,z36,z1,z205,z3,z5] (N (N (Q [5,z0,z36,z1,z4,z24,z5]) [5,z0,z36,z1,z4,z291,z5] (Q [5,z0,z36,z1,z4,z3,z34])) [5,z0,z36,z1,z4,z3,z5] (N (Q [5,z0,z36,z1,z4,z3,z21]) [5,z0,z36,z1,z4,z3,z89] E)))))
set_option maxRecDepth 100000 in
def S_12 : BT := (N (N (N (N (N (Q [5,z0,z36,z1,z4,z3,z41]) [5,z0,z36,z1,z4,z152,z5] (Q [5,z0,z36,z1,z4,z40,z5])) [5,z0,z36,z1,z33,z3,z5] (N (Q [5,z0,z36,z1,z3,z27,z5]) [5,z0,z36,z25,z4,z3,z5] (Q [5,z0,z36,z249,z4,z3,z5]))) [5,z0,z36,z101,z4,z3,z5] (N (N (Q [5,z0,z36,z157,z4,z3,z5]) [5,z0,z36,z180,z4,z3,z5] (Q [5,z0,z36,z4,z3,z104])) [5,z0,1790133,z1,z4,z3,z5] (N (Q [5,z0,1790385,z1,z4,z3,z5]) [5,z0,z171,2856121,z4,z3,z5] E))) [5,z0,z171,z1,z162,z3,z5] (N (N (N (Q [5,z0,z171,z1,z4,z3,z5]) [5,z0,z171,z1,z4,z3,z21] (Q [5,z0,z171,z1,z33,z3,z5])) [5,z0,z171,z25,z4,z3,z5] (N (Q [5,z0,1790516,z1,z4,z3,z5]) [5,z0,1790517,z1,z4,z3,z5] (Q [5,z0,z327,z1,z4,z3,z5]))) [5,z0,z327,z1,z4,z3,z21] (N (N (Q [5,z0,z327,z25,z4,z3,z5]) [5,z0,z134,z1,z59,z4,z3] (Q [5,z0,z134,z1,z54,z3,z5])) [5,z0,z134,z1,z320,z3,z5] (N (Q [5,z0,z134,z1,z4,z24,z5]) [5,z0,z134,z1,z4,z291,z5] E)))) [5,z0,z134,z1,z4,z3,z5] (N (N (N (N (Q [5,z0,1790768,z1,z4,z3,z5]) [5,z0,z18,z2,z1,z8,z12] (Q [5,z0,z18,z45,z1,z4,z3])) [5,z0,z18,z60,z4,z3,z5] (N (Q [5,z0,z18,z60,z4,z3,z65]) [5,z0,z18,z60,z4,z3,z42] (Q [5,z0,z18,z60,z4,z3,z12]))) [5,z0,z18,z60,z3,z8,z5] (N (N (Q [5,z0,z18,z415,z4,z3,z5]) [5,z0,z18,z416,z4,z3,z5] (Q [5,z0,z18,z1,z59,z4,z3])) [5,z0,z18,z1,z48,z3,z5] (N (Q [5,z0,z18,z1,z54,z3,z5]) [5,z0,z18,z1,z4,z94,z3] E))) [5,z0,z18,z1,z4,z24,z5] (N (N (N (Q [5,z0,z18,z1,z4,z76,z5]) [5,z0,z18,z1,z4,z3,z34] (Q [5,z0,z18,z1,z4,z3,z51])) [5,z0,z18,z1,z4,z3,z104] (N (Q [5,z0,z18,z1,z4,z3,z5]) [5,z0,z18,z1,z4,z3,z21] (Q [5,z0,z18,z1,z4,z3,z89]))) [5,z0,z18,z1,z4,z3,z158] (N (N (Q [5,z0,z18,z1,z4,z3,z135]) [5,z0,z18,z1,z4,z3,z95] (Q [5,z0,z18,z1,z4,z3,z73])) [5,z0,z18,z1,z4,z3,z417] (N (Q [5,z0,z18,z1,z4,z3,z41]) [5,z0,z18,z1,z4,z3,z12] E)))))
set_option maxRecDepth 100000 in
def S_13 : BT := (N (N (N (N (N (Q [5,z0,z18,z1,z4,z40,z5]) [5,z0,z18,z1,z4,z8,z12] (Q [5,z0,z18,z1,z33,z3,z5])) [5,z0,z18,z1,z114,z3,z5] (N (Q [5,z0,z18,z1,z150,z3,z5]) [5,z0,z18,z1,z168,z3,z5] (Q [5,z0,z18,z1,z328,z3,z5]))) [5,z0,z18,z1,z3,z27,z5] (N (N (Q [5,z0,z18,z1,z3,z118,z5]) [5,z0,z18,z1,z3,z8,z5] (Q [5,z0,z18,z1,z3,z8,z12])) [5,z0,z18,z1,z40,z5] (N (Q [5,z0,z18,z1,z8,z5,z12]) [5,z0,z18,z1,z8,z23,z12] E))) [5,z0,z18,z1,z8,z12] (N (N (N (Q [5,z0,z18,z119,z4,z3,z5]) [5,z0,z18,z25,z4,z3,z5] (Q [5,z0,z83,z415,z4,z3,z5])) [5,z0,z83,z1,z4,z94,z3] (N (Q [5,z0,z83,z1,z4,z24,z5]) [5,z0,z83,z1,z4,z76,z5] (Q [5,z0,z83,z1,z4,z3,z5]))) [5,z0,z83,z1,z4,z3,z12] (N (N (Q [5,z0,z83,z1,z3,z8,z5]) [5,z0,1790896,z1,z4,z3,z5] (Q [5,z0,z146,z1,z54,z3,z5])) [5,z0,z146,z1,z414,z3,z5] (N (Q [5,z0,z146,z1,z4,z3,z5]) [5,z0,z146,z1,z4,z3,z41] E)))) [5,z0,z166,z416,z4,z3,z5] (N (N (N (N (Q [5,z0,z166,z1,z4,z3,z5]) [5,z0,z2,1841982,z1,z3,z5] (Q [5,z0,z2,1842112,z1,z4,z5])) [5,z0,z2,z200,z1,z4,z3] (N (Q [5,z0,z2,z305,z1,z4,z3]) [5,z0,z2,z45,z1,z48,z3] (Q [5,z0,z2,z45,z1,z156,z3]))) [5,z0,z2,z45,z1,z54,z3] (N (N (Q [5,z0,z2,z45,z1,z4,z24]) [5,z0,z2,z45,z1,z4,z133] (Q [5,z0,z2,z45,z1,z4,z3])) [5,z0,z2,z45,z1,z4,z40] (N (Q [5,z0,z2,z45,z1,z33,z3]) [5,z0,z2,z45,z1,z3,z27] E))) [5,z0,z2,z45,z25,z4,z3] (N (N (N (Q [5,z0,z2,z372,z1,z4,z3]) [5,z0,z2,2095872,z1,z4,z3] (Q [5,z0,z2,2855601,z4,z3,z5])) [5,z0,z2,2857713,z4,z3,z5] (N (Q [5,z0,z2,z1,z172,z40,z5]) [5,z0,z2,z1,z107,z3,z74] (Q [5,z0,z2,z1,z107,z40,z5]))) [5,z0,z2,z1,z102,z4,z34] (N (N (Q [5,z0,z2,z1,z102,z27,z5]) [5,z0,z2,z1,z121,z3,z5] (Q [5,z0,z2,z1,z121,z3,z89])) [5,z0,z2,z1,z121,z309,z5] (N (Q [5,z0,z2,z1,z403,z3,z5]) [5,z0,z2,z1,3412784,z3,z5] E)))))
set_option maxRecDepth 100000 in
def S_14 : BT := (N (N (N (N (N (Q [5,z0,z2,z1,z48,z133,z5]) [5,z0,z2,z1,z48,z3,z34] (Q [5,z0,z2,z1,z48,z3,z5])) [5,z0,z2,z1,z48,z3,z21] (N (Q [5,z0,z2,z1,z48,z3,z89]) [5,z0,z2,z1,z48,z3,z158] (Q [5,z0,z2,z1,z48,z3,z41]))) [5,z0,z2,z1,z48,z152,z5] (N (N (Q [5,z0,z2,z1,z48,z40,z5]) [5,z0,z2,z1,3412790,z3,z5] (Q [5,z0,z2,z1,3412798,z3,z5])) [5,z0,z2,z1,z162,z3,z5] (N (Q [5,z0,z2,z1,z162,z3,z21]) [5,z0,z2,z1,3413812,z3,z5] E))) [5,z0,z2,z1,3413814,z3,z5] (N (N (N (Q [5,z0,z2,z1,3413822,z3,z5]) [5,z0,z2,z1,3414590,z3,z5] (Q [5,z0,z2,z1,z418,z3,z5])) [5,z0,z2,z1,z418,z3,z21] (N (Q [5,z0,z2,z1,3414844,z3,z5]) [5,z0,z2,z1,z156,z24,z5] (Q [5,z0,z2,z1,z156,z133,z5]))) [5,z0,z2,z1,z156,z3,z5] (N (N (Q [5,z0,z2,z1,3414900,z3,z5]) [5,z0,z2,z1,3415856,z3,z5] (Q [5,z0,z2,z1,z147,z3,z5])) [5,z0,z2,z1,z147,z3,z41] (N (Q [5,z0,z2,z1,z147,z40,z5]) [5,z0,z2,z1,3415862,z3,z5] E)))) [5,z0,z2,z1,z205,z3,z5] (N (N (N (N (Q [5,z0,z2,z1,z4,z114,z51]) [5,z0,z2,z1,z4,z94,z24] (Q [5,z0,z2,z1,z4,z94,z76])) [5,z0,z2,z1,z4,z301,z12] (N (Q [5,z0,z2,z1,z4,z24,z34]) [5,z0,z2,z1,z4,z24,z84] (Q [5,z0,z2,z1,z4,z24,z51]))) [5,z0,z2,z1,z4,z24,z5] (N (N (Q [5,z0,z2,z1,z4,z24,z127]) [5,z0,z2,z1,z4,z24,z115] (Q [5,z0,z2,z1,z4,z24,z21])) [5,z0,z2,z1,z4,z24,z135] (N (Q [5,z0,z2,z1,z4,z24,z95]) [5,z0,z2,z1,z4,z24,z41] E))) [5,z0,z2,z1,z4,z24,z12] (N (N (N (Q [5,z0,z2,z1,z4,3672768,z5]) [5,z0,z2,z1,z4,3672896,z5] (Q [5,z0,z2,z1,z4,3673920,z5])) [5,z0,z2,z1,z4,3674048,z5] (N (Q [5,z0,z2,z1,z4,3676864,z5]) [5,z0,z2,z1,z4,3676992,z5] (Q [5,z0,z2,z1,z4,z133,z5]))) [5,z0,z2,z1,z4,z133,z21] (N (N (Q [5,z0,z2,z1,z4,z76,z5]) [5,z0,z2,z1,z4,z76,z21] (Q [5,z0,z2,z1,z4,z76,z41])) [5,z0,z2,z1,z4,z76,z122] (N (Q [5,z0,z2,z1,z4,z76,z12]) [5,z0,z2,z1,z4,z3,z34] E)))))
set_option maxRecDepth 100000 in
def S_15 : BT := (N (N (N (N (N (Q [5,z0,z2,z1,z4,z3,z419]) [5,z0,z2,z1,z4,z3,z74] (Q [5,z0,z2,z1,z4,z3,z5])) [5,z0,z2,z1,z4,z3,z269] (N (Q [5,z0,z2,z1,z4,z3,4186144]) [5,z0,z2,z1,z4,z3,z270] (Q [5,z0,z2,z1,z4,z3,z265]))) [5,z0,z2,z1,z4,z3,4186384] (N (N (Q [5,z0,z2,z1,z4,z3,4186432]) [5,z0,z2,z1,z4,z3,z127] (Q [5,z0,z2,z1,z4,z3,4186688])) [5,z0,z2,z1,z4,z3,4186880] (N (Q [5,z0,z2,z1,z4,z3,z229]) [5,z0,z2,z1,z4,z3,4187392] E))) [5,z0,z2,z1,z4,z3,z115] (N (N (N (Q [5,z0,z2,z1,z4,z3,z21]) [5,z0,z2,z1,z4,z3,4188992] (Q [5,z0,z2,z1,z4,z3,4190016])) [5,z0,z2,z1,z4,z3,4190208] (N (Q [5,z0,z2,z1,z4,z3,z89]) [5,z0,z2,z1,z4,z3,4190480] (Q [5,z0,z2,z1,z4,z3,z158]))) [5,z0,z2,z1,z4,z3,4191024] (N (N (Q [5,z0,z2,z1,z4,z3,z65]) [5,z0,z2,z1,z4,z3,4191488] (Q [5,z0,z2,z1,z4,z3,z207])) [5,z0,z2,z1,z4,z3,z325] (N (Q [5,z0,z2,z1,z4,z3,4193088]) [5,z0,z2,z1,z4,z3,z41] E)))) [5,z0,z2,z1,z4,z3,4194064] (N (N (N (N (Q [5,z0,z2,z1,z4,z3,4194096]) [5,z0,z2,z1,z4,z3,z122] (Q [5,z0,z2,z1,z4,3678146,z5])) [5,z0,z2,z1,z4,z191,z5] (N (Q [5,z0,z2,z1,z4,z191,z207]) [5,z0,z2,z1,z4,3678176,z5] (Q [5,z0,z2,z1,z4,z152,z5]))) [5,z0,z2,z1,z4,z152,z89] (N (N (Q [5,z0,z2,z1,z4,z187,z21]) [5,z0,z2,z1,z4,z148,z21] (Q [5,z0,z2,z1,z4,3694528,z5])) [5,z0,z2,z1,z4,z136,z34] (N (Q [5,z0,z2,z1,z4,3809216,z5]) [5,z0,z2,z1,z4,z149,z34] E))) [5,z0,z2,z1,z4,z149,z5] (N (N (N (Q [5,z0,z2,z1,z4,z167,z21]) [5,z0,z2,z1,z4,z364,z5] (Q [5,z0,z2,z1,z4,z155,z34])) [5,z0,z2,z1,z4,z64,z40] (N (Q [5,z0,z2,z1,z4,z302,z5]) [5,z0,z2,z1,z4,z302,z21] (Q [5,z0,z2,z1,z4,z303,z12]))) [5,z0,z2,z1,z4,3939264,z5] (N (N (Q [5,z0,z2,z1,z4,z50,z21]) [5,z0,z2,z1,z4,z50,z12] (Q [5,z0,z2,z1,z4,z40,z34])) [5,z0,z2,z1,z4,z40,z5] (N (Q [5,z0,z2,z1,z4,z40,z21]) [5,z0,z2,z1,z4,z40,z41] E)))))
set_option maxRecDepth 100000 in
def S_16 : BT := (N (N (N (N (N (Q [5,z0,z2,z1,z4,3940304,z5]) [5,z0,z2,z1,z4,z204,z21] (Q [5,z0,z2,z1,z4,z309,z5])) [5,z0,z2,z1,z4,z8,z21] (N (Q [5,z0,z2,z1,z4,z8,z122]) [5,z0,z2,z1,z4,4087744,z5] (Q [5,z0,z2,z1,z4,z419]))) [5,z0,z2,z1,z33,z29,z21] (N (N (Q [5,z0,z2,z1,z33,z29,z12]) [5,z0,z2,z1,z33,z24,z5] (Q [5,z0,z2,z1,z33,z24,z21])) [5,z0,z2,z1,z33,z76,z5] (N (Q [5,z0,z2,z1,z33,z3,z34]) [5,z0,z2,z1,z33,z3,z5] E))) [5,z0,z2,z1,z33,z3,z127] (N (N (N (Q [5,z0,z2,z1,z33,z3,z229]) [5,z0,z2,z1,z33,z3,z115] (Q [5,z0,z2,z1,z33,z3,z21])) [5,z0,z2,z1,z33,z3,z41] (N (Q [5,z0,z2,z1,z33,z3,z122]) [5,z0,z2,z1,z33,z40,z5] (Q [5,z0,z2,z1,z33,z8,z21]))) [5,z0,z2,z1,z33,z51,z5] (N (N (Q [5,z0,z2,z1,z33,z30,z21]) [5,z0,z2,z1,z250,z3,z5] (Q [5,z0,z2,z1,3432318,z3,z5])) [5,z0,z2,z1,z137,z40,z5] (N (Q [5,z0,z2,z1,3546942,z3,z5]) [5,z0,z2,z1,z150,z3,z5] E)))) [5,z0,z2,z1,z150,z149,z5] (N (N (N (N (Q [5,z0,z2,z1,z168,z3,z73]) [5,z0,z2,z1,3563390,z3,z5] (Q [5,z0,z2,z1,z365,z3,z5])) [5,z0,z2,z1,z94,z3,z27] (N (Q [5,z0,z2,z1,z159,z40,z5]) [5,z0,z2,z1,z44,z8,z21] (Q [5,z0,z2,z1,z44,z8,z122]))) [5,z0,z2,z1,z24,z27,z5] (N (N (Q [5,z0,z2,z1,z24,z50,z5]) [5,z0,z2,z1,z24,z50,z21] (Q [5,z0,z2,z1,z24,z50,z12])) [5,z0,z2,z1,z63,z8,z12] (N (Q [5,z0,z2,z1,z76,z27,z5]) [5,z0,z2,z1,z76,z50,z5] E))) [5,z0,z2,z1,z3,3937076,z5] (N (N (N (Q [5,z0,z2,z1,z3,3939134,z5]) [5,z0,z2,z1,z3,z27,z34] (Q [5,z0,z2,z1,z3,z27,z51])) [5,z0,z2,z1,z3,z27,z5] (N (Q [5,z0,z2,z1,z3,z27,z21]) [5,z0,z2,z1,z3,z27,z135] (Q [5,z0,z2,z1,z3,z27,z95]))) [5,z0,z2,z1,z3,z27,z41] (N (N (Q [5,z0,z2,z1,z3,z27,z12]) [5,z0,z2,z1,z3,z50,z5] (Q [5,z0,z2,z1,z3,z50,z21])) [5,z0,z2,z1,z3,z50,z12] (N (Q [5,z0,z2,z1,z3,z118,z158]) [5,z0,z2,z1,z3,z118,z41] E)))))
set_option maxRecDepth 100000 in
def S_17 : BT := (N (N (N (N (N (Q [5,z0,z2,z1,z3,z8,z158]) [5,z0,z2,z1,z3,z8,z207] (Q [5,z0,z2,z1,z3,z8,z41])) [5,z0,z2,z1,z3,z8,z122] (N (Q [5,z0,z2,z1,z3,z420,z34]) [5,z0,z2,z1,z3,z420,z5] (Q [5,z0,z2,z1,z136,z27,z5]))) [5,z0,z2,z1,z155,z27,z5] (N (N (Q [5,z0,z2,z1,z37,z27,z12]) [5,z0,z2,z1,z27,z40,z5] (Q [5,z0,z2,z1,z27,z8,z12])) [5,z0,z2,z1,z27,z41] (N (Q [5,z0,z2,z1,z50,z5,z21]) [5,z0,z2,z1,z50,z5,z12] E))) [5,z0,z2,z1,z50,z21] (N (N (N (Q [5,z0,z2,z1,z50,z21,z31]) [5,z0,z2,z1,z50,z31,z12] (Q [5,z0,z2,z1,z50,z12])) [5,z0,z2,z1,z8,z51,z23] (N (Q [5,z0,z2,z1,z8,z61,z12]) [5,z0,z2,z1,z8,z21,z23] (Q [5,z0,z2,z1,z8,z21,z241]))) [5,z0,z2,z1,z8,z65,z12] (N (N (Q [5,z0,z2,z1,z8,z41,z12]) [5,z0,z2,z1,z8,z23,z12] (Q [5,z0,z2,z1,z8,z88,z12])) [5,z0,z2,2858171,z4,z3,z5] (N (Q [5,z0,z2,z119,z4,z3,z5]) [5,z0,z2,z119,z4,z3,4189248] E)))) [5,z0,z2,z119,z33,z3,z5] (N (N (N (N (Q [5,z0,z2,z271,z48,z3,z5]) [5,z0,z2,z271,z4,z3,z5] (Q [5,z0,z2,z271,z33,z3,z5])) [5,z0,z2,2858552,z4,z3,z5] (N (Q [5,z0,z2,2858616,z4,z3,z5]) [5,z0,z2,z93,z4,z3,z5] (Q [5,z0,z2,z93,z4,z3,z127]))) [5,z0,z2,z93,z4,z3,z115] (N (N (Q [5,z0,z2,z93,z4,z3,z21]) [5,z0,z2,z93,z4,z3,z41] (Q [5,z0,z2,z93,z33,z3,z5])) [5,z0,z2,z25,z59,z4,z3] (N (Q [5,z0,z2,z25,z48,z3,z5]) [5,z0,z2,z25,z162,z3,z5] E))) [5,z0,z2,z25,z54,z3,z5] (N (N (N (Q [5,z0,z2,z25,3415608,z3,z5]) [5,z0,z2,z25,z4,z29,z21] (Q [5,z0,z2,z25,z4,z29,z12])) [5,z0,z2,z25,z4,z24,z5] (N (Q [5,z0,z2,z25,z4,z24,z21]) [5,z0,z2,z25,z4,z291,z5] (Q [5,z0,z2,z25,z4,z3,z34]))) [5,z0,z2,z25,z4,z3,z5] (N (N (Q [5,z0,z2,z25,z4,z3,z127]) [5,z0,z2,z25,z4,z3,4188160] (Q [5,z0,z2,z25,z4,z3,z115])) [5,z0,z2,z25,z4,z3,z21] (N (Q [5,z0,z2,z25,z4,z3,z41]) [5,z0,z2,z25,z4,z187,z5] E)))))
set_option maxRecDepth 100000 in
def S_18 : BT := (N (N (N (N (N (Q [5,z0,z2,z25,z4,z8,z21]) [5,z0,z2,z25,z4,z208,z5] (Q [5,z0,z2,z25,z4,z51,z5])) [5,z0,z2,z25,z4,z30,z21] (N (Q [5,z0,z2,z25,z33,z3,z5]) [5,z0,z2,z25,z33,z3,z21] (Q [5,z0,z2,z25,z3,z27,z5]))) [5,z0,z2,z249,z54,z3,z5] (N (N (Q [5,z0,z2,z249,z4,z3,z128]) [5,z0,z2,z101,z59,z4,z3] (Q [5,z0,z2,z101,z4,z3,z5])) [5,z0,z2,z101,z4,z149,z5] (N (Q [5,z0,z2,z101,z150,z3,z5]) [5,z0,z2,2874617,z4,z3,z5] E))) [5,z0,z2,z373,z4,z3,z5] (N (N (N (Q [5,z0,z2,z157,z54,z3,z5]) [5,z0,z2,z157,z4,z3,z73] (Q [5,z0,z2,2875129,z4,z3,z5])) [5,z0,z2,z132,z59,z4,z3] (N (Q [5,z0,z2,z132,z54,z3,z5]) [5,z0,z2,z132,z4,z3,z5] (Q [5,z0,z2,z132,z4,z40,z5]))) [5,z0,z2,z132,z159,z3,z5] (N (N (Q [5,z0,z2,z293,z4,z3,z5]) [5,z0,z2,z293,3456894,z3,z5] (Q [5,z0,z2,3120379,z4,z3,z5])) [5,z0,z2,z374,z4,z3,z5] (N (Q [5,z0,z2,z180,3153720,z3,z5]) [5,z0,z2,z180,z54,z3,z5] E)))) [5,z0,z2,z421,z4,z3,z5] (N (N (N (N (Q [5,z0,z2,z421,z4,z40,z5]) [5,z0,z2,z294,z378,z3,z5] (Q [5,z0,z2,3136697,z4,z3,z5])) [5,z0,z2,z209,z4,z3,z64] (N (Q [5,z0,z2,z209,z4,z306,z5]) [5,z0,z2,z209,z307,z3,z5] (Q [5,z0,z2,z54,z3,z64]))) [5,z0,z2,z54,z3,z230] (N (N (Q [5,z0,z2,z4,z3,4168760]) [5,z0,z272,z119,z4,z3,z5] (Q [5,z0,z267,z93,z4,z3,z5])) [5,z0,z267,z25,z4,z3,z5] (N (Q [5,z0,z55,z25,z4,z3,z5]) [5,z0,z55,z25,z4,z3,z21] E))) [5,z0,z55,z25,z4,z8,z5] (N (N (N (Q [5,z0,z55,z25,z33,z3,z5]) [5,z0,z288,z273,z4,z3,z5] (Q [5,z0,z288,z209,z4,z3,z5])) [5,z0,z266,z132,z4,z3,z5] (N (Q [5,z0,z121,z3,z16,z5]) [5,z0,z48,z3,z86,z5] (Q [5,z0,z4,z3,z64,z126]))) [5,z0,z4,z3,z388,z5] (N (N (Q [5,z210,z2,z1,z4,z3,z5]) [5,z139,z18,z1,z4,z3,z5] (Q [5,z139,z2,z1,z4,z3,z5])) [5,z139,z2,z1,z4,z3,z12] (N (Q [5,z139,z2,z1,z3,z8,z5]) [5,z139,z2,z119,z4,z3,z5] E)))))
set_option maxRecDepth 100000 in
def S_19 : BT := (N (N (N (N (N (Q [5,z422,z2,z1,z4,z3,z41]) [5,z375,z2,z1,z4,z3] (Q [5,457327,z2,z1,z4,z3,z5])) [5,z112,z6,z4,z3,z16,z5] (N (Q [5,z112,z26,z1,z4,z3,z5]) [5,z112,z35,z2,z1,z3,z5] (Q [5,z112,z2,z1,z4,z3,z5]))) [5,z112,z2,z1,z4,z3,z89] (N (N (Q [5,z112,z2,z1,z4,z152,z5]) [5,z112,z2,z1,z3,z8,z5] (Q [5,457471,z2,z1,z4,z3,z5])) [5,z80,z2,z1,z4,z24,z5] (N (Q [5,z80,z2,z1,z4,z3,z21]) [5,z80,z2,z1,z4,z3,z95] E))) [5,z173,z2,z1,z4,z3,z34] (N (N (N (Q [5,z108,z123,z2,z1,z4,z5]) [5,z109,z124,z2,z1,z4,z5] (Q [5,z6,z124,z4,z3,z16,z5])) [5,z6,z4,z3,z329,z5] (N (Q [5,z26,z124,z1,z4,z3,z5]) [5,z263,z2,z1,z30,z5] (Q [5,z240,z123,z2,z1,z4,z3]))) [5,z240,z124,z2,z1,z4,z3] (N (N (Q [5,977519,z2,z1,z4,z3,z5]) [5,z123,z2,z1,z4,z3,z5] (Q [5,z123,z2,z1,z3,z8,z5])) [5,z123,z2,z1,z192,z5] (N (Q [5,z123,z2,z119,z4,z3,z5]) [5,z124,z32,z2,z1,z4,z5] E)))) [5,z124,z2,z1,z4,z3,z5] (N (N (N (N (Q [5,981759,z2,z1,z4,z3,z5]) [5,z105,z2,z1,z4,z3,z34] (Q [5,z105,z2,z1,z295,z5])) [5,z97,z2,z1,z4,z3,z34] (N (Q [5,z2,z1,z162,z30,z5]) [5,z2,z1,z4,z94,z24] (Q [5,z2,z1,z4,z24,z251]))) [5,z2,z1,z4,z24,z34] (N (N (Q [5,z2,z1,z4,z24,z84]) [5,z2,z1,z4,z24,z51] (Q [5,z2,z1,z4,z3,3738223])) [5,z2,z1,z4,z3,z84] (N (Q [5,z2,z1,z4,z167,z21]) [5,z2,z1,z4,z34,z84] E))) [5,z2,z1,z4,z34,z21] (N (N (N (Q [5,z2,z1,z4,z34,z174]) [5,z2,z1,z4,z84,z5] (Q [5,z2,z1,z4,z62,z41])) [5,z2,z1,z4,4126127,z5] (N (Q [5,z2,z1,z4,z51,z186]) [5,z2,z1,z4,z30,z115] (Q [5,z2,z1,z33,z30,z21]))) [5,z2,z1,z44,z8,z21] (N (N (Q [5,z2,z25,z4,z30,z21]) [6,0,z0,z2,z1,z4,z3,z5] (Q [6,0,z0,z2,z1,z4,z3,z21])) [6,0,z0,z2,z1,z33,z3,z5] (N (Q [6,0,z0,z2,z1,z3,z27,z5]) [6,0,z0,z2,z25,z4,z3,z5] E)))))
set_option maxRecDepth 100000 in
def S_20 : BT := (N (N (N (N (N (Q [6,6,z0,z2,z1,z4,z3,z5]) [6,16,z0,z2,z1,z4,z3,z5] (Q [6,32,z0,z2,z1,z4,z3,z5])) [6,47,z0,z2,z1,z4,z3,z5] (N (Q [6,52,z0,z2,z1,z4,z3,z5]) [6,53,z0,z2,z1,z4,z3,z5] (Q [6,62,z0,z2,z1,z4,z3,z5]))) [6,63,z7,z2,z1,z4,z3,z5] (N (N (Q [6,63,z0,z2,z1,z4,z3,z5]) [6,63,z210,z2,z1,z4,z3,z5] (Q [6,64,z0,z2,z1,z4,z3,z5])) [6,65,z0,z2,z1,z4,z3,z5] (N (Q [6,66,z0,z2,z1,z4,z3,z5]) [6,128,z0,z2,z1,z4,z3,z5] E))) [6,129,z0,z2,z1,z4,z3,z5] (N (N (N (Q [6,192,z0,z2,z1,z4,z3,z5]) [6,193,z11,z0,z2,z1,z4,z3] (Q [6,193,z87,z2,z1,z4,z3,z5])) [6,193,z0,z18,z1,z4,z3,z5] (N (Q [6,193,z0,z2,z1,z4,z3,z5]) [6,193,z0,z2,z1,z4,z3,z12] (Q [6,193,z0,z2,z1,z3,z8,z5]))) [6,193,z0,z2,z119,z4,z3,z5] (N (N (Q [6,193,z139,z2,z1,z4,z3,z5]) [6,255,z0,z2,z1,z4,z3] (Q [6,255,z0,z2,z1,z4,z3,z5])) [6,255,z0,z2,z1,z4,z3,z41] (N (Q [6,256,z0,z2,z1,z4,z3,z5]) [6,512,z0,z2,z1,z4,z3,z5] E)))) [6,512,z0,z2,z1,z4,z3,z127] (N (N (N (N (Q [6,512,z0,z2,z1,z4,z3,z21]) [6,512,z0,z2,z1,z33,z3,z5] (Q [6,512,z0,z2,z93,z4,z3,z5])) [6,512,z0,z2,z25,z4,z3,z5] (N (Q [6,512,z0,z55,z1,z4,z3,z5]) [6,548,z0,z2,z1,z4,z3,z5] (Q [6,548,z0,z154,z1,z4,z3,z5]))) [6,549,z0,z2,z1,z4,z3,z5] (N (N (Q [6,576,z0,z2,z1,z4,z3,z5]) [6,582,z0,z2,z1,z4,z3,z5] (Q [6,772,z0,z2,z1,z4,z3,z5])) [6,774,z0,z2,z1,z4,z3,z5] (N (Q [6,832,z0,z2,z1,z4,z3,z5]) [6,838,z0,z36,z1,z4,z3,z5] E))) [6,838,z0,z2,z75,z4,z3] (N (N (N (Q [6,838,z0,z2,z1,z54,z3,z5]) [6,838,z0,z2,z1,z4,z3,z5] (Q [6,838,z0,z2,z1,z33,z3,z5])) [6,838,z0,z423,z1,z4,z3,z5] (N (Q [6,895,z0,z2,z1,z4,z3,z5]) [6,967,z0,z2,z1,z4,z3] (Q [6,967,z0,z2,z1,z4,z3,z5]))) [6,z110,z0,z2,z1,z4,z3,z5] (N (N (Q [6,z110,z0,z2,z1,z4,z3,z115]) [6,z110,z0,z2,z1,z4,z3,z21] (Q [6,z110,z0,z2,z1,z4,z3,z41])) [6,z110,z0,z2,z1,z33,z3,z5] (N (Q [6,z110,z0,z2,z93,z4,z3,z5]) [6,z110,z0,z2,z25,z4,z3,z5] E)))))
set_option maxRecDepth 100000 in
def S_21 : BT := (N (N (N (N (N (Q [6,2596,z0,z2,z1,z4,z3,z5]) [6,2604,z0,z2,z1,z4,z3,z5] (Q [6,2606,z0,z2,z1,z4,z3,z5])) [6,z9,z13,z11,z2,z1,z4,z3] (N (Q [6,z9,z13,z2,z1,z4,z30]) [6,z9,z231,z2,z1,z4,z5] (Q [6,z9,z11,z0,z2,z1,z4,z29]))) [6,z9,z11,z28,z2,z1,z4,z5] (N (N (Q [6,z9,z11,z19,z2,z1,z4,z3]) [6,z9,z11,z2,z1,z4,z29] (Q [6,z9,z11,z2,z1,z4,z29,z3])) [6,z9,z11,z2,z1,z4,z29,z5] (N (Q [6,z9,z11,z2,z1,z4,z3,z5]) [6,z9,z11,z2,z1,z4,z3,z21] E))) [6,z9,z11,z2,z1,z4,z3,z31] (N (N (N (Q [6,z9,z11,z2,z1,z4,z3,z23]) [6,z9,z11,z2,z1,z4,z8,z5] (Q [6,z9,z11,z2,z1,z4,z51,z5])) [6,z9,z11,z2,z1,z4,z30,z5] (N (Q [6,z9,z11,z2,z1,z33,z3,z5]) [6,z9,z11,z2,z25,z4,z3,z5] (Q [6,z9,z232,z2,z1,z4,z3,z5]))) [6,z9,z252,z2,z1,z4,z3,z5] (N (N (Q [6,z9,z87,z2,z1,z4,z3,z5]) [6,z9,z7,z2,z1,z4,z3,z5] (Q [6,z9,z7,z2,z1,z4,z3,z21])) [6,z9,z0,z91,z2,z1,z4,z5] (N (Q [6,z9,z0,z233,z2,z1,z4,z5]) [6,z9,z0,z6,z4,z3,z16,z5] E)))) [6,z9,z0,z26,z1,z4,z3,z5] (N (N (N (N (Q [6,z9,z0,z15,z2,z1,z8,z5]) [6,z9,z0,z14,z2,z1,z8,z5] (Q [6,z9,z0,z35,z2,z1,z3,z5])) [6,z9,z0,z96,z2,z1,z4,z5] (N (Q [6,z9,z0,z28,z2,z1,z4,z5]) [6,z9,z0,z28,z2,z1,z4,z21] (Q [6,z9,z0,z28,z2,z1,z33,z5]))) [6,z9,z0,z28,z2,z25,z4,z5] (N (N (Q [6,z9,z0,z28,z55,z1,z4,z5]) [6,z9,z0,z117,z2,z1,z4,z5] (Q [6,z9,z0,z32,z2,z1,z4,z5])) [6,z9,z0,z32,z55,z1,z4,z5] (N (Q [6,z9,z0,z58,z2,z1,z4,z5]) [6,z9,z0,z58,z1,z4,z5] E))) [6,z9,z0,z36,z1,z4,z3,z5] (N (N (N (Q [6,z9,z0,z171,z1,z4,z3,z5]) [6,z9,z0,z18,z1,z4,z3,z5] (Q [6,z9,z0,z2,z193,z1,z4,z5])) [6,z9,z0,z2,z45,z1,z4,z3] (N (Q [6,z9,z0,z2,z1,z48,z3,z5]) [6,z9,z0,z2,z1,z162,z3,z5] (Q [6,z9,z0,z2,z1,z4,z29,z5]))) [6,z9,z0,z2,z1,z4,z29,z21] (N (N (Q [6,z9,z0,z2,z1,z4,z29,z12]) [6,z9,z0,z2,z1,z4,z24,z5] (Q [6,z9,z0,z2,z1,z4,z24,z21])) [6,z9,z0,z2,z1,z4,z274,z5] (N (Q [6,z9,z0,z2,z1,z4,z234,z5]) [6,z9,z0,z2,z1,z4,z63,z5] E)))))
set_option maxRecDepth 100000 in
def S_22 : BT := (N (N (N (N (N (Q [6,z9,z0,z2,z1,z4,z3,z34]) [6,z9,z0,z2,z1,z4,z3,z5] (Q [6,z9,z0,z2,z1,z4,z3,z127])) [6,z9,z0,z2,z1,z4,z3,z115] (N (Q [6,z9,z0,z2,z1,z4,z3,z21]) [6,z9,z0,z2,z1,z4,z3,z41] (Q [6,z9,z0,z2,z1,z4,z187,z5]))) [6,z9,z0,z2,z1,z4,z148,z5] (N (N (Q [6,z9,z0,z2,z1,z4,z167,z5]) [6,z9,z0,z2,z1,z4,z111,z5] (Q [6,z9,z0,z2,z1,z4,z27,z5])) [6,z9,z0,z2,z1,z4,z118,z5] (N (Q [6,z9,z0,z2,z1,z4,z40,z5]) [6,z9,z0,z2,z1,z4,z204,z5] E))) [6,z9,z0,z2,z1,z4,z8,z5] (N (N (N (Q [6,z9,z0,z2,z1,z4,z8,z21]) [6,z9,z0,z2,z1,z4,z208,z5] (Q [6,z9,z0,z2,z1,z4,z34])) [6,z9,z0,z2,z1,z4,z34,z30] (N (Q [6,z9,z0,z2,z1,z4,z34,z5]) [6,z9,z0,z2,z1,z4,z62,z5] (Q [6,z9,z0,z2,z1,z4,z51,z5]))) [6,z9,z0,z2,z1,z4,z30,z5] (N (N (Q [6,z9,z0,z2,z1,z4,z30,z21]) [6,z9,z0,z2,z1,z4,z175,z5] (Q [6,z9,z0,z2,z1,z33,z29,z5])) [6,z9,z0,z2,z1,z33,z3,z5] (N (Q [6,z9,z0,z2,z1,z33,z3,z21]) [6,z9,z0,z2,z1,z33,z8,z5] E)))) [6,z9,z0,z2,z1,z33,z30,z5] (N (N (N (N (Q [6,z9,z0,z2,z1,z44,z8,z5]) [6,z9,z0,z2,z1,z29,z27,z5] (Q [6,z9,z0,z2,z1,z3,z27,z5])) [6,z9,z0,z2,z1,z27,z5] (N (Q [6,z9,z0,z2,z1,z8,z5,z23]) [6,z9,z0,z2,z93,z4,z3,z5] (Q [6,z9,z0,z2,z25,z4,z29,z5]))) [6,z9,z0,z2,z25,z4,z3,z5] (N (N (Q [6,z9,z0,z2,z25,z4,z3,z21]) [6,z9,z0,z2,z25,z4,z8,z5] (Q [6,z9,z0,z2,z25,z4,z30,z5])) [6,z9,z0,z2,z25,z33,z3,z5] (N (Q [6,z9,z0,z55,z25,z4,z3,z5]) [6,z9,z80,z2,z1,z4,z3,z5] E))) [6,z9,z17,z2,z1,z4,z30,z5] (N (N (N (Q [6,z9,z15,z2,z1,z30,z5]) [6,z9,z10,z2,z4,z30,z5] (Q [6,z9,z58,z2,z1,z4,z5])) [6,z9,z58,z1,z4,z30,z5] (N (Q [6,z9,z2,z193,z1,z4,z5]) [6,z9,z2,z1,z103,z30,z5] (Q [6,z9,z2,z1,z4,z3,z34]))) [6,z9,z2,z1,z4,z167,z5] (N (N (Q [6,z9,z2,z1,z4,z34]) [6,z9,z2,z1,z4,z34,z30] (Q [6,z9,z2,z1,z4,z34,z5])) [6,z9,z2,z1,z4,z62,z5] (N (Q [6,z9,z2,z1,z4,z51,z5]) [6,z9,z2,z1,z4,z30,z5] E)))))
set_option maxRecDepth 100000 in
def S_23 : BT := (N (N (N (N (N (Q [6,z9,z2,z1,z4,z175,z5]) [6,z9,z2,z1,z33,z30,z5] (Q [6,z9,z2,z1,z44,z8,z5])) [6,z9,z2,z25,z4,z30,z5] (N (Q [6,2660,z0,z2,z1,z4,z3,z5]) [6,z211,z13,z11,z2,z1,z4,z3] (Q [6,z211,z11,z2,z1,z4,z3,z5]))) [6,z211,z0,z2,z1,z4,z3,z5] (N (N (Q [6,z211,z80,z2,z1,z4,z3]) [6,z211,z80,z2,z1,z4,z3,z5] (Q [6,3918,z0,z2,z1,z4,z3,z5])) [6,4096,z0,z2,z1,z4,z3,z5] (N (Q [6,z72,z39,z0,z2,z1,z3,z5]) [6,z72,z0,z6,z2,z3,z53,z5] E))) [6,z72,z0,z6,z4,z3,z16,z5] (N (N (N (Q [6,z72,z0,z19,z1,z4,z3,z5]) [6,z72,z0,z2,z1,z46,z3,z5] (Q [6,z72,z0,z2,z1,z4,z3,z5])) [6,z72,z0,z2,z1,z4,z3,z89] (N (Q [6,z72,z0,z2,z1,z4,z152,z5]) [6,z72,z0,z2,z1,z3,z8,z5] (Q [6,z72,z0,z2,z1,z3,z253,z5]))) [6,z72,z0,z2,z1,z3,z38,z5] (N (N (Q [6,z72,z0,z4,z3,z16,z5]) [6,z72,z112,z2,z1,z4,z3,z5] (Q [6,4273,z0,z2,z1,z4,z3,z5])) [6,4496,z0,z2,z1,z4,z3,z5] (N (Q [6,z330,z0,z26,z1,z4,z3,z5]) [6,z330,z0,z2,z130,z1,z3,z5] E)))) [6,z330,z0,z2,z1,z4,z3,z5] (N (N (N (N (Q [6,4916,z0,z2,z1,z4,z3,z5]) [6,4992,z0,z2,z1,z4,z3,z5] (Q [6,z163,z11,z0,z2,z1,z4,z3])) [6,z163,z0,z19,z1,z4,z3,z5] (N (Q [6,z163,z0,z2,z1,z4,z3,z5]) [6,z163,z0,z2,z1,z4,z3,z12] (Q [6,z163,z0,z212,z1,z4,z3]))) [6,z163,z0,z212,z1,z4,z3,z5] (N (N (Q [6,5392,z0,z2,z1,z4,z3,z5]) [6,5504,z0,z2,z1,z4,z3,z5] (Q [6,z141,z11,z0,z2,z1,z4,z3])) [6,z141,z11,z2,z1,z4,z3] (N (Q [6,z141,z0,z2,z1,z4,z24,z5]) [6,z141,z0,z2,z1,z4,z3,z5] E))) [6,z141,z0,z2,z1,z4,z3,z95] (N (N (N (Q [6,z141,z0,z2,z1,z4,z3,z12]) [6,z141,z0,z2,z1,z4,z191,z5] (Q [6,z141,z80,z2,z1,z4,z3,z5])) [6,z282,z0,z2,z1,z4,z3] (N (Q [6,z282,z0,z2,z1,z4,z3,z5]) [6,z282,z0,z2,z1,z4,z3,z21] (Q [6,5585,z0,z2,z1,z4,z3,z5]))) [6,6102,z0,z2,z1,z4,z3,z5] (N (N (Q [6,z424,z0,z2,z1,z4,z3]) [6,z424,z0,z2,z1,z4,z3,z5] (Q [6,7936,z0,z2,z1,z4,z3,z5])) [6,z142,z39,z0,z2,z1,z3,z5] (N (Q [6,z142,z0,z2,z1,z46,z3,z5]) [6,z142,z0,z2,z1,z4,z3,z5] E)))))
set_option maxRecDepth 100000 in
def S_24 : BT := (N (N (N (N (N (Q [6,z142,z0,z2,z1,z114,z3,z5]) [6,z142,z0,z2,z1,z3,z8,z5] (Q [6,z142,z0,z2,z1,z3,z38,z5])) [6,8063,z0,z2,z1,z4,z3,z5] (N (Q [6,8125,z0,z2,z1,z4,z3,z5]) [6,z425,z0,z2,z1,z4,z3] (Q [6,z425,z0,z2,z1,z4,z3,z5]))) [6,z90,z11,z0,z2,z1,z4,z3] (N (N (Q [6,z90,z0,z28,z2,z1,z4,z5]) [6,z90,z0,z2,z1,z4,z29,z5] (Q [6,z90,z0,z2,z1,z4,z3,z5])) [6,z90,z0,z2,z1,z4,z3,z12] (N (Q [6,z90,z0,z2,z1,z4,z148]) [6,z90,z0,z2,z1,z4,z148,z5] E))) [6,z90,z0,z2,z1,z4,z8,z5] (N (N (N (Q [6,z90,z0,z2,z1,z4,z30,z5]) [6,z426,z0,z2,z1,z4,z3] (Q [6,z426,z0,z2,z1,z4,z3,z5])) [6,8181,z0,z2,z1,z4,z3,z5] (N (Q [6,8190,z0,z2,z1,z4,z3,z5]) [6,z13,z67,z2,z1,z4,z3] (Q [6,z13,z331,z2,z1,z4,z3]))) [6,z13,z332,z0,z1,z4,z3] (N (N (Q [6,z13,z57,z2,z1,z4,z3]) [6,z13,z39,z11,z2,z1,z4,z3] (Q [6,z13,z202,z0,z2,z1,z3])) [6,z13,z202,z0,z2,z1,z3,z5] (N (Q [6,z13,z68,z2,z1,z4,z3]) [6,z13,z11,z0,z2,z1,z4,z3] E)))) [6,z13,z11,z0,z2,z1,z4,z51] (N (N (N (N (Q [6,z13,z11,z2,z1,z4,z3,z20]) [6,z13,z11,z2,z1,z4,z3,z31] (Q [6,z13,z87,z2,z1,z4,z3])) [6,z13,z87,z2,z1,z4,z3,z5] (N (Q [6,z13,z7,z0,z2,z1,z4,z3]) [6,z13,z7,z2,z1,z4,z3] (Q [6,z13,z7,z2,z1,z4,z3,z5]))) [6,z13,z7,z2,z1,z4,z3,z12] (N (N (Q [6,z13,z0,z100,z2,z1,z4,z3]) [6,z13,z0,z17,z15,z2,z1] (Q [6,z13,z0,z17,z10,z2,z4])) [6,z13,z0,z17,z2,z1,z4] (N (Q [6,z13,z0,z6,z4,z3,z16]) [6,z13,z0,z6,z4,z3,z16,z5] E))) [6,z13,z0,z26,z1,z4,z3] (N (N (N (Q [6,z13,z0,z26,z1,z4,z3,z5]) [6,z13,z0,z15,z10,z2,z3] (Q [6,z13,z0,z15,z2,z1,z3])) [6,z13,z0,z71,z1,z4,z3] (N (Q [6,z13,z0,z35,z2,z1,z3]) [6,z13,z0,z35,z2,z1,z3,z5] (Q [6,z13,z0,z10,z2,z75,z4,z3]))) [6,z13,z0,z10,z2,z4,z3] (N (N (Q [6,z13,z0,z10,z82,z4,z3]) [6,z13,z0,z28,z2,z1,z4,z12] (Q [6,z13,z0,z28,z1,z4,z37])) [6,z13,z0,z32,z2,z1,z4] (N (Q [6,z13,z0,z32,z2,z1,z4,z5]) [6,z13,z0,z248,z2,z1,z4] E)))))
set_option maxRecDepth 100000 in
def S_25 : BT := (N (N (N (N (N (Q [6,z13,z0,z58,z1,z4,z3]) [6,z13,z0,z58,z1,z4,z3,z5] (Q [6,z13,z0,z36,z1,z4,z3])) [6,z13,z0,z36,z1,z4,z3,z5] (N (Q [6,z13,z0,z18,z1,z4,z3]) [6,z13,z0,z18,z1,z4,z3,z5] (Q [6,z13,z0,z2,z45,z1,z4,z3]))) [6,z13,z0,z2,z1,z48,z3] (N (N (Q [6,z13,z0,z2,z1,z48,z3,z5]) [6,z13,z0,z2,z1,z103,z3] (Q [6,z13,z0,z2,z1,z4,z94,z3])) [6,z13,z0,z2,z1,z4,z29,z12] (N (Q [6,z13,z0,z2,z1,z4,z24]) [6,z13,z0,z2,z1,z4,z24,z5] E))) [6,z13,z0,z2,z1,z4,z63] (N (N (N (Q [6,z13,z0,z2,z1,z4,z79]) [6,z13,z0,z2,z1,z4,z3] (Q [6,z13,z0,z2,z1,z4,z3,z34])) [6,z13,z0,z2,z1,z4,z3,z51] (N (Q [6,z13,z0,z2,z1,z4,z3,z5]) [6,z13,z0,z2,z1,z4,z3,z128] (Q [6,z13,z0,z2,z1,z4,z3,z21]))) [6,z13,z0,z2,z1,z4,z3,z135] (N (N (Q [6,z13,z0,z2,z1,z4,z3,z95]) [6,z13,z0,z2,z1,z4,z3,z41] (Q [6,z13,z0,z2,z1,z4,z3,z12])) [6,z13,z0,z2,z1,z4,z148,z12] (N (Q [6,z13,z0,z2,z1,z4,z40]) [6,z13,z0,z2,z1,z4,z40,z5] E)))) [6,z13,z0,z2,z1,z4,z8,z12] (N (N (N (N (Q [6,z13,z0,z2,z1,z4,z51]) [6,z13,z0,z2,z1,z4,z51,z5] (Q [6,z13,z0,z2,z1,z4,z30,z12])) [6,z13,z0,z2,z1,z33,z3] (N (Q [6,z13,z0,z2,z1,z33,z3,z5]) [6,z13,z0,z2,z1,z3,z27] (Q [6,z13,z0,z2,z1,z3,z27,z5]))) [6,z13,z0,z2,z1,z3,z61] (N (N (Q [6,z13,z0,z2,z1,z3,z61,z5]) [6,z13,z0,z2,z25,z4,z3] (Q [6,z13,z0,z2,z25,z4,z3,z5])) [6,z13,z0,z2,z4,z3,z131] (N (Q [6,z13,z0,z2,z4,z3,z86]) [6,z13,z0,z2,z4,z3,z70] E))) [6,z13,z17,z2,z1,z4,z20] (N (N (N (Q [6,z13,z15,z2,z1,z3,z20]) [6,z13,z10,z2,z4,z3,z20] (Q [6,z13,z2,z1,z4,z120,z3])) [6,z13,z2,z1,z4,z3,z20] (N (Q [6,z13,z2,z1,z4,z3,z62]) [6,8256,z0,z2,z1,z4,z3,z5] (Q [6,16384,z0,z2,z1,z4,z3,z5]))) [6,16388,z0,z2,z1,z4,z3,z5] (N (N (Q [6,16900,z0,z2,z1,z4,z3,z5]) [6,24576,z0,z2,z1,z4,z3,z5] (Q [6,z254,428591,z2,z1,z4,z3,z5])) [6,z254,z0,z2,z1,z4,z3,z104] (N (Q [6,z254,z0,z2,z1,z4,z3,z5]) [6,z254,z0,z2,z1,z4,z3,z270] E)))))
set_option maxRecDepth 100000 in
def S_26 : BT := (N (N (N (N (N (Q [6,z427,z0,z2,z1,z3,z5]) [6,z428,z0,z2,z1,z4,z3,z5] (Q [6,z428,z0,z2,z4,z3,z5])) [6,z429,z0,z2,z1,z4,z3] (N (Q [6,z429,z0,z2,z1,z4,z3,z5]) [6,57408,z0,z2,z1,z4,z3,z5] (Q [6,65536,z0,z2,z1,z4,z3,z5]))) [6,z231,z0,z58,z1,z4,z3,z5] (N (N (Q [6,z231,z0,z2,z1,z4,z3,z34]) [6,z231,z0,z2,z1,z4,z3,z5] (Q [6,z231,z0,z2,z1,z4,z3,z269])) [6,z430,z0,z2,z1,z4,z3,z5] (N (Q [6,z430,z0,z2,z1,z4,z5]) [6,z431,z0,z2,z1,z4,z3,z5] E))) [6,z431,z2,z1,z4,z3,z5] (N (N (N (Q [6,z264,z0,z2,z1,z4,z3]) [6,z264,z0,z2,z1,z4,z3,z34] (Q [6,z264,z0,z2,z1,z4,z3,z5])) [6,131072,z0,z2,z1,z4,z3,z5] (N (Q [6,z275,z0,z6,z4,z3,z16,z5]) [6,z275,z0,z2,z1,z4,z3,z5] (Q [6,131617,z0,z2,z1,z4,z3,z5]))) [6,131621,z0,z2,z1,z4,z3,z5] (N (N (Q [6,z432,z0,z2,z1,z4,z3,z5]) [6,z432,z2,z1,z4,z3,z5] (Q [6,135217,z0,z2,z1,z4,z3,z5])) [6,z143,z0,z6,z1,z4,z3,z5] (N (Q [6,z143,z0,z2,z1,z4,z3,z5]) [6,z143,z0,z2,z1,z4,z149,z5] E)))) [6,z143,z0,z2,z1,z150,z3,z5] (N (N (N (N (Q [6,z143,z0,z2,z101,z4,z3,z5]) [6,z143,z0,z160,z1,z4,z3,z5] (Q [6,147457,z0,z2,z1,z4,z3,z5])) [6,z433,z0,z36,z1,z4,z3,z5] (N (Q [6,z433,z0,z2,z1,z4,z3,z5]) [6,147493,z0,z2,z1,z4,z3,z5] (Q [6,z434,z7,z2,z1,z4,z3,z5]))) [6,z434,z0,z2,z1,z4,z3,z5] (N (N (Q [6,z435,z0,z18,z1,z4,z3,z5]) [6,z435,z0,z2,z1,z4,z3,z5] (Q [6,z22,z296,z0,z6,z4,z3,z5])) [6,z22,z296,z6,z4,z3,z5] (N (Q [6,z22,305226,z2,z1,z4,z3,z5]) [6,z22,z7,z2,z1,z4,z3,z5] E))) [6,z22,z0,z6,z75,z4,z3,z5] (N (N (N (Q [6,z22,z0,z6,z1,z4,z3,z5]) [6,z22,z0,z6,z157,z4,z3,z5] (Q [6,z22,z0,z6,z4,z3,z49,z5])) [6,z22,z0,z6,z4,z3,z16,z5] (N (Q [6,z22,z0,z6,z4,z3,z53,z5]) [6,z22,z0,z26,z1,z4,z3,z5] (Q [6,z22,z0,z125,z2,z4,z3,z5]))) [6,z22,z0,z125,z43,z4,z3,z5] (N (N (Q [6,z22,z0,z125,z1,z4,z3,z5]) [6,z22,z0,z125,z4,z3,z5] (Q [6,z22,z0,z97,z1,z4,z3,z5])) [6,z22,z0,z35,z2,z1,z3,z5] (N (Q [6,z22,z0,z35,z43,z1,z3,z5]) [6,z22,z0,z117,z1,z4,z3,z5] E)))))
set_option maxRecDepth 100000 in
def S_27 : BT := (N (N (N (N (N (Q [6,z22,z0,z32,z43,z1,z4,z5]) [6,z22,z0,z32,z1,z4,z5] (Q [6,z22,z0,z213,z1,z4,z3,z5])) [6,z22,z0,z169,z1,z4,z3,z5] (N (Q [6,z22,z0,z170,z1,z4,z3,z5]) [6,z22,z0,z36,z1,z4,z3,z5] (Q [6,z22,z0,z18,z1,z4,z3,z5]))) [6,z22,z0,z2,z45,z1,z4,z3] (N (N (Q [6,z22,z0,z2,z130,z1,z3,z5]) [6,z22,z0,z2,z81,z1,z4,z5] (Q [6,z22,z0,z2,z92,z4,z3,z5])) [6,z22,z0,z2,z60,z4,z3,z5] (N (Q [6,z22,z0,z2,z1,z59,z4,z3]) [6,z22,z0,z2,z1,z48,z3,z5] E))) [6,z22,z0,z2,z1,z54,z3,z5] (N (N (N (Q [6,z22,z0,z2,z1,z4,z24,z5]) [6,z22,z0,z2,z1,z4,z3,z34] (Q [6,z22,z0,z2,z1,z4,z3,z5])) [6,z22,z0,z2,z1,z4,z3,z127] (N (Q [6,z22,z0,z2,z1,z4,z3,z21]) [6,z22,z0,z2,z1,z4,z3,z73] (Q [6,z22,z0,z2,z1,z4,z3,z41]))) [6,z22,z0,z2,z1,z4,z149,z5] (N (N (Q [6,z22,z0,z2,z1,z4,z40,z5]) [6,z22,z0,z2,z1,z33,z3,z5] (Q [6,z22,z0,z2,z1,z150,z3,z5])) [6,z22,z0,z2,z1,z3,z27,z5] (N (Q [6,z22,z0,z2,z93,z4,z3,z5]) [6,z22,z0,z2,z25,z4,z3,z5] E)))) [6,z22,z0,z2,z101,z4,z3,z5] (N (N (N (N (Q [6,z22,z0,z55,z1,z4,z3,z5]) [6,z22,z0,z226,z1,z4,z3,z5] (Q [6,z22,z0,z214,z1,z4,z3,z5])) [6,z22,z0,z154,z1,z4,z3,z5] (N (Q [6,z22,z0,z215,z1,z4,z3,z5]) [6,z22,z0,z45,z43,z1,z4,z3] (Q [6,z22,z0,z160,z1,z4,z3,z5]))) [6,z22,z0,z216,z1,z4,z3,z5] (N (N (Q [6,z22,z0,z43,z1,z4,z3,z5]) [6,z22,z0,z92,z4,z3,z5] (Q [6,z22,z0,z1,z48,z3,z5])) [6,z22,z0,z1,z4,z3,z65] (N (Q [6,z22,z125,z2,z4,z3,z5]) [6,z22,z35,z2,z1,z3,z5] E))) [6,z22,z32,z2,z1,z4,z5] (N (N (N (Q [6,z22,z2,z1,z4,z24,z5]) [6,z22,z2,z1,z4,z3,z21] (Q [6,z22,z55,z1,z4,z3,z5])) [6,z22,z193,z1,z4,z3,z5] (N (Q [6,z22,z43,z82,z1,z4,z3,z5]) [6,z436,z0,z2,z1,z4,z3,z5] (Q [6,z436,z2,z1,z4,z3,z5]))) [6,z437,z0,z2,z1,z4,z3,z5] (N (N (Q [6,z437,z2,z1,z4,z3,z5]) [6,z438,z0,z2,z1,z4,z3,z5] (Q [6,z438,z2,z1,z4,z3,z5])) [6,z67,303114,z2,z1,z4,z3,z5] (N (Q [6,z67,z11,z2,z1,z4,z3,z5]) [6,z67,z0,z6,z1,z4,z3,z5] E)))))
set_option maxRecDepth 100000 in
def S_28 : BT := (N (N (N (N (N (Q [6,z67,z0,z2,z1,z4,z3,z5]) [6,z67,z0,z55,z1,z4,z3,z5] (Q [6,z67,z0,z43,z1,z4,z3,z5])) [6,z67,z17,z2,z1,z4,z5] (N (Q [6,z67,z6,z1,z4,z3,z5]) [6,z67,z15,z2,z1,z3,z5] (Q [6,z67,z10,z2,z4,z3,z5]))) [6,z67,z28,z2,z1,z4,z5] (N (N (Q [6,z67,z28,z1,z4,z37,z5]) [6,z67,z2,z1,z4,z3,z5] (Q [6,z67,z55,z1,z4,z3,z5])) [6,z67,z82,z1,z4,z3,z5] (N (Q [6,z331,z0,z2,z1,z4,z3,z5]) [6,z331,z2,z1,z4,z3,z5] E))) [6,z439,z0,z2,z1,z4,z3,z5] (N (N (N (Q [6,z439,z0,z1,z4,z3,z5]) [6,z332,z0,z2,z1,z4,z3,z5] (Q [6,z332,z0,z1,z4,z3,z5])) [6,155647,z0,z2,z1,z4,z3,z5] (N (Q [6,z367,z0,z2,z1,z4,z3,z5]) [6,z368,z0,z2,z1,z4,z3,z5] (Q [6,z57,z225,z2,z1,z4,z3,z5]))) [6,z57,z0,z6,z2,z4,z3,z5] (N (N (Q [6,z57,z0,z6,z4,z3,z16,z5]) [6,z57,z0,z6,z4,z3,z5] (Q [6,z57,z0,z2,z1,z4,z3,z5])) [6,z57,z17,z2,z1,z4,z5] (N (Q [6,z57,z6,z2,z4,z3,z5]) [6,z57,z6,z4,z3,z16,z5] E)))) [6,z57,z6,z4,z3,z5] (N (N (N (N (Q [6,z57,z15,z2,z1,z3,z5]) [6,z57,z14,z1,z4,z3,z5] (Q [6,z57,z10,z2,z4,z3,z5])) [6,z57,z2,z1,z4,z79,z5] (N (Q [6,z57,z2,z1,z4,z3,z5]) [6,z57,z2,z4,z3,z5,z52] (Q [6,z283,z0,z2,z1,z4,z3,z5]))) [6,z283,z2,z1,z4,z3,z5] (N (N (Q [6,188416,z0,z2,z1,z4,z3,z5]) [6,188417,z0,z2,z1,z4,z3,z5] (Q [6,z201,z39,z2,z1,z4,z3,z5])) [6,z201,z0,z2,z1,z4,z3,z5] (N (Q [6,z201,z105,z2,z1,z4,z3,z5]) [6,z201,z105,z2,z1,z3,z5] E))) [6,189029,z0,z2,z1,z4,z3,z5] (N (N (N (Q [6,z284,z0,z2,z1,z4,z3,z5]) [6,z284,z15,z2,z1,z3,z5] (Q [6,z284,z2,z1,z4,z3,z5])) [6,z440,z0,z2,z1,z4,z3,z5] (N (Q [6,z440,z2,z1,z4,z3,z5]) [6,196657,z0,z2,z1,z4,z3,z5] (Q [6,212992,z0,z2,z1,z4,z3,z5]))) [6,212993,z0,z2,z1,z4,z3,z5] (N (N (Q [6,z144,z0,z6,z1,z4,z3,z5]) [6,z144,z0,z28,z1,z4,z3,z5] (Q [6,z144,z0,z2,z1,z4,z3,z5])) [6,z144,z0,z216,z1,z4,z3,z5] (N (Q [6,z144,z0,z43,z1,z4,z3,z5]) [6,213557,z0,z2,z1,z4,z3,z5] E)))))
set_option maxRecDepth 100000 in
def S_29 : BT := (N (N (N (N (N (Q [6,z441,z0,z1,z4,z3,z5]) [6,z313,z0,z2,z1,z4,z3,z5] (Q [6,z313,z0,z2,z1,z4,z5])) [6,253952,z0,z2,z1,z4,z3,z5] (N (Q [6,z333,z0,z2,z1,z4,z3,z5]) [6,253969,z0,z2,z1,z4,z3,z5] (Q [6,z334,z0,z2,z1,z4,z3,z5]))) [6,z334,z0,z2,z1,z4,z40,z5] (N (N (Q [6,z334,z0,z2,z1,z4,z5]) [6,254017,z0,z2,z1,z4,z3,z5] (Q [6,z335,z0,z2,z1,z4,z3,z5])) [6,z335,z0,z2,z1,z3,z27,z5] (N (Q [6,z335,z0,z2,z1,z3,z5]) [6,262143,z0,z2,z1,z4,z3,z5] E))) [6,z194,z0,z14,z2,z1,z3,z5] (N (N (N (Q [6,z194,z0,z2,z1,z4,z3,z5]) [6,z194,z0,z2,z1,z4,z40,z5] (Q [6,z194,z0,z2,z1,z159,z3,z5])) [6,z194,z0,z2,z132,z4,z3,z5] (N (Q [6,262146,z0,z2,z1,z4,z3,z5]) [6,262150,z0,z2,z1,z4,z3,z5] (Q [6,262190,z0,z2,z1,z4,z3,z5]))) [6,z98,z0,z15,z2,z1,z3,z5] (N (N (Q [6,z98,z0,z235,z2,z1,z3,z5]) [6,z98,z0,z14,z2,z1,z3,z5] (Q [6,z98,z0,z2,z1,z47,z3,z5])) [6,z98,z0,z2,z1,z4,z3,z5] (N (Q [6,z98,z0,z2,z1,z44,z3,z5]) [6,z98,z0,z2,z1,z236,z3,z5] E)))) [6,z98,z0,z2,z1,z236,z5] (N (N (N (N (Q [6,z98,z0,z2,z1,z3,z5,z23]) [6,z98,z210,z2,z1,z4,z3,z5] (Q [6,262662,z0,z2,z1,z4,z3,z5])) [6,z442,z0,z2,z1,z48,z3,z5] (N (Q [6,z442,z0,z2,z1,z4,z3,z5]) [6,z443,z7,z2,z1,z4,z3,z5] (Q [6,z443,z0,z2,z1,z4,z3,z5]))) [6,z39,z7,z2,z1,z4,z3,z5] (N (N (Q [6,z39,z0,z6,z4,z3,z16,z5]) [6,z39,z0,z26,z1,z4,z3,z5] (Q [6,z39,z0,z14,z19,z1,z3,z5])) [6,z39,z0,z14,z2,z1,z3,z5] (N (Q [6,z39,z0,z14,z154,z1,z3,z5]) [6,z39,z0,z35,z2,z1,z3,z5] E))) [6,z39,z0,z32,z2,z1,z4,z5] (N (N (N (Q [6,z39,z0,z36,z1,z4,z3,z5]) [6,z39,z0,z18,z1,z4,z3,z5] (Q [6,z39,z0,z18,z1,z3,z5])) [6,z39,z0,z2,z45,z1,z4,z3] (N (Q [6,z39,z0,z2,z1,z176,z3,z5]) [6,z39,z0,z2,z1,z172,z3,z5] (Q [6,z39,z0,z2,z1,z107,z3,z5]))) [6,z39,z0,z2,z1,z48,z3,z5] (N (N (Q [6,z39,z0,z2,z1,z4,z24,z5]) [6,z39,z0,z2,z1,z4,z3,z34] (Q [6,z39,z0,z2,z1,z4,z3,z5])) [6,z39,z0,z2,z1,z4,z3,z115] (N (Q [6,z39,z0,z2,z1,z4,z3,z21]) [6,z39,z0,z2,z1,z4,z3,z41] E)))))
set_option maxRecDepth 100000 in
def S_30 : BT := (N (N (N (N (N (Q [6,z39,z0,z2,z1,z33,z3,z5]) [6,z39,z0,z2,z1,z137,z3,z5] (Q [6,z39,z0,z2,z1,z159,z3,z5])) [6,z39,z0,z2,z1,z3,z27,z5] (N (Q [6,z39,z0,z2,z1,z3,z41]) [6,z39,z0,z2,z93,z4,z3,z5] (Q [6,z39,z0,z2,z25,z4,z3,z5]))) [6,z39,z0,z2,z132,z4,z3,z5] (N (N (Q [6,z39,z80,z2,z1,z4,z3,z5]) [6,z39,z2,z1,z47,z30,z5] (Q [6,z39,z2,z1,z4,z3,z34])) [6,z39,z2,z1,z4,z51,z5] (N (Q [6,z39,z2,z1,z159,z3,z5]) [6,z39,z2,z1,z255,z3,z5] E))) [6,264766,z0,z2,z1,z4,z3,z5] (N (N (N (Q [6,z444,z0,z2,z1,z4,z3,z5]) [6,z444,z0,z2,z1,z4,z40,z5] (Q [6,z256,z11,z2,z1,z4,z3,z5])) [6,z256,z0,z14,z2,z1,z3,z5] (N (Q [6,z256,z0,z2,z1,z4,z3,z5]) [6,z256,z0,z2,z1,z33,z3,z5] (Q [6,264815,z0,z2,z1,z4,z3,z5]))) [6,z164,z0,z6,z2,z1,z3,z5] (N (N (Q [6,z164,z0,z97,z2,z1,z3,z5]) [6,z164,z0,z2,z1,z4,z3,z5] (Q [6,z164,z0,z2,z1,z3,z5])) [6,z202,z0,z80,z2,z1,z3,z5] (N (Q [6,z202,z0,z165,z2,z1,z3,z5]) [6,z202,z0,z2,z1,z4,z3,z5] E)))) [6,z202,z0,z2,z1,z29,z3,z5] (N (N (N (N (Q [6,z202,z0,z2,z1,z3,z5]) [6,270335,z0,z2,z1,z4,z3,z5] (Q [6,270336,z0,z2,z1,z4,z3,z5])) [6,270338,z0,z2,z1,z4,z3,z5] (N (Q [6,z225,z0,z6,z4,z3,z16,z5]) [6,z225,z0,z6,z4,z3,z5] (Q [6,z225,z0,z2,z1,z4,z3,z5]))) [6,z445,z0,z2,z1,z4,z3,z5] (N (N (Q [6,z445,z0,z2,z4,z3,z5]) [6,278527,z0,z2,z1,z4,z3,z5] (Q [6,286720,z0,z2,z1,z4,z3,z5])) [6,z297,z0,z2,z161,z4,z5] (N (Q [6,z297,z0,z2,z1,z4,z3,z5]) [6,286783,z0,z2,z1,z4,z3,z5] E))) [6,286786,z0,z2,z1,z4,z3,z5] (N (N (N (Q [6,286790,z0,z2,z1,z4,z3,z5]) [6,z257,z0,z2,z1,z4,z3,z5] (Q [6,z257,z237,z2,z1,z4,z3,z5])) [6,z257,z237,z2,z4,z3,z5] (N (Q [6,z446,z0,z2,z1,z4,z3,z5]) [6,z446,z0,z2,z4,z3,z5] (Q [6,289350,z0,z2,z1,z4,z3,z5]))) [6,289390,z0,z2,z1,z4,z3,z5] (N (N (Q [6,289391,z0,z2,z1,z4,z3,z5]) [6,294911,z0,z2,z1,z4,z3,z5] (Q [6,319502,z0,z2,z1,z4,z3,z5])) [6,322126,z0,z2,z1,z4,z3,z5] (N (Q [6,352278,z0,z2,z1,z4,z3,z5]) [6,z447,z0,z2,z1,z4,z3,z5] E)))))
set_option maxRecDepth 100000 in
def S_31 : BT := (N (N (N (N (N (Q [6,409600,z0,z2,z1,z4,z3,z5]) [6,410149,z0,z2,z1,z4,z3,z5] (Q [6,z285,z0,z2,z1,z4,z3,z5])) [6,z285,z2,z1,z4,z3,z5] (N (Q [6,z285,z2,z1,z3,z61,z5]) [6,z68,z0,z6,z1,z4,z3,z5] (Q [6,z68,z0,z14,z2,z1,z3,z5]))) [6,z68,z0,z2,z246,z1,z3,z5] (N (N (Q [6,z68,z0,z2,z1,z4,z3,z5]) [6,z68,z17,z2,z1,z4,z5] (Q [6,z68,z6,z1,z4,z3,z5])) [6,z68,z15,z2,z1,z3,z5] (N (Q [6,z68,z14,z2,z1,z3,z5]) [6,z68,z10,z2,z4,z3,z5] E))) [6,z68,z2,z246,z1,z3,z5] (N (N (N (Q [6,z68,z2,z1,z4,z79,z5]) [6,z68,z2,z1,z4,z3,z77] (Q [6,z68,z2,z1,z4,z3,z5])) [6,z68,z2,z1,z3,z5,z23] (N (Q [6,z68,z82,z1,z4,z3,z5]) [6,z448,z0,z2,z1,z4,z3,z5] (Q [6,z448,z2,z1,z4,z3,z5]))) [6,418407,z0,z2,z1,z4,z3,z5] (N (N (Q [6,z286,z0,z2,z1,z4,z3,z5]) [6,z286,z2,z1,z4,z3,z5] (Q [6,z11,z7,z2,z1,z4,z3,z5])) [6,z11,z0,z80,z2,z1,z4,z3] (N (Q [6,z11,z0,z165,z2,z1,z4,z3]) [6,z11,z0,z203,z2,z1,z4,z3] E)))) [6,z11,z0,z6,z19,z1,z4,z3] (N (N (N (N (Q [6,z11,z0,z6,z4,z3,z16,z5]) [6,z11,z0,z78,z1,z4,z3,z5] (Q [6,z11,z0,z26,z1,z4,z3,z5])) [6,z11,z0,z113,z2,z1,z4,z3] (N (Q [6,z11,z0,z14,z19,z1,z4,z3]) [6,z11,z0,z181,z2,z1,z3,z5] (Q [6,z11,z0,z35,z2,z1,z3,z5]))) [6,z11,z0,z182,z2,z1,z4,z3] (N (N (Q [6,z11,z0,z96,z2,z1,z4,z3]) [6,z11,z0,z32,z2,z1,z4,z5] (Q [6,z11,z0,z19,z2,z1,z4,z3])) [6,z11,z0,z19,z160,z1,z4,z3] (N (Q [6,z11,z0,z145,z2,z1,z4,z3]) [6,z11,z0,z36,z1,z4,z3,z5] E))) [6,z11,z0,z18,z2,z1,z4,z3] (N (N (N (Q [6,z11,z0,z18,z1,z4,z3]) [6,z11,z0,z18,z1,z4,z3,z5] (Q [6,z11,z0,z18,z1,z4,z3,z23])) [6,z11,z0,z2,z45,z1,z4,z3] (N (Q [6,z11,z0,z2,z183,z1,z4,z3]) [6,z11,z0,z2,z1,z48,z3,z5] (Q [6,z11,z0,z2,z1,z4,z114,z3]))) [6,z11,z0,z2,z1,z4,z29,z3] (N (N (Q [6,z11,z0,z2,z1,z4,z24]) [6,z11,z0,z2,z1,z4,z24,z3] (Q [6,z11,z0,z2,z1,z4,z24,z5])) [6,z11,z0,z2,z1,z4,z24,z31] (N (Q [6,z11,z0,z2,z1,z4,z63]) [6,z11,z0,z2,z1,z4,z63,z3] E)))))
set_option maxRecDepth 100000 in
def S_32 : BT := (N (N (N (N (N (Q [6,z11,z0,z2,z1,z4,z3,z243]) [6,z11,z0,z2,z1,z4,z3,z64] (Q [6,z11,z0,z2,z1,z4,z3,z111])) [6,z11,z0,z2,z1,z4,z3,z27] (N (Q [6,z11,z0,z2,z1,z4,z3,z34]) [6,z11,z0,z2,z1,z4,z3,z62] (Q [6,z11,z0,z2,z1,z4,z3,z77]))) [6,z11,z0,z2,z1,z4,z3,z61] (N (N (Q [6,z11,z0,z2,z1,z4,z3,z5]) [6,z11,z0,z2,z1,z4,z3,z185] (Q [6,z11,z0,z2,z1,z4,z3,z244])) [6,z11,z0,z2,z1,z4,z3,z128] (N (Q [6,z11,z0,z2,z1,z4,z3,z186]) [6,z11,z0,z2,z1,z4,z3,z21] E))) [6,z11,z0,z2,z1,z4,z3,z31] (N (N (N (Q [6,z11,z0,z2,z1,z4,z3,z65]) [6,z11,z0,z2,z1,z4,z3,z41] (Q [6,z11,z0,z2,z1,z4,z3,z23])) [6,z11,z0,z2,z1,z4,z3,z88] (N (Q [6,z11,z0,z2,z1,z4,z149,z5]) [6,z11,z0,z2,z1,z4,z40,z5] (Q [6,z11,z0,z2,z1,z33,z3,z5]))) [6,z11,z0,z2,z1,z150,z3,z5] (N (N (Q [6,z11,z0,z2,z1,z29,z3,z27]) [6,z11,z0,z2,z1,z3,z27] (Q [6,z11,z0,z2,z1,z3,z27,z5])) [6,z11,z0,z2,z1,z3,z8,z23] (N (Q [6,z11,z0,z2,z25,z4,z3,z5]) [6,z11,z0,z2,z101,z4,z3,z5] E)))) [6,z11,z0,z2,z132,z4,z3,z5] (N (N (N (N (Q [6,z11,z17,z2,z1,z4,z31]) [6,z11,z173,z2,z1,z4,z3,z5] (Q [6,z11,z15,z2,z1,z3,z31])) [6,z11,z105,z2,z1,z4,z3,z5] (N (Q [6,z11,z97,z2,z1,z4,z3,z5]) [6,z11,z10,z2,z4,z3,z31] (Q [6,z11,z2,z183,z1,z4,z3]))) [6,z11,z2,z1,z4,z24] (N (N (Q [6,z11,z2,z1,z4,z24,z3]) [6,z11,z2,z1,z4,z24,z5] (Q [6,z11,z2,z1,z4,z24,z31])) [6,z11,z2,z1,z4,z3,z62] (N (Q [6,z11,z2,z1,z4,z3,z186]) [6,z11,z2,z1,z4,z3,z21] E))) [6,z11,z2,z1,z4,z3,z31] (N (N (N (Q [6,z11,z2,z1,z4,z51,z31]) [6,450593,z0,z2,z1,z4,z3,z5] (Q [6,z232,z0,z2,z1,z4,z3,z5])) [6,z232,z173,z2,z1,z4,z3,z5] (N (Q [6,z232,z173,z2,z1,z4,z5]) [6,450623,z0,z2,z1,z4,z3,z5] (Q [6,450625,z0,z2,z1,z4,z3,z5]))) [6,450671,z0,z2,z1,z4,z3,z5] (N (N (Q [6,451072,z0,z2,z1,z4,z3,z5]) [6,z371,z0,z2,z1,z4,z3,z5] (Q [6,z252,z0,z2,z92,z4,z3,z5])) [6,z252,z0,z2,z1,z48,z3,z5] (N (Q [6,z252,z0,z2,z1,z4,z3,z5]) [6,451119,z0,z2,z1,z4,z3,z5] E)))))
set_option maxRecDepth 100000 in
def S_33 : BT := (N (N (N (N (N (Q [6,451143,z0,z2,z1,z4,z3,z5]) [6,451183,z0,z2,z1,z4,z3,z5] (Q [6,z179,z0,z2,z1,z4,z3,z5])) [6,z179,z0,z2,z1,z4,z3,z41] (N (Q [6,z179,z2,z1,z4,z3,z5]) [6,z179,z2,z1,z4,z3,z41] (Q [6,z449,z0,z2,z1,z4,z3,z5]))) [6,z449,z2,z1,z4,z3,z5] (N (N (Q [6,z87,z0,z18,z1,z4,z3,z5]) [6,z87,z0,z2,z1,z4,z3,z5] (Q [6,z87,z17,z2,z1,z4,z5])) [6,z87,z15,z2,z1,z4,z3,z5] (N (Q [6,z87,z15,z2,z1,z3,z5]) [6,z87,z10,z2,z4,z3,z5] E))) [6,z87,z18,z1,z4,z3,z5] (N (N (N (Q [6,z87,z2,z1,z4,z63,z5]) [6,z87,z2,z1,z4,z3,z5] (Q [6,z336,z0,z2,z1,z4,z3,z5])) [6,z336,z17,z2,z1,z4,z5] (N (Q [6,z336,z2,z1,z4,z3,z5]) [6,z7,z7,z2,z1,z4,z3,z5] (Q [6,z7,z0,z19,z2,z1,z4,z3]))) [6,z7,z0,z2,z1,z4,z29,z3] (N (N (Q [6,z7,z0,z2,z1,z4,z3,z5]) [6,z7,z0,z2,z1,z4,z3,z21] (Q [6,z7,z0,z2,z1,z4,z3,z31])) [6,z7,z0,z2,z1,z4,z3,z23] (N (Q [6,z7,z0,z2,z1,z4,z8,z5]) [6,z7,z17,z2,z1,z4,z3,z5] E)))) [6,z7,z17,z2,z1,z4,z5] (N (N (N (N (Q [6,z7,z6,z2,z1,z4,z3,z5]) [6,z7,z15,z2,z1,z4,z3,z5] (Q [6,z7,z15,z2,z1,z3,z5])) [6,z7,z14,z2,z1,z4,z3,z5] (N (Q [6,z7,z10,z2,z1,z4,z3,z5]) [6,z7,z10,z2,z4,z3,z5] (Q [6,z7,z28,z2,z1,z4,z3,z5]))) [6,z7,z28,z2,z1,z4,z5] (N (N (Q [6,z7,z19,z2,z1,z4,z3]) [6,z7,z19,z2,z1,z4,z3,z5] (Q [6,z7,z19,z2,z1,z4,z3,z12])) [6,z7,z258,z2,z1,z4,z3,z5] (N (Q [6,z7,z2,z2,z1,z4,z3,z5]) [6,z7,z2,z315,z1,z4,z3,z5] E))) [6,z7,z2,z43,z1,z4,z3,z5] (N (N (N (Q [6,z7,z2,z1,z47,z4,z3,z5]) [6,z7,z2,z1,z46,z4,z3,z5] (Q [6,z7,z2,z1,z195,z4,z3,z5])) [6,z7,z2,z1,z4,z4,z3,z5] (N (Q [6,z7,z2,z1,z4,z317,z3,z5]) [6,z7,z2,z1,z4,z44,z3,z5] (Q [6,z7,z2,z1,z4,z29,z3]))) [6,z7,z2,z1,z4,z29,z3,z5] (N (N (Q [6,z7,z2,z1,z4,z29,z3,z12]) [6,z7,z2,z1,z4,z29,z5] (Q [6,z7,z2,z1,z4,z3,z3,z5])) [6,z7,z2,z1,z4,z3,z20,z5] (N (Q [6,z7,z2,z1,z4,z3,z337,z5]) [6,z7,z2,z1,z4,z3,z37,z5] E)))))
set_option maxRecDepth 100000 in
def S_34 : BT := (N (N (N (N (N (Q [6,z7,z2,z1,z4,z3,z8,z5]) [6,z7,z2,z1,z4,z3,z51,z5] (Q [6,z7,z2,z1,z4,z3,z30,z5])) [6,z7,z2,z1,z4,z3,z38,z5] (N (Q [6,z7,z2,z1,z4,z3,z5]) [6,z7,z2,z1,z4,z3,z5,z5] (Q [6,z7,z2,z1,z4,z3,z5,z21]))) [6,z7,z2,z1,z4,z3,z5,z31] (N (N (Q [6,z7,z2,z1,z4,z3,z5,z42]) [6,z7,z2,z1,z4,z3,z5,z23] (Q [6,z7,z2,z1,z4,z3,z5,z12])) [6,z7,z2,z1,z4,z3,z5,z217] (N (Q [6,z7,z2,z1,z4,z3,z5,z177]) [6,z7,z2,z1,z4,z3,z5,z196] E))) [6,z7,z2,z1,z4,z3,z21] (N (N (N (Q [6,z7,z2,z1,z4,z3,z21,z12]) [6,z7,z2,z1,z4,z3,z31] (Q [6,z7,z2,z1,z4,z3,z31,z12])) [6,z7,z2,z1,z4,z3,z23] (N (Q [6,z7,z2,z1,z4,z3,z23,z12]) [6,z7,z2,z1,z4,z8,z5] (Q [6,z7,z2,z1,z4,z8,z5,z12]))) [6,z7,z2,z1,z4,z51,z5] (N (N (Q [6,z7,z2,z1,z4,z30,z5]) [6,z116,z0,z2,z1,z4,z3,z5] (Q [6,z116,z2,z1,z4,z3,z37,z5])) [6,z116,z2,z1,z4,z3,z5] (N (Q [6,z116,z2,z1,z4,z3,z5,z42]) [6,z116,z2,z1,z4,z3,z5,z12] E)))) [6,z116,z2,z1,z4,z3,z5,z177] (N (N (N (N (Q [6,z151,z0,z2,z1,z4,z3,z5]) [6,z151,z2,z1,z4,z3,z8,z5] (Q [6,z151,z2,z1,z4,z3,z5])) [6,z151,z2,z1,z4,z3,z5,z23] (N (Q [6,z151,z2,z1,z4,z3,z5,z12]) [6,z151,z2,z1,z4,z3,z5,z196] (Q [6,z0,z0,z6,z4,z3,z16,z5]))) [6,z0,z0,z26,z1,z4,z3,z5] (N (N (Q [6,z0,z0,z35,z2,z1,z3,z5]) [6,z0,z0,z32,z2,z1,z4,z5] (Q [6,z0,z0,z36,z1,z4,z3,z5])) [6,z0,z0,z18,z1,z4,z3,z5] (N (Q [6,z0,z0,z2,z45,z1,z4,z3]) [6,z0,z0,z2,z1,z48,z3,z5] E))) [6,z0,z0,z2,z1,z4,z24,z5] (N (N (N (Q [6,z0,z0,z2,z1,z4,z3,z34]) [6,z0,z0,z2,z1,z4,z3,z5] (Q [6,z0,z0,z2,z1,z4,z3,z21])) [6,z0,z0,z2,z1,z4,z3,z41] (N (Q [6,z0,z0,z2,z1,z4,z40,z5]) [6,z0,z0,z2,z1,z33,z3,z5] (Q [6,z0,z0,z2,z1,z3,z27,z5]))) [6,z0,z0,z2,z25,z4,z3,z5] (N (N (Q [6,z0,z210,z2,z1,z4,z3,z5]) [6,z0,z139,z2,z1,z4,z3,z5] (Q [6,z0,453487,z2,z1,z4,z3,z5])) [6,z0,z112,z2,z1,z4,z3,z5] (N (Q [6,z0,457727,z2,z1,z4,z3,z5]) [6,z0,458623,z2,z1,z4,z3,z5] E)))))
set_option maxRecDepth 100000 in
def S_35 : BT := (N (N (N (N (N (Q [6,z0,z80,z2,z1,z4,z3,z5]) [6,z0,z80,z2,z1,z4,z3,z12] (Q [6,z0,z450,z2,z1,z4,z3,z5])) [6,z0,z450,z2,z1,z4,z5] (N (Q [6,z0,z100,z165,z2,z1,z4,z3]) [6,z0,z100,z19,z2,z1,z4,z3] (Q [6,z0,z100,z2,z1,z4,z29,z3]))) [6,z0,z100,z2,z1,z4,z3,z5] (N (N (Q [6,z0,z100,z2,z1,z4,z3,z185]) [6,z0,z100,z2,z1,z4,z3,z31] (Q [6,z0,z100,z2,z1,z4,z3,z23])) [6,z0,z100,z2,z1,z4,z185] (N (Q [6,z0,516103,z2,z1,z4,z3,z5]) [6,z0,z451,z2,z1,z4,z3,z5] E))) [6,z0,z451,z2,z1,z4,z5] (N (N (N (Q [6,z0,516149,z2,z1,z4,z3,z5]) [6,z0,z452,z2,z1,z4,z3,z5] (Q [6,z0,z452,z2,z1,z4,z5])) [6,z0,z17,z6,z4,z3,z16,z5] (N (Q [6,z0,z17,z6,z4,z16,z5]) [6,z0,z17,z189,z1,z4,z3,z5] (Q [6,z0,z17,z189,z1,z4,z5]))) [6,z0,z17,z26,z1,z4,z3,z5] (N (N (Q [6,z0,z17,z26,z1,z4,z5]) [6,z0,z17,z15,z10,z2,z5] (Q [6,z0,z17,z15,z2,z1,z5])) [6,z0,z17,z71,z1,z4,z5] (N (Q [6,z0,z17,z338,z1,z4,z5]) [6,z0,z17,z228,z2,z1,z3,z5] E)))) [6,z0,z17,z228,z2,z1,z5] (N (N (N (N (Q [6,z0,z17,z35,z2,z1,z3,z5]) [6,z0,z17,z35,z2,z1,z5] (Q [6,z0,z17,z10,z2,z4,z5])) [6,z0,z17,z10,z82,z4,z5] (N (Q [6,z0,z17,z32,z2,z1,z4,z5]) [6,z0,z17,z58,z1,z4,z3,z5] (Q [6,z0,z17,z58,z1,z4,z5]))) [6,z0,z17,z19,z1,z4,z42] (N (N (Q [6,z0,z17,z36,z1,z4,z3,z5]) [6,z0,z17,z36,z1,z4,z5] (Q [6,z0,z17,z18,z1,z4,z3,z5])) [6,z0,z17,z18,z1,z4,z5] (N (Q [6,z0,z17,z2,z45,z1,z4]) [6,z0,z17,z2,z45,z1,z4,z3] E))) [6,z0,z17,z2,z1,z48,z3,z5] (N (N (N (Q [6,z0,z17,z2,z1,z48,z5]) [6,z0,z17,z2,z1,z103,z5] (Q [6,z0,z17,z2,z1,z4,z24,z5])) [6,z0,z17,z2,z1,z4,z3,z34] (N (Q [6,z0,z17,z2,z1,z4,z3,z5]) [6,z0,z17,z2,z1,z4,z3,z21] (Q [6,z0,z17,z2,z1,z4,z3,z41]))) [6,z0,z17,z2,z1,z4,z40,z5] (N (N (Q [6,z0,z17,z2,z1,z4,z34]) [6,z0,z17,z2,z1,z4,z77] (Q [6,z0,z17,z2,z1,z4,z5])) [6,z0,z17,z2,z1,z4,z21] (N (Q [6,z0,z17,z2,z1,z4,z65]) [6,z0,z17,z2,z1,z4,z41] E)))))
set_option maxRecDepth 100000 in
def S_36 : BT := (N (N (N (N (N (Q [6,z0,z17,z2,z1,z33,z5]) [6,z0,z17,z2,z1,z3,z27,z5] (Q [6,z0,z17,z2,z1,z27,z5])) [6,z0,z17,z2,z1,z61,z5] (N (Q [6,z0,z17,z2,z25,z4,z3,z5]) [6,z0,z17,z2,z25,z4,z5] (Q [6,z0,z17,z2,z4,z131,z5]))) [6,z0,z17,z2,z4,z86,z5] (N (N (Q [6,z0,z17,z2,z4,z70,z5]) [6,z0,z453,z2,z1,z4,z3,z5] (Q [6,z0,z453,z2,z1,z4,z5])) [6,z0,z454,z2,z1,z4,z3,z5] (N (Q [6,z0,z454,z2,z1,z4,z5]) [6,z0,516671,z2,z1,z4,z3,z5] E))) [6,z0,516991,z2,z1,z4,z3,z5] (N (N (N (Q [6,z0,518719,z2,z1,z4,z3,z5]) [6,z0,518767,z2,z1,z4,z3,z5] (Q [6,z0,z173,z2,z1,z4,z3,z5])) [6,z0,z287,z2,z1,z4,z24,z5] (N (Q [6,z0,z287,z2,z1,z4,z3,z5]) [6,z0,z287,z2,z1,z4,z5] (Q [6,z0,z165,z2,z1,z4,z3,z5]))) [6,z0,z165,z2,z1,z4,z3,z12] (N (N (Q [6,z0,z165,z2,z1,z3,z27,z5]) [6,z0,524288,z2,z1,z4,z3,z5] (Q [6,z0,524416,z2,z1,z4,z3,z5])) [6,z0,z91,z2,z1,z47,z4,z5] (N (Q [6,z0,z91,z2,z1,z4,z3,z5]) [6,z0,z91,z2,z1,z4,z192,z5] E)))) [6,z0,z91,z2,z1,z4,z5,z12] (N (N (N (N (Q [6,z0,z91,z2,z1,z3,z8,z5]) [6,z0,z91,z2,z1,z192,z5] (Q [6,z0,z91,z2,z119,z4,z3,z5])) [6,z0,z108,z15,z2,z1,z4,z5] (N (Q [6,z0,z108,z15,z2,z1,z5]) [6,z0,z108,z105,z2,z1,z4,z5] (Q [6,z0,z108,z2,z1,z4,z3,z5]))) [6,z0,z108,z2,z1,z4,z5] (N (N (Q [6,z0,z233,z6,z4,z3,z16,z5]) [6,z0,z233,z2,z1,z4,z3,z5] (Q [6,z0,z376,z2,z1,z4,z3,z5])) [6,z0,z339,z26,z1,z4,z3,z5] (N (Q [6,z0,z339,z2,z81,z1,z4,z5]) [6,z0,z339,z2,z1,z4,z3,z5] E))) [6,z0,z109,z6,z2,z1,z4,z5] (N (N (N (Q [6,z0,z109,z97,z2,z1,z4,z5]) [6,z0,z109,z2,z1,z4,z3,z5] (Q [6,z0,z109,z2,z1,z4,z5])) [6,z0,z245,z238,z2,z1,z4,z5] (N (Q [6,z0,z245,z2,z1,z46,z4,z5]) [6,z0,z245,z2,z1,z4,z3,z5] (Q [6,z0,z245,z2,z1,z4,z5]))) [6,z0,589824,z2,z1,z4,z3,z5] (N (N (Q [6,z0,z276,z71,z1,z4,z3,z5]) [6,z0,z276,z2,z1,z4,z3,z5] (Q [6,z0,z276,z2,z1,z3,z8,z5])) [6,z0,589968,z2,z1,z4,z3,z5] (N (Q [6,z0,590017,z2,z1,z4,z3,z5]) [6,z0,594064,z2,z1,z4,z3,z5] E)))))
set_option maxRecDepth 100000 in
def S_37 : BT := (N (N (N (N (N (Q [6,z0,598015,z2,z1,z4,z3,z5]) [6,z0,614592,z2,z1,z4,z3,z5] (Q [6,z0,659617,z2,z1,z4,z3,z5])) [6,z0,z456,z2,z1,z4,z3,z5] (N (Q [6,z0,z456,z1,z4,z3,z5]) [6,z0,z310,z2,z1,z4,z3,z5] (Q [6,z0,z310,z2,z1,z3,z5]))) [6,z0,z203,z6,z4,z3,z16,z5] (N (N (Q [6,z0,z203,z2,z1,z4,z3,z5]) [6,z0,z203,z2,z1,z4,z3,z12] (Q [6,z0,720929,z2,z1,z4,z3,z5])) [6,z0,721025,z2,z1,z4,z3,z5] (N (Q [6,z0,z318,z18,z1,z4,z3,z5]) [6,z0,z318,z2,z1,z4,z3,z5] E))) [6,z0,725120,z2,z1,z4,z3,z5] (N (N (N (Q [6,z0,z6,z6,z4,z3,z16,z5]) [6,z0,z6,z153,z1,z4,z3,z5] (Q [6,z0,z6,z26,z1,z4,z3,z5])) [6,z0,z6,z15,z4,z3,z16,z5] (N (Q [6,z0,z6,z15,z3,z16,z5]) [6,z0,z6,z99,z2,z1,z4,z3] (Q [6,z0,z6,z97,z4,z3,z16,z5]))) [6,z0,z6,z14,z2,z3,z53,z5] (N (N (Q [6,z0,z6,z14,z1,z3,z38,z5]) [6,z0,z6,z14,z4,z3,z16,z5] (Q [6,z0,z6,z239,z1,z4,z3,z5])) [6,z0,z6,z71,z1,z4,z3,z5] (N (Q [6,z0,z6,z35,z2,z1,z3,z5]) [6,z0,z6,z10,z4,z3,z16,z5] E)))) [6,z0,z6,z28,z4,z3,z16,z5] (N (N (N (N (Q [6,z0,z6,z32,z2,z1,z4,z5]) [6,z0,z6,z58,z1,z4,z3,z5] (Q [6,z0,z6,z19,z75,z4,z3,z5])) [6,z0,z6,z19,z1,z4,z3,z5] (N (Q [6,z0,z6,z19,z1,z4,z3,z12]) [6,z0,z6,z19,z4,z3,z49,z5] (Q [6,z0,z6,z19,z4,z3,z86,z5]))) [6,z0,z6,z19,z4,z3,z16,z5] (N (N (Q [6,z0,z6,z19,z4,z3,z53,z5]) [6,z0,z6,z145,z1,z4,z3,z5] (Q [6,z0,z6,z36,z1,z4,z3,z5])) [6,z0,z6,z18,z1,z4,z3,z5] (N (Q [6,z0,z6,z258,z1,z4,z3,z5]) [6,z0,z6,z2,z226,z4,z3,z5] E))) [6,z0,z6,z2,z45,z1,z4,z3] (N (N (N (Q [6,z0,z6,z2,z1,z121,z3,z5]) [6,z0,z6,z2,z1,z48,z3,z5] (Q [6,z0,z6,z2,z1,z4,z24,z5])) [6,z0,z6,z2,z1,z4,z3,z34] (N (Q [6,z0,z6,z2,z1,z4,z3,z5]) [6,z0,z6,z2,z1,z4,z3,z21] (Q [6,z0,z6,z2,z1,z4,z3,z89]))) [6,z0,z6,z2,z1,z4,z3,z41] (N (N (Q [6,z0,z6,z2,z1,z4,z152,z5]) [6,z0,z6,z2,z1,z4,z40,z5] (Q [6,z0,z6,z2,z1,z33,z3,z5])) [6,z0,z6,z2,z1,z3,z27,z5] (N (Q [6,z0,z6,z2,z25,z4,z3,z5]) [6,z0,z6,z2,z249,z4,z3,z5] E)))))
set_option maxRecDepth 100000 in
def S_38 : BT := (N (N (N (N (N (Q [6,z0,z6,z2,z180,z4,z3,z5]) [6,z0,z6,z2,z4,z328,z3,z5] (Q [6,z0,z6,z2,z4,z3,z321,z5])) [6,z0,z6,z2,z4,z3,z457,z5] (N (Q [6,z0,z6,z2,z4,z3,z131,z5]) [6,z0,z6,z2,z4,z3,z322,z5] (Q [6,z0,z6,z2,z4,z3,z292,z5]))) [6,z0,z6,z2,z4,z3,z458,z5] (N (N (Q [6,z0,z6,z2,z4,z3,z459,z5]) [6,z0,z6,z2,z4,z3,z49,z5] (Q [6,z0,z6,z2,z4,z3,z64,z5])) [6,z0,z6,z2,z4,z3,z227,z5] (N (Q [6,z0,z6,z2,z4,z3,z86,z5]) [6,z0,z6,z2,z4,z3,z16,z5] E))) [6,z0,z6,z2,z4,z3,z129,z5] (N (N (N (Q [6,z0,z6,z2,z4,z3,z104]) [6,z0,z6,z2,z4,z3,z104,z5] (Q [6,z0,z6,z2,z4,z3,z70,z5])) [6,z0,z6,z2,z4,z3,z230,z5] (N (Q [6,z0,z6,z2,z4,z3,z53,z5]) [6,z0,z6,z2,z4,z3,z340,z5] (Q [6,z0,z6,z2,z4,z3,z85,z5]))) [6,z0,z6,z2,z3,z230,z5] (N (N (Q [6,z0,z6,z226,z4,z3,z5]) [6,z0,z6,z43,z4,z3,z16,z5] (Q [6,z0,z6,z47,z4,z3,z16,z5])) [6,z0,z6,z107,z4,z3,z16,z5] (N (Q [6,z0,z6,z46,z4,z3,z16,z5]) [6,z0,z6,z4,z4,z3,z16,z5] E)))) [6,z0,z6,z4,z242,z3,z16,z5] (N (N (N (N (Q [6,z0,z6,z4,z44,z3,z16,z5]) [6,z0,z6,z4,z29,z3,z16,z5] (Q [6,z0,z6,z4,z79,z3,z16,z5])) [6,z0,z6,z4,z79,z16,z5] (N (Q [6,z0,z6,z4,z3,z3,z16,z5]) [6,z0,z6,z4,z3,z20,z16,z5] (Q [6,z0,z6,z4,z3,z277,z16,z5]))) [6,z0,z6,z4,z3,z37,z49,z5] (N (N (Q [6,z0,z6,z4,z3,z37,z16,z5]) [6,z0,z6,z4,z3,z37,z129,z5] (Q [6,z0,z6,z4,z3,z37,z53,z5])) [6,z0,z6,z4,z3,z64,z16,z5] (N (Q [6,z0,z6,z4,z3,z64,z5]) [6,z0,z6,z4,z3,z227,z5] E))) [6,z0,z6,z4,z3,z16,z16,z5] (N (N (N (Q [6,z0,z6,z4,z3,z16,z129,z5]) [6,z0,z6,z4,z3,z16,z8,z5] (Q [6,z0,z6,z4,z3,z16,z30,z5])) [6,z0,z6,z4,z3,z16,z253,z5] (N (Q [6,z0,z6,z4,z3,z16,z38,z5]) [6,z0,z6,z4,z3,z16,z85,z5] (Q [6,z0,z6,z4,z3,z16,z5]))) [6,z0,z6,z4,z3,z16,z5,z5] (N (N (Q [6,z0,z6,z4,z3,z16,z5,z31]) [6,z0,z6,z4,z3,z16,z5,z126] (Q [6,z0,z6,z4,z3,z16,z5,z42])) [6,z0,z6,z4,z3,z16,z5,z23] (N (Q [6,z0,z6,z4,z3,z16,z5,z218]) [6,z0,z6,z4,z3,z16,z5,z12] E)))))
set_option maxRecDepth 100000 in
def S_39 : BT := (N (N (N (N (N (Q [6,z0,z6,z4,z3,z129,z5]) [6,z0,z6,z4,z3,z38,z53,z5] (Q [6,z0,z6,z4,z3,z38,z85,z5])) [6,z0,z6,z4,z3,z85,z5] (N (Q [6,z0,z290,z2,z1,z4,z3,z5]) [6,z0,z290,z2,z25,z4,z3,z5] (Q [6,z0,725685,z2,z1,z4,z3,z5]))) [6,z0,725941,z2,z1,z4,z3,z5] (N (N (Q [6,z0,z399,z2,z1,z4,z3,z5]) [6,z0,729087,z2,z1,z4,z3,z5] (Q [6,z0,z341,z26,z1,z4,z3,z5])) [6,z0,z341,z2,z1,z59,z4,z3] (N (Q [6,z0,z341,z2,z1,z4,z3,z5]) [6,z0,z153,z14,z1,z4,z3,z5] E))) [6,z0,z153,z2,z1,z4,z3,z5] (N (N (N (Q [6,z0,z153,z2,z1,z3,z8,z5]) [6,z0,z153,z2,z101,z4,z3,z5] (Q [6,z0,z153,z214,z1,z4,z3,z5])) [6,z0,z153,z214,z1,z3,z5] (N (Q [6,z0,737461,z2,z1,z4,z3,z5]) [6,z0,737473,z2,z1,z4,z3,z5] (Q [6,z0,737829,z2,z1,z4,z3,z5]))) [6,z0,737957,z2,z1,z4,z3,z5] (N (N (Q [6,z0,z78,z15,z1,z4,z3,z5]) [6,z0,z78,z15,z1,z3,z5] (Q [6,z0,z78,z2,z1,z4,z3,z5])) [6,z0,z78,z1,z273,z4,z3,z5] (N (Q [6,z0,z78,z1,z209,z4,z3,z5]) [6,z0,z78,z1,z4,z3,z5] E)))) [6,z0,z189,z2,z1,z4,z3,z5] (N (N (N (N (Q [6,z0,z189,z1,z460,z4,z3,z5]) [6,z0,z189,z1,z4,z3,z5] (Q [6,z0,z26,z26,z1,z4,z3,z5])) [6,z0,z26,z15,z1,z4,z3,z5] (N (Q [6,z0,z26,z15,z1,z3,z5]) [6,z0,z26,z97,z1,z4,z3,z5] (Q [6,z0,z26,z219,z1,z4,z3,z5]))) [6,z0,z26,z14,z1,z4,z3,z5] (N (N (Q [6,z0,z26,z10,z1,z4,z3,z5]) [6,z0,z26,z10,z4,z3,z5] (Q [6,z0,z26,z28,z1,z4,z3,z5])) [6,z0,z26,z19,z1,z4,z3,z5] (N (Q [6,z0,z26,z2,z130,z1,z3,z5]) [6,z0,z26,z2,z81,z1,z4,z5] E))) [6,z0,z26,z2,z1,z59,z4,z3] (N (N (N (Q [6,z0,z26,z2,z1,z4,z3,z5]) [6,z0,z26,z2,z4,z3,z49,z5] (Q [6,z0,z26,z43,z1,z4,z3,z5])) [6,z0,z26,z246,z1,z4,z3,z5] (N (Q [6,z0,z26,z130,z1,z56,z3,z5]) [6,z0,z26,z130,z1,z4,z3,z5] (Q [6,z0,z26,z130,z1,z3,z5]))) [6,z0,z26,z82,z1,z4,z3,z5] (N (N (Q [6,z0,z26,z161,z1,z4,z3,z5]) [6,z0,z26,z81,z1,z56,z4,z5] (Q [6,z0,z26,z81,z1,z4,z3,z5])) [6,z0,z26,z81,z1,z4,z5] (N (Q [6,z0,z26,z75,z1,z4,z3,z5]) [6,z0,z26,z1,z1,z4,z3,z5] E)))))
set_option maxRecDepth 100000 in
def S_40 : BT := (N (N (N (N (N (Q [6,z0,z26,z1,z59,z56,z4,z3]) [6,z0,z26,z1,z59,z4,z3] (Q [6,z0,z26,z1,z59,z4,z3,z5])) [6,z0,z26,z1,z56,z4,z3,z5] (N (Q [6,z0,z26,z1,z47,z4,z3,z5]) [6,z0,z26,z1,z46,z4,z3,z5] (Q [6,z0,z26,z1,z4,z4,z3,z5]))) [6,z0,z26,z1,z4,3452234,z3,z5] (N (N (Q [6,z0,z26,z1,z4,z44,z3,z5]) [6,z0,z26,z1,z4,z29,z3,z5] (Q [6,z0,z26,z1,z4,z3,z3,z5])) [6,z0,z26,z1,z4,z3,z20,z5] (N (Q [6,z0,z26,z1,z4,z3,z37,z5]) [6,z0,z26,z1,z4,z3,z49,z5] E))) [6,z0,z26,z1,z4,z3,z16,z5] (N (N (N (Q [6,z0,z26,z1,z4,z3,z8,z5]) [6,z0,z26,z1,z4,z3,z30,z5] (Q [6,z0,z26,z1,z4,z3,z38,z5])) [6,z0,z26,z1,z4,z3,z53,z5] (N (Q [6,z0,z26,z1,z4,z3,z5]) [6,z0,z26,z1,z4,z3,z5,z5] (Q [6,z0,z26,z1,z4,z3,z5,z31]))) [6,z0,z26,z1,z4,z3,z5,z461] (N (N (Q [6,z0,z26,z1,z4,z3,z5,z42]) [6,z0,z26,z1,z4,z3,z5,z52] (Q [6,z0,z26,z1,z4,z3,z5,z342])) [6,z0,z26,z1,z4,z3,z5,z23] (N (Q [6,z0,z26,z1,z4,z3,z5,z12]) [6,z0,z26,z1,z4,z3,z5,z66] E)))) [6,z0,z26,z56,z4,z3,z49,z5] (N (N (N (N (Q [6,z0,z26,z4,z3,z49,z5]) [6,z0,z188,z238,z1,z4,z3,z5] (Q [6,z0,z188,z2,z1,z4,z3,z5])) [6,z0,z188,z1,z46,z4,z3,z5] (N (Q [6,z0,z188,z1,z4,z3,z5]) [6,z0,z377,z2,z1,z4,z3,z5] (Q [6,z0,z113,z2,z1,z46,z4,z3]))) [6,z0,z113,z2,z1,z4,z3,z5] (N (N (Q [6,z0,z113,z2,z1,z4,z3,z220]) [6,z0,z113,z2,z1,z4,z3,z42] (Q [6,z0,z113,z2,z1,z4,z3,z12])) [6,z0,z113,z2,z1,z3,z220] (N (Q [6,z0,778305,z2,z1,z4,z3,z5]) [6,z0,z343,z2,z1,z4,z3,z5] E))) [6,z0,z343,z2,z1,z33,z3,z5] (N (N (N (Q [6,z0,z343,z2,z1,z3,z5]) [6,z0,778432,z2,z1,z4,z3,z5] (Q [6,z0,z15,z99,z2,z1,z4,z3])) [6,z0,z15,z99,z2,z1,z3] (N (Q [6,z0,z15,z14,z1,z3,z38,z5]) [6,z0,z15,z71,z1,z4,z3,z5] (Q [6,z0,z15,z71,z1,z3,z5]))) [6,z0,z15,z35,z2,z1,z3,z5] (N (N (Q [6,z0,z15,z10,z2,z3,z5]) [6,z0,z15,z10,z82,z3,z5] (Q [6,z0,z15,z28,z1,z37,z5])) [6,z0,z15,z32,z2,z1,z4,z5] (N (Q [6,z0,z15,z32,z2,z1,z5]) [6,z0,z15,z58,z1,z3,z5] E)))))
set_option maxRecDepth 100000 in
def S_41 : BT := (N (N (N (N (N (Q [6,z0,z15,z36,z1,z4,z3,z5]) [6,z0,z15,z36,z1,z3,z5] (Q [6,z0,z15,z18,z1,z4,z3,z5])) [6,z0,z15,z18,z1,z3,z5] (N (Q [6,z0,z15,z2,z45,z1,z4,z3]) [6,z0,z15,z2,z45,z1,z3] (Q [6,z0,z15,z2,z1,z47,z8,z5]))) [6,z0,z15,z2,z1,z48,z3,z5] (N (N (Q [6,z0,z15,z2,z1,z4,z24,z5]) [6,z0,z15,z2,z1,z4,z3,z34] (Q [6,z0,z15,z2,z1,z4,z3,z5])) [6,z0,z15,z2,z1,z4,z3,z21] (N (Q [6,z0,z15,z2,z1,z4,z3,z41]) [6,z0,z15,z2,z1,z4,z40,z5] E))) [6,z0,z15,z2,z1,z33,z3,z5] (N (N (N (Q [6,z0,z15,z2,z1,z24,z5]) [6,z0,z15,z2,z1,z63,z5] (Q [6,z0,z15,z2,z1,z79,z5])) [6,z0,z15,z2,z1,z3,z27,z5] (N (Q [6,z0,z15,z2,z1,z3,z118,z5]) [6,z0,z15,z2,z1,z3,z8,z5] (Q [6,z0,z15,z2,z1,z3,z34]))) [6,z0,z15,z2,z1,z3,z77] (N (N (Q [6,z0,z15,z2,z1,z3,z5]) [6,z0,z15,z2,z1,z3,z21] (Q [6,z0,z15,z2,z1,z3,z65])) [6,z0,z15,z2,z1,z3,z41] (N (Q [6,z0,z15,z2,z1,z295,z5]) [6,z0,z15,z2,z1,z192,z8,z5] E)))) [6,z0,z15,z2,z1,z40,z5] (N (N (N (N (Q [6,z0,z15,z2,z1,z8,z5,z12]) [6,z0,z15,z2,z1,z51,z5] (Q [6,z0,z15,z2,z119,z4,z3,z5])) [6,z0,z15,z2,z119,z3,z5] (N (Q [6,z0,z15,z2,z25,z4,z3,z5]) [6,z0,z15,z2,z25,z3,z5] (Q [6,z0,z15,z2,z101,z4,z3,z5]))) [6,z0,z15,z2,z101,z3,z5] (N (N (Q [6,z0,z15,z2,z3,z131,z5]) [6,z0,z15,z2,z3,z86,z5] (Q [6,z0,z15,z2,z3,z70,z5])) [6,z0,z462,z2,z1,z4,z3,z5] (N (Q [6,z0,z462,z2,z1,z3,z5]) [6,z0,778495,z2,z1,z4,z3,z5] E))) [6,z0,778981,z2,z1,z4,z3,z5] (N (N (N (Q [6,z0,z344,z2,z1,z54,z3,z5]) [6,z0,z344,z2,z1,z4,z3,z5] (Q [6,z0,z344,z2,z1,z3,z5])) [6,z0,z263,z2,z1,z4,z3,z5] (N (Q [6,z0,z263,z2,z1,z3,z5]) [6,z0,z404,z2,z1,z4,z3,z5] (Q [6,z0,783825,z2,z1,z4,z3,z5]))) [6,z0,z238,z2,z1,z4,z3,z5] (N (N (Q [6,z0,z238,z2,z1,z4,z40,z5]) [6,z0,z238,z2,z4,z3,z70,z5] (Q [6,z0,z123,z2,z1,z4,z3,z5])) [6,z0,z124,z2,z1,z4,z3,z5] (N (Q [6,z0,989887,z2,z1,z4,z3,z5]) [6,z0,z99,z235,z2,z1,z4,z3] E)))))
set_option maxRecDepth 100000 in
def S_42 : BT := (N (N (N (N (N (Q [6,z0,z99,z97,z2,z1,z4,z3]) [6,z0,z99,z2,z1,z47,z4,z3] (Q [6,z0,z99,z2,z1,z4,z3])) [6,z0,z99,z2,z1,z4,z3,z5] (N (Q [6,z0,1040575,z2,z1,z4,z3,z5]) [6,z0,1040577,z2,z1,z4,z3,z5] (Q [6,z0,1040579,z2,z1,z4,z3,z5]))) [6,z0,1040583,z2,z1,z4,z3,z5] (N (N (Q [6,z0,z235,z2,z1,z4,z3,z5]) [6,z0,z235,z2,z1,z4,z3,z41] (Q [6,z0,z235,z2,z1,z3,z8,z5])) [6,z0,z370,z2,z1,z4,z3,z5] (N (Q [6,z0,z105,z2,z1,z4,z3,z5]) [6,z0,z105,z2,z1,z3,z8,z5] E))) [6,z0,1043199,z2,z1,z4,z3,z5] (N (N (N (Q [6,z0,z308,z2,z1,z4,z3,z5]) [6,z0,1044671,z2,z1,z4,z3,z5] (Q [6,z0,z97,z2,z1,z4,z3,z5])) [6,z0,z97,z2,z4,z3,z49,z5] (N (Q [6,z0,1048575,z2,z1,z4,z3,z5]) [6,z0,z259,z2,z1,z4,z3,z5] (Q [6,z0,z259,z2,z1,z4,z40,z5]))) [6,z0,z219,z2,z130,z1,z3,z5] (N (N (Q [6,z0,z219,z2,z81,z1,z4,z5]) [6,z0,z219,z2,z1,z59,z4,z3] (Q [6,z0,z219,z2,z1,z4,z3,z5])) [6,z0,z219,z2,z1,z4,z3,z265] (N (Q [6,z0,1049124,z2,z1,z4,z3,z5]) [6,z0,1049344,z2,z1,z4,z3,z5] E)))) [6,z0,1049348,z2,z1,z4,z3,z5] (N (N (N (N (Q [6,z0,z178,z2,z161,z1,z4,z5]) [6,z0,z178,z2,z1,z4,z3,z5] (Q [6,z0,z178,z2,z1,z4,z3,z229])) [6,z0,z178,z2,z1,z4,z208,z5] (N (Q [6,z0,z178,z2,z1,z33,z3,z5]) [6,z0,z178,z2,z4,z208,z5] (Q [6,z0,z178,z272,z1,z4,z3,z5]))) [6,z0,1049414,z2,z1,z4,z3,z5] (N (N (Q [6,z0,1051456,z2,z1,z4,z3,z5]) [6,z0,z345,z36,z1,z4,z3,z5] (Q [6,z0,z345,z2,z1,z54,z3,z5])) [6,z0,z345,z2,z1,z4,z3,z5] (N (Q [6,z0,1052944,z2,z1,z4,z3,z5]) [6,z0,z197,z2,z1,z4,z3,z5] E))) [6,z0,z197,z2,z1,z4,z3,z158] (N (N (N (Q [6,z0,z197,z2,z1,z4,z3,z41]) [6,z0,z197,z2,z1,z3,z118,z5] (Q [6,z0,z197,z2,z1,z3,z8,z5])) [6,z0,1053476,z2,z1,z4,z3,z5] (N (Q [6,z0,1053488,z2,z1,z4,z3,z5]) [6,z0,z14,z221,z2,z1,z3,z5] (Q [6,z0,z14,z35,z2,z1,z3,z5]))) [6,z0,z14,z28,z1,z3,z38,z5] (N (N (Q [6,z0,z14,z32,z2,z1,z4,z5]) [6,z0,z14,z58,z1,z4,z3,z5] (Q [6,z0,z14,z19,z1,z46,z3,z5])) [6,z0,z14,z19,z1,z4,z3,z5] (N (Q [6,z0,z14,z19,z1,z4,z3,z12]) [6,z0,z14,z19,z1,z3,z8,z5] E)))))
set_option maxRecDepth 100000 in
def S_43 : BT := (N (N (N (N (N (Q [6,z0,z14,z19,z1,z3,z38,z5]) [6,z0,z14,z19,z1,z3,z53,z5] (Q [6,z0,z14,z145,z1,z4,z3,z5])) [6,z0,z14,z36,z1,z4,z3,z5] (N (Q [6,z0,z14,z18,z1,z4,z3,z5]) [6,z0,z14,z258,z1,z4,z3,z5] (Q [6,z0,z14,z2,z154,z1,z3,z5]))) [6,z0,z14,z2,z45,z1,z4,z3] (N (N (Q [6,z0,z14,z2,2362378,z1,z3,z5]) [6,z0,z14,z2,z130,z1,z3,z5] (Q [6,z0,z14,z2,z81,z1,z4,z5])) [6,z0,z14,z2,z304,z4,z3,z5] (N (Q [6,z0,z14,z2,z92,z4,z3,z5]) [6,z0,z14,z2,z60,z4,z3,z5] E))) [6,z0,z14,z2,z1,z180,z3,z5] (N (N (N (Q [6,z0,z14,z2,z1,z59,z4,z3]) [6,z0,z14,z2,z1,z46,z3,z5] (Q [6,z0,z14,z2,z1,z46,z40,z5])) [6,z0,z14,z2,z1,z278,z3,z5] (N (Q [6,z0,z14,z2,z1,z48,z3,z5]) [6,z0,z14,z2,z1,z54,z3,z5] (Q [6,z0,z14,z2,z1,z195,z3,z5]))) [6,z0,z14,z2,z1,z103,z3,z5] (N (N (Q [6,z0,z14,z2,z1,z4,z24,z5]) [6,z0,z14,z2,z1,z4,z3,z34] (Q [6,z0,z14,z2,z1,z4,z3,z5])) [6,z0,z14,z2,z1,z4,z3,z21] (N (Q [6,z0,z14,z2,z1,z4,z3,z89]) [6,z0,z14,z2,z1,z4,z3,z158] E)))) [6,z0,z14,z2,z1,z4,z3,z73] (N (N (N (N (Q [6,z0,z14,z2,z1,z4,z3,z41]) [6,z0,z14,z2,z1,z4,z152,z5] (Q [6,z0,z14,z2,z1,z4,z40,z5])) [6,z0,z14,z2,z1,z33,z3,z5] (N (Q [6,z0,z14,z2,z1,z114,z3,z5]) [6,z0,z14,z2,z1,z168,z3,z5] (Q [6,z0,z14,z2,z1,z328,z3,z5]))) [6,z0,z14,z2,z1,z3,z111,z5] (N (N (Q [6,z0,z14,z2,z1,z3,z27,z5]) [6,z0,z14,z2,z1,z3,z118,z5] (Q [6,z0,z14,z2,z1,z3,z40,z5])) [6,z0,z14,z2,z1,z3,z204,z5] (N (Q [6,z0,z14,z2,z1,z3,z8,z5]) [6,z0,z14,z2,z1,z3,z222,z5] E))) [6,z0,z14,z2,z1,z3,z253,z5] (N (N (N (Q [6,z0,z14,z2,z1,z3,z77,z5]) [6,z0,z14,z2,z1,z3,z198,z5] (Q [6,z0,z14,z2,z1,z3,z61,z5])) [6,z0,z14,z2,z1,z3,z38,z5] (N (Q [6,z0,z14,z2,z1,z3,z199,z5]) [6,z0,z14,z2,z1,z3,z104] (Q [6,z0,z14,z2,z1,z3,z104,z5]))) [6,z0,z14,z2,z1,z3,z70,z5] (N (N (Q [6,z0,z14,z2,z1,z3,z230,z5]) [6,z0,z14,z2,z1,z3,z53,z5] (Q [6,z0,z14,z2,z1,z3,z340,z5])) [6,z0,z14,z2,z1,z3,z85,z5] (N (Q [6,z0,z14,z2,z1,z40,z5]) [6,z0,z14,z2,z1,z8,z5,z12] E)))))
set_option maxRecDepth 100000 in
def S_44 : BT := (N (N (N (N (N (Q [6,z0,z14,z2,z3,z70,z5]) [6,z0,z14,z55,z1,z4,z3,z5] (Q [6,z0,z14,z212,z1,z4,z3,z5])) [6,z0,z14,z226,z1,z4,z3,z5] (N (Q [6,z0,z14,z154,z1,z4,z3,z5]) [6,z0,z14,z154,z1,z3,z5] (Q [6,z0,z14,z43,z1,z3,z38,z5]))) [6,z0,z14,z1,z4,z3,z77] (N (N (Q [6,z0,z14,z1,z168,z3,z5]) [6,z0,z14,z4,z3,z86,z5] (Q [6,z0,1053621,z2,z1,z4,z3,z5])) [6,z0,1054096,z2,z1,z4,z3,z5] (N (Q [6,z0,z346,z35,z2,z1,z3,z5]) [6,z0,z346,z32,z2,z1,z4,z5] E))) [6,z0,z346,z2,z1,z4,z3,z5] (N (N (N (Q [6,z0,z463,z2,z1,z4,z3,z5]) [6,z0,z463,z55,z1,z4,z3,z5] (Q [6,z0,1055548,z2,z1,z4,z3,z5])) [6,z0,1055552,z2,z1,z4,z3,z5] (N (Q [6,z0,1055604,z2,z1,z4,z3,z5]) [6,z0,1056574,z2,z1,z4,z3,z5] (Q [6,z0,1056704,z2,z1,z4,z3,z5]))) [6,z0,z347,z2,z1,z59,z4,z3] (N (N (Q [6,z0,z347,z2,z1,z4,z3]) [6,z0,z347,z2,z1,z4,z3,z5] (Q [6,z0,1064960,z2,z1,z4,z3,z5])) [6,z0,z239,z2,z1,z4,z3,z5] (N (Q [6,z0,z239,z2,z1,z250,z3,z5]) [6,z0,z239,z215,z1,z4,z3,z5] E)))) [6,z0,1065796,z2,z1,z4,z3,z5] (N (N (N (N (Q [6,z0,z348,z10,z4,z3,z5]) [6,z0,z348,z2,z1,z4,z3,z5] (Q [6,z0,z348,z1,z4,z3,z5])) [6,z0,z464,z2,z1,z4,z3,z5] (N (Q [6,z0,z464,z1,z4,z3,z5]) [6,z0,1073472,z2,z1,z4,z3,z5] (Q [6,z0,1114384,z2,z1,z4,z3,z5]))) [6,z0,1184565,z2,z1,z4,z3,z5] (N (N (Q [6,z0,1196032,z2,z1,z4,z3,z5]) [6,z0,1196581,z2,z1,z4,z3,z5] (Q [6,z0,1196837,z2,z1,z4,z3,z5])) [6,z0,z465,z2,z1,z4,z3,z5] (N (Q [6,z0,z465,z1,z4,z3,z5]) [6,z0,z466,z2,z1,z4,z3,z5] E))) [6,z0,z466,z1,z4,z3,z5] (N (N (N (Q [6,z0,z71,z10,z4,z3,z5]) [6,z0,z71,z28,z1,z4,z3,z5] (Q [6,z0,z71,z19,z1,z4,z3,z5])) [6,z0,z71,z2,z1,z4,z3,z5] (N (Q [6,z0,z71,z2,z1,z3,z8,z5]) [6,z0,z71,z43,z1,z4,z3,z5] (Q [6,z0,z71,z401,z4,z3,z5]))) [6,z0,z71,z1,z4,z3,z5] (N (N (Q [6,z0,1219389,z2,z1,z4,z3,z5]) [6,z0,1262389,z2,z1,z4,z3,z5] (Q [6,z0,z338,z2,z1,z4,z3,z5])) [6,z0,z338,z1,z4,z3,z5] (N (Q [6,z0,z349,z35,z2,z1,z3,z5]) [6,z0,z349,z2,z45,z1,z4,z3] E)))))
set_option maxRecDepth 100000 in
def S_45 : BT := (N (N (N (N (N (Q [6,z0,z221,z2,z1,z4,z3,z5]) [6,z0,z221,z2,z1,z137,z3,z5] (Q [6,z0,z221,z2,z137,z3,z5])) [6,z0,z221,z247,z1,z4,z3,z5] (N (Q [6,z0,1311550,z2,z1,z4,z3,z5]) [6,z0,1311558,z2,z1,z4,z3,z5] (Q [6,z0,1313326,z2,z1,z4,z3,z5]))) [6,z0,1313582,z2,z1,z4,z3,z5] (N (N (Q [6,z0,z181,z2,z160,z1,z3,z5]) [6,z0,z181,z2,z1,z4,z3,z5] (Q [6,z0,z181,z2,z1,z3,z5])) [6,z0,z206,z10,z2,z1,z3,z5] (N (Q [6,z0,z206,z10,z2,z3,z5]) [6,z0,z206,z2,z215,z1,z3,z5] E))) [6,z0,z206,z2,z1,z4,z3,z5] (N (N (N (Q [6,z0,z206,z2,z1,z3,z5]) [6,z0,z228,z2,z216,z1,z3,z5] (Q [6,z0,z228,z2,z1,z4,z3,z5])) [6,z0,z228,z2,z1,z3,z5] (N (Q [6,z0,z467,z2,z1,z4,z3,z5]) [6,z0,z467,z2,z1,z3,z5] (Q [6,z0,z35,z35,z2,z1,z3,z5]))) [6,z0,z35,z10,z2,z1,z3,z5] (N (N (Q [6,z0,z35,z10,z2,z3,z5]) [6,z0,z35,z260,z2,z1,z3,z5] (Q [6,z0,z35,z28,z2,z1,z3,z5])) [6,z0,z35,z32,z2,z43,z1,z5] (N (Q [6,z0,z35,z32,z2,z1,z4,z5]) [6,z0,z35,z32,z2,z1,z3,z5] E)))) [6,z0,z35,z32,z2,z1,z5] (N (N (N (N (Q [6,z0,z35,z19,z2,z1,z3,z5]) [6,z0,z35,z2,z2,z1,z3,z5] (Q [6,z0,z35,z2,z154,z1,z3,z5])) [6,z0,z35,z2,z45,z43,z1,z3] (N (Q [6,z0,z35,z2,z45,z1,z4,z3]) [6,z0,z35,z2,z45,z1,z3] (Q [6,z0,z35,z2,z45,z1,z3,z5]))) [6,z0,z35,z2,z43,z1,z3,z5] (N (N (Q [6,z0,z35,z2,z82,z1,z3,z5]) [6,z0,z35,z2,z161,z1,z3,z5] (Q [6,z0,z35,z2,z75,z1,z3,z5])) [6,z0,z35,z2,z1,z1,z3,z5] (N (Q [6,z0,z35,z2,z1,2876609,z3,z5]) [6,z0,z35,z2,z1,z56,z3,z5] E))) [6,z0,z35,z2,z1,z47,z3,z5] (N (N (N (Q [6,z0,z35,z2,z1,z46,z3,z5]) [6,z0,z35,z2,z1,z4,z3,z5] (Q [6,z0,z35,z2,z1,z44,z3,z5])) [6,z0,z35,z2,z1,z29,z3,z5] (N (Q [6,z0,z35,z2,z1,z3,z3,z5]) [6,z0,z35,z2,z1,z3,z20,z5] (Q [6,z0,z35,z2,z1,z3,z37,z5]))) [6,z0,z35,z2,z1,z3,z49,z5] (N (N (Q [6,z0,z35,z2,z1,z3,z16,z5]) [6,z0,z35,z2,z1,z3,z8,z5] (Q [6,z0,z35,z2,z1,z3,z30,z5])) [6,z0,z35,z2,z1,z3,z38,z5] (N (Q [6,z0,z35,z2,z1,z3,z53,z5]) [6,z0,z35,z2,z1,z3,z5] E)))))
set_option maxRecDepth 100000 in
def S_46 : BT := (N (N (N (N (N (Q [6,z0,z35,z2,z1,z3,z5,z31]) [6,z0,z35,z2,z1,z3,z5,z42] (Q [6,z0,z35,z2,z1,z3,z5,z468])) [6,z0,z35,z2,z1,z3,z5,z138] (N (Q [6,z0,z35,z2,z1,z3,z5,z52]) [6,z0,z35,z2,z1,z3,z5,z23] (Q [6,z0,z35,z2,z1,z3,z5,z12]))) [6,z0,z35,z2,z1,z3,z5,z66] (N (N (Q [6,z0,z35,z43,z1,z3,z37,z5]) [6,z0,z35,z82,z1,z3,z5] (Q [6,z0,z268,z182,z2,z1,z3,z5])) [6,z0,z268,z2,z75,z1,z3,z5] (N (Q [6,z0,z268,z2,z1,z4,z3,z5]) [6,z0,z268,z2,z1,z3,z5] E))) [6,z0,1319234,z2,z1,z4,z3,z5] (N (N (N (Q [6,z0,1327878,z2,z1,z4,z3,z5]) [6,z0,z190,z2,z75,z1,z4,z3] (Q [6,z0,z190,z2,z1,z4,z3,z5])) [6,z0,z190,z2,z1,z4,z3,z128] (N (Q [6,z0,z190,z2,z1,z4,z3,z23]) [6,z0,z190,z2,z4,z3,z128] (Q [6,z0,z350,z2,z1,z4,z3,z5]))) [6,z0,z350,z2,z25,z4,z3,z5] (N (N (Q [6,z0,z350,z2,z4,z3,z5]) [6,z0,1335878,z2,z1,z4,z3,z5] (Q [6,z0,z469,z2,z1,z4,z3,z5])) [6,z0,z469,z2,z4,z3,z5] (N (Q [6,z0,z470,z2,z1,z4,z3,z5]) [6,z0,z470,z2,z4,z3,z5] E)))) [6,z0,1336128,z2,z1,z4,z3,z5] (N (N (N (N (Q [6,z0,z10,z28,z4,z37,z5]) [6,z0,z10,z32,z2,z1,z4,z5] (Q [6,z0,z10,z32,z2,z4,z5])) [6,z0,z10,z58,z4,z3,z5] (N (Q [6,z0,z10,z19,z4,z3,z42]) [6,z0,z10,z36,z1,z4,z3,z5] (Q [6,z0,z10,z36,z4,z3,z5]))) [6,z0,z10,z18,z1,z4,z3,z5] (N (N (Q [6,z0,z10,z18,z4,z3,z5]) [6,z0,z10,z2,z351,z4,z3] (Q [6,z0,z10,z2,z45,z1,z4,z3])) [6,z0,z10,z2,z45,z4,z3] (N (Q [6,z0,z10,z2,z81,z1,z4,z5]) [6,z0,z10,z2,z81,z4,z5] E))) [6,z0,z10,z2,z92,z4,z3,z5] (N (N (N (Q [6,z0,z10,z2,z60,z4,z3,z5]) [6,z0,z10,z2,z1,z59,z4,z3] (Q [6,z0,z10,z2,z1,z48,z3,z5])) [6,z0,z10,z2,z1,z54,z3,z5] (N (Q [6,z0,z10,z2,z1,z4,z24,z5]) [6,z0,z10,z2,z1,z4,z3,z34] (Q [6,z0,z10,z2,z1,z4,z3,z104]))) [6,z0,z10,z2,z1,z4,z3,z5] (N (N (Q [6,z0,z10,z2,z1,z4,z3,z229]) [6,z0,z10,z2,z1,z4,z3,z21] (Q [6,z0,z10,z2,z1,z4,z3,z41])) [6,z0,z10,z2,z1,z4,z40,z5] (N (Q [6,z0,z10,z2,z1,z33,z3,z5]) [6,z0,z10,z2,z1,z250,z3,z5] E)))))
set_option maxRecDepth 100000 in
def S_47 : BT := (N (N (N (N (N (Q [6,z0,z10,z2,z25,z4,z3,z5]) [6,z0,z10,z2,z249,z4,z3,z5] (Q [6,z0,z10,z2,z157,z4,z3,z5])) [6,z0,z10,z2,z180,z4,z3,z5] (N (Q [6,z0,z10,z2,z59,z4,z3]) [6,z0,z10,z2,z48,z3,z5] (Q [6,z0,z10,z2,z54,z3,z5]))) [6,z0,z10,z2,z103,z3,z5] (N (N (Q [6,z0,z10,z2,z4,z24,z5]) [6,z0,z10,z2,z4,z63,z5] (Q [6,z0,z10,z2,z4,z79,z5])) [6,z0,z10,z2,z4,z3,z34] (N (Q [6,z0,z10,z2,z4,z3,z77]) [6,z0,z10,z2,z4,z3,z104] E))) [6,z0,z10,z2,z4,z3,z5] (N (N (N (Q [6,z0,z10,z2,z4,z3,z352]) [6,z0,z10,z2,z4,z3,z229] (Q [6,z0,z10,z2,z4,z3,z21])) [6,z0,z10,z2,z4,z3,z65] (N (Q [6,z0,z10,z2,z4,z3,z73]) [6,z0,z10,z2,z4,z3,z41] (Q [6,z0,z10,z2,z4,z40,z5]))) [6,z0,z10,z2,z4,z353,z5] (N (N (Q [6,z0,z10,z2,z4,z51,z5]) [6,z0,z10,z2,z33,z3,z5] (Q [6,z0,z10,z2,z250,z3,z5])) [6,z0,z10,z2,z3,z27,z5] (N (Q [6,z0,z10,z2,z3,z61,z5]) [6,z0,z10,z2,z3,z230,z5] E)))) [6,z0,z10,z272,z1,z4,z3,z5] (N (N (N (N (Q [6,z0,z10,z272,z4,z3,z5]) [6,z0,z10,z55,z1,z4,z3,z5] (Q [6,z0,z10,z55,z4,z3,z5])) [6,z0,z10,z247,z1,z4,z3,z5] (N (Q [6,z0,z10,z247,z4,z3,z5]) [6,z0,z10,z82,z4,z3,z5] (Q [6,z0,z10,z4,z3,z261,z5]))) [6,z0,z10,z4,z3,z227,z5] (N (N (Q [6,z0,z10,z4,z3,z198,z5]) [6,z0,1336191,z2,z1,z4,z3,z5] (Q [6,z0,z354,z2,z60,z4,z3,z5])) [6,z0,z354,z2,z1,z4,z3,z5] (N (Q [6,z0,z354,z2,z4,z3,z5]) [6,z0,z471,z2,z1,z4,z3,z5] E))) [6,z0,z471,z2,z4,z3,z5] (N (N (N (Q [6,z0,1338222,z2,z1,z4,z3,z5]) [6,z0,z355,z2,z92,z4,z3,z5] (Q [6,z0,z355,z2,z1,z4,z3,z5])) [6,z0,z355,z2,z4,z3,z5] (N (Q [6,z0,1340278,z2,z1,z4,z3,z5]) [6,z0,1341398,z2,z1,z4,z3,z5] (Q [6,z0,z182,z2,z1,z4,z3,z5]))) [6,z0,z182,z2,z1,z4,z3,z12] (N (N (Q [6,z0,z182,z2,z1,z3,z230,z5]) [6,z0,z182,z2,z4,z3,z52] (Q [6,z0,1368902,z2,z1,z4,z3,z5])) [6,z0,1368910,z2,z1,z4,z3,z5] (N (Q [6,z0,z472,z2,z1,z4,z3,z5]) [6,z0,z472,z2,z4,z3,z5] E)))))
set_option maxRecDepth 100000 in
def S_48 : BT := (N (N (N (N (N (Q [6,z0,1499136,z2,z1,z4,z3,z5]) [6,z0,1499974,z2,z1,z4,z3,z5] (Q [6,z0,z356,z2,z1,z4,z3,z5])) [6,z0,z237,z2,z1,z4,z3,z5] (N (Q [6,z0,1504052,z2,z1,z4,z3,z5]) [6,z0,1506159,z2,z1,z4,z3,z5] (Q [6,z0,z260,z2,z1,z4,z3,z5]))) [6,z0,z260,z2,z1,z3,z8,z5] (N (N (Q [6,z0,1507327,z2,z1,z4,z3,z5]) [6,z0,1564672,z2,z1,z4,z3,z5] (Q [6,z0,z357,z2,z81,z1,z4,z5])) [6,z0,z357,z2,z1,z4,z3,z5] (N (Q [6,z0,z357,z2,z1,z4,z5]) [6,z0,1565511,z2,z1,z4,z3,z5] E))) [6,z0,z298,z2,z1,z4,z3,z5] (N (N (N (Q [6,z0,z298,z2,z4,z49,z5]) [6,z0,1567615,z2,z1,z4,z3,z5] (Q [6,z0,1569599,z2,z1,z4,z3,z5])) [6,z0,1572863,z2,z1,z4,z3,z5] (N (Q [6,z0,z96,z32,z2,z1,z4,z5]) [6,z0,z96,z2,z45,z1,z4,z3] (Q [6,z0,z96,z2,z1,z4,z3,z5]))) [6,z0,z96,z2,z1,z4,z3,z135] (N (N (Q [6,z0,z96,z2,z1,z4,z3,z12]) [6,z0,z96,z2,z1,z4,z155,z5] (Q [6,z0,z96,z2,z1,z3,z27,z5])) [6,z0,z473,z2,z1,z4,z24,z5] (N (Q [6,z0,z473,z2,z1,z4,z3,z5]) [6,z0,1573824,z2,z1,z4,z3,z5] E)))) [6,z0,z106,z19,z2,z1,z4,z5] (N (N (N (N (Q [6,z0,z106,z2,z183,z1,z4,z5]) [6,z0,z106,z2,z1,z4,z3,z5] (Q [6,z0,z106,z2,z1,z4,z5])) [6,z0,z474,z36,z1,z4,z3,z5] (N (Q [6,z0,z474,z2,z1,z4,z3,z5]) [6,z0,1577344,z2,z1,z4,z3,z5] (Q [6,z0,z475,z18,z1,z4,z3,z5]))) [6,z0,z475,z2,z1,z4,z3,z5] (N (N (Q [6,z0,z326,z2,z1,z4,z3,z5]) [6,z0,z326,z2,z1,z3,z27,z5] (Q [6,z0,z28,z32,z2,z1,z4,z5])) [6,z0,z28,z36,z1,z4,z3,z5] (N (Q [6,z0,z28,z18,z1,z4,z3,z5]) [6,z0,z28,z2,z200,z1,z4,z3] E))) [6,z0,z28,z2,z45,z1,z4,z3] (N (N (N (Q [6,z0,z28,z2,z81,z1,z4,z5]) [6,z0,z28,z2,z92,z4,z3,z5] (Q [6,z0,z28,z2,z60,z4,z3,z5])) [6,z0,z28,z2,z1,z59,z4,z3] (N (Q [6,z0,z28,z2,z1,z102,z4,z5]) [6,z0,z28,z2,z1,z48,z3,z5] (Q [6,z0,z28,z2,z1,z54,z3,z5]))) [6,z0,z28,z2,z1,z4,z24,z5] (N (N (Q [6,z0,z28,z2,z1,z4,z3,z34]) [6,z0,z28,z2,z1,z4,z3,z5] (Q [6,z0,z28,z2,z1,z4,z3,z127])) [6,z0,z28,z2,z1,z4,z3,z21] (N (Q [6,z0,z28,z2,z1,z4,z3,z158]) [6,z0,z28,z2,z1,z4,z3,z41] E)))))
set_option maxRecDepth 100000 in
def S_49 : BT := (N (N (N (N (N (Q [6,z0,z28,z2,z1,z4,z155,z5]) [6,z0,z28,z2,z1,z4,z459,z5] (Q [6,z0,z28,z2,z1,z4,z40,z5])) [6,z0,z28,z2,z1,z4,z41] (N (Q [6,z0,z28,z2,z1,z33,z3,z5]) [6,z0,z28,z2,z1,z3,z27,z5] (Q [6,z0,z28,z2,z93,z4,z3,z5]))) [6,z0,z28,z2,z25,z4,z3,z5] (N (N (Q [6,z0,z28,z55,z1,z4,z3,z5]) [6,z0,z28,z55,z1,z4,z5] (Q [6,z0,z28,z1,z4,z167,z5])) [6,z0,z28,z1,z4,z279,z5] (N (Q [6,z0,z28,z1,z4,z37,z5]) [6,z0,1577892,z2,z1,z4,z3,z5] E))) [6,z0,1577904,z2,z1,z4,z3,z5] (N (N (N (Q [6,z0,z117,z19,z1,z4,z3,z5]) [6,z0,z117,z2,z1,z4,z3,z5] (Q [6,z0,z117,z1,z4,z3,z37,z5])) [6,z0,z117,z1,z4,z3,z16,z5] (N (Q [6,z0,z117,z1,z4,z3,z38,z5]) [6,z0,z117,z1,z4,z3,z199,z5] (Q [6,z0,1577909,z2,z1,z4,z3,z5]))) [6,z0,1577920,z2,z1,z4,z3,z5] (N (N (Q [6,z0,z476,z2,z1,z4,z3,z5]) [6,z0,z476,z2,z1,z4,z5] (Q [6,z0,z32,z32,z2,z1,z4,z5])) [6,z0,z32,z19,z2,z1,z4,z5] (N (Q [6,z0,z32,z2,z2,z1,z4,z5]) [6,z0,z32,z2,z55,z1,z4,z5] E)))) [6,z0,z32,z2,z193,z1,z4,z5] (N (N (N (N (Q [6,z0,z32,z2,z45,z43,z1,z4]) [6,z0,z32,z2,z45,z1,z4] (Q [6,z0,z32,z2,z45,z1,z4,z3])) [6,z0,z32,z2,z45,z1,z4,z5] (N (Q [6,z0,z32,z2,z43,z1,z4,z5]) [6,z0,z32,z2,z75,z1,z4,z5] (Q [6,z0,z32,z2,z1,z1,z4,z5]))) [6,z0,z32,z2,z1,z56,z4,z5] (N (N (Q [6,z0,z32,z2,z1,z47,z4,z5]) [6,z0,z32,z2,z1,z46,z4,z5] (Q [6,z0,z32,z2,z1,z4,z4,z5])) [6,z0,z32,z2,z1,z4,z44,z5] (N (Q [6,z0,z32,z2,z1,z4,z29,z5]) [6,z0,z32,z2,z1,z4,z3,z5] E))) [6,z0,z32,z2,z1,z4,z20,z5] (N (N (N (Q [6,z0,z32,z2,z1,z4,z37,z5]) [6,z0,z32,z2,z1,z4,z49,z5] (Q [6,z0,z32,z2,z1,z4,z16,z5])) [6,z0,z32,z2,z1,z4,z8,z5] (N (Q [6,z0,z32,z2,z1,z4,z30,z5]) [6,z0,z32,z2,z1,z4,z38,z5] (Q [6,z0,z32,z2,z1,z4,z53,z5]))) [6,z0,z32,z2,z1,z4,z5] (N (N (Q [6,z0,z32,z2,z1,z4,z5,z5]) [6,z0,z32,z2,z1,z4,z5,z31] (Q [6,z0,z32,z2,z1,z4,z5,z42])) [6,z0,z32,z2,z1,z4,z5,z477] (N (Q [6,z0,z32,z2,z1,z4,z5,z138]) [6,z0,z32,z2,z1,z4,z5,z52] E)))))
set_option maxRecDepth 100000 in
def S_50 : BT := (N (N (N (N (N (Q [6,z0,z32,z2,z1,z4,z5,z12]) [6,z0,z32,z2,z1,z4,z5,z66] (Q [6,z0,z32,z55,z43,z1,z4,z5])) [6,z0,z32,z55,z1,z4,z3,z5] (N (Q [6,z0,z32,z55,z1,z4,z5]) [6,z0,z32,z43,z1,z4,z37,z5] (Q [6,z0,z32,z1,z4,z37,z5]))) [6,z0,z248,z2,z212,z1,z4,z5] (N (N (Q [6,z0,z248,z2,z1,z4,z3,z5]) [6,z0,z248,z2,z1,z4,z5] (Q [6,z0,1581055,z2,z1,z4,z3,z5])) [6,z0,1594244,z2,z1,z4,z3,z5] (N (Q [6,z0,1638400,z2,z1,z4,z3,z5]) [6,z0,1638784,z2,z1,z4,z3,z5] E))) [6,z0,z213,z2,z1,z4,z3,z5] (N (N (N (Q [6,z0,z213,z1,z4,z3,z262,z5]) [6,z0,z213,z1,z4,z3,z37,z5] (Q [6,z0,1643408,z2,z1,z4,z3,z5])) [6,z0,1643444,z2,z1,z4,z3,z5] (N (Q [6,z0,1643445,z2,z1,z4,z3,z5]) [6,z0,1659796,z2,z1,z4,z3,z5] (Q [6,z0,1708961,z2,z1,z4,z3,z5]))) [6,z0,z478,z2,z1,z4,z3,z34] (N (N (Q [6,z0,z478,z2,z1,z4,z3,z5]) [6,z0,1720869,z2,z1,z4,z3,z5] (Q [6,z0,1725312,z2,z1,z4,z3,z5])) [6,z0,z58,z2,z1,z4,z3,z34] (N (Q [6,z0,z58,z2,z1,z4,z3,z5]) [6,z0,z58,z43,z1,z4,z3,z5] E)))) [6,z0,z58,z402,z4,z3,z5] (N (N (N (N (Q [6,z0,z58,z1,z47,z4,z5]) [6,z0,z58,z1,z103,z3,z5] (Q [6,z0,z58,z1,z4,z3,z34])) [6,z0,z58,z1,z4,z3,z5] (N (Q [6,z0,z58,z1,z4,z5,z12]) [6,z0,z140,z2,z1,z4,z3,z5] (Q [6,z0,z140,z1,z4,z44,z3,z5]))) [6,z0,z140,z1,z4,z3,z8,z5] (N (N (Q [6,z0,z140,z1,z4,z3,z30,z5]) [6,z0,z140,z1,z4,z3,z175,z5] (Q [6,z0,z140,z1,z4,z3,z5])) [6,z0,1743785,z2,z1,z4,z3,z5] (N (Q [6,z0,1769472,z2,z1,z4,z3,z5]) [6,z0,1773745,z2,z1,z4,z3,z5] E))) [6,z0,1774001,z2,z1,z4,z3,z5] (N (N (N (Q [6,z0,1774388,z2,z1,z4,z3,z5]) [6,z0,1774464,z2,z1,z4,z3,z5] (Q [6,z0,z169,z19,z1,z4,z3,z5])) [6,z0,z169,z2,z1,z4,z3,z5] (N (Q [6,z0,z169,z1,z4,z3,z37,z5]) [6,z0,z169,z1,z4,z3,z16,z5] (Q [6,z0,z169,z1,z4,z3,z129,z5]))) [6,z0,z169,z1,z4,z3,z38,z5] (N (N (Q [6,z0,z170,z19,z1,z4,z3,z5]) [6,z0,z170,z2,z1,z4,z3,z5] (Q [6,z0,z170,z1,z4,z3,z37,z5])) [6,z0,z170,z1,z4,z3,z16,z5] (N (Q [6,z0,z170,z1,z4,z3,z38,z5]) [6,z0,z170,z1,z4,z3,z85,z5] E)))))
set_option maxRecDepth 100000 in
def S_51 : BT := (N (N (N (N (N (Q [6,z0,z19,z18,z1,z4,z3,z5]) [6,z0,z19,z2,z45,z1,z4,z3] (Q [6,z0,z19,z2,z92,z4,z3,z5])) [6,z0,z19,z2,z60,z4,z3,z5] (N (Q [6,z0,z19,z2,z1,z59,z4,z3]) [6,z0,z19,z2,z1,z48,z3,z5] (Q [6,z0,z19,z2,z1,z54,z3]))) [6,z0,z19,z2,z1,z54,z3,z5] (N (N (Q [6,z0,z19,z2,z1,z4,z94,z3]) [6,z0,z19,z2,z1,z4,z24,z5] (Q [6,z0,z19,z2,z1,z4,z3,z34])) [6,z0,z19,z2,z1,z4,z3,z51] (N (Q [6,z0,z19,z2,z1,z4,z3,z104]) [6,z0,z19,z2,z1,z4,z3,z5] E))) [6,z0,z19,z2,z1,z4,z3,z21] (N (N (N (Q [6,z0,z19,z2,z1,z4,z3,z135]) [6,z0,z19,z2,z1,z4,z3,z95] (Q [6,z0,z19,z2,z1,z4,z3,z417])) [6,z0,z19,z2,z1,z4,z3,z41] (N (Q [6,z0,z19,z2,z1,z4,z3,z12]) [6,z0,z19,z2,z1,z4,z149,z5] (Q [6,z0,z19,z2,z1,z4,z40]))) [6,z0,z19,z2,z1,z4,z40,z5] (N (N (Q [6,z0,z19,z2,z1,z4,z8,z12]) [6,z0,z19,z2,z1,z33,z3,z5] (Q [6,z0,z19,z2,z1,z150,z3,z5])) [6,z0,z19,z2,z1,z3,z27,z5] (N (Q [6,z0,z19,z2,z25,z4,z3,z5]) [6,z0,z19,z2,z101,z4,z3,z5] E)))) [6,z0,z19,z2,z4,z3,z70] (N (N (N (N (Q [6,z0,z19,z55,z1,z4,z3,z5]) [6,z0,z19,z214,z1,z4,z3,z5] (Q [6,z0,z19,z215,z1,z4,z3,z5])) [6,z0,z19,z160,z1,z4,z3] (N (Q [6,z0,z19,z160,z1,z4,z3,z5]) [6,z0,z19,z92,z4,z3,z5] (Q [6,z0,z19,z92,z4,z3,z42]))) [6,z0,z19,z1,z48,z4,z3] (N (N (Q [6,z0,z19,z1,z48,z3,z5]) [6,z0,z19,z1,z48,z3,z42] (Q [6,z0,z19,z1,z4,z3,z198])) [6,z0,z19,z1,z4,z3,z126] (N (Q [6,z0,z19,z1,z4,z3,z65]) [6,z0,z19,z1,z4,z3,z42] E))) [6,z0,z19,z1,z3,z61,z42] (N (N (N (Q [6,z0,z19,z4,z3,z86,z42]) [6,z0,1785889,z2,z1,z4,z3,z5] (Q [6,z0,1785909,z2,z1,z4,z3,z5])) [6,z0,1785985,z2,z1,z4,z3,z5] (N (Q [6,z0,z316,z2,z1,z4,z3,z5]) [6,z0,z316,z2,z1,z4,z3,z21] (Q [6,z0,1786404,z2,z1,z4,z3,z5]))) [6,z0,z145,z2,z1,z4,z24,z5] (N (N (Q [6,z0,z145,z2,z1,z4,z3,z5]) [6,z0,z145,z2,z1,z4,z3,z12] (Q [6,z0,z145,z43,z1,z4,z3,z5])) [6,z0,1786628,z2,z1,z4,z3,z5] (N (Q [6,z0,1786757,z2,z1,z4,z3,z5]) [6,z0,1788480,z2,z1,z4,z3,z5] E)))))
set_option maxRecDepth 100000 in
def S_52 : BT := (N (N (N (N (N (Q [6,z0,z69,z1,z4,z3,z5]) [6,z0,z69,z1,z4,z3,z5,z73] (Q [6,z0,z69,z1,z4,z3,z73])) [6,z0,1790080,z2,z1,z4,z3,z5] (N (Q [6,z0,z36,z36,z1,z4,z3,z5]) [6,z0,z36,z2,z1,z54,z3,z5] (Q [6,z0,z36,z2,z1,z4,z3,z5]))) [6,z0,z36,z479,z1,z4,z3,z5] (N (N (Q [6,z0,z36,z43,z1,z4,z3,z5]) [6,z0,z36,z1,z1,z4,z3,z5] (Q [6,z0,z36,z1,z56,z4,z3,z5])) [6,z0,z36,z1,z47,z4,z3,z5] (N (Q [6,z0,z36,z1,z46,z4,z3,z5]) [6,z0,z36,z1,z54,z4,z3,z5] E))) [6,z0,z36,z1,z54,z3,z5] (N (N (N (Q [6,z0,z36,z1,z54,z3,z5,z52]) [6,z0,z36,z1,z4,z4,z3,z5] (Q [6,z0,z36,z1,z4,z44,z3,z5])) [6,z0,z36,z1,z4,z29,z3,z5] (N (Q [6,z0,z36,z1,z4,z480,z3,z5]) [6,z0,z36,z1,z4,z3,z3,z5] (Q [6,z0,z36,z1,z4,z3,z20,z5]))) [6,z0,z36,z1,z4,z3,z481,z5] (N (N (Q [6,z0,z36,z1,z4,z3,z37,z5]) [6,z0,z36,z1,z4,z3,z49,z5] (Q [6,z0,z36,z1,z4,z3,z86,z5])) [6,z0,z36,z1,z4,z3,z16,z5] (N (Q [6,z0,z36,z1,z4,z3,z8,z5]) [6,z0,z36,z1,z4,z3,z30,z5] E)))) [6,z0,z36,z1,z4,z3,z38,z5] (N (N (N (N (Q [6,z0,z36,z1,z4,z3,z53,z5]) [6,z0,z36,z1,z4,z3,z5] (Q [6,z0,z36,z1,z4,z3,z5,z5])) [6,z0,z36,z1,z4,z3,z5,z31] (N (Q [6,z0,z36,z1,z4,z3,z5,z126]) [6,z0,z36,z1,z4,z3,z5,z42] (Q [6,z0,z36,z1,z4,z3,z5,z52]))) [6,z0,z36,z1,z4,z3,z5,z342] (N (N (Q [6,z0,z36,z1,z4,z3,z5,z23]) [6,z0,z36,z1,z4,z3,z5,z218] (Q [6,z0,z36,z1,z4,z3,z5,z223])) [6,z0,z36,z1,z4,z3,z5,z12] (N (Q [6,z0,z36,z1,z4,z3,z5,z482]) [6,z0,z36,z1,z4,z3,z52,z23] E))) [6,z0,z36,z4,z3,z49,z5] (N (N (N (Q [6,z0,z36,z4,z3,z86,z5]) [6,z0,z36,z4,z3,z16,z5] (Q [6,z0,z36,z4,z3,z53,z5])) [6,z0,1790352,z2,z1,z4,z3,z5] (N (Q [6,z0,1790353,z2,z1,z4,z3,z5]) [6,z0,z171,z2,z1,z4,z3,z5] (Q [6,z0,z171,z1,z4,z3,z5]))) [6,z0,z171,z1,z4,z3,z5,z174] (N (N (Q [6,z0,z134,z2,z1,z4,z3,z5]) [6,z0,z134,z1,z56,z4,z3,z5] (Q [6,z0,z134,z1,z4,z3,z5])) [6,z0,z134,z1,z4,z3,z5,z31] (N (Q [6,z0,z134,z1,z4,z3,z5,z52]) [6,z0,z134,z1,z4,z3,z5,z342] E)))))
set_option maxRecDepth 100000 in
def S_53 : BT := (N (N (N (N (N (Q [6,z0,z483,z2,z1,z4,z3,z41]) [6,z0,z18,z18,z1,z4,z3,z5] (Q [6,z0,z18,z2,z60,z4,z3,z5])) [6,z0,z18,z2,z1,z4,z3,z5] (N (Q [6,z0,z18,z2,z1,z4,z3,z12]) [6,z0,z18,z2,z1,z3,z8,z5] (Q [6,z0,z18,z484,z1,z4,z3,z5]))) [6,z0,z18,z43,z1,z4,z3,z5] (N (N (Q [6,z0,z18,z60,z4,z3,z5]) [6,z0,z18,z60,z4,z3,z5,z23] (Q [6,z0,z18,z1,z1,z4,z3,z5])) [6,z0,z18,z1,z56,z4,z3,z5] (N (Q [6,z0,z18,z1,z47,z4,z3,z5]) [6,z0,z18,z1,z46,z4,z3] E))) [6,z0,z18,z1,z46,z4,z3,z5] (N (N (N (Q [6,z0,z18,z1,z46,z3,z5]) [6,z0,z18,z1,z4,z4,z3,z5] (Q [6,z0,z18,z1,z4,z44,z3,z5])) [6,z0,z18,z1,z4,z29,z3,z5] (N (Q [6,z0,z18,z1,z4,z63,z3,z5]) [6,z0,z18,z1,z4,z63,z5] (Q [6,z0,z18,z1,z4,z3,z3,z5]))) [6,z0,z18,z1,z4,z3,z20,z5] (N (N (Q [6,z0,z18,z1,z4,z3,z485,z5]) [6,z0,z18,z1,z4,z3,z37,z5] (Q [6,z0,z18,z1,z4,z3,z49,z5])) [6,z0,z18,z1,z4,z3,z16,z5] (N (Q [6,z0,z18,z1,z4,z3,z8,z5]) [6,z0,z18,z1,z4,z3,z30,z5] E)))) [6,z0,z18,z1,z4,z3,z61,z5] (N (N (N (N (Q [6,z0,z18,z1,z4,z3,z38,z5]) [6,z0,z18,z1,z4,z3,z53,z5] (Q [6,z0,z18,z1,z4,z3,z5])) [6,z0,z18,z1,z4,z3,z5,z5] (N (Q [6,z0,z18,z1,z4,z3,z5,z31]) [6,z0,z18,z1,z4,z3,z5,z65] (Q [6,z0,z18,z1,z4,z3,z5,z42]))) [6,z0,z18,z1,z4,z3,z5,z52] (N (N (Q [6,z0,z18,z1,z4,z3,z5,z23]) [6,z0,z18,z1,z4,z3,z5,z88] (Q [6,z0,z18,z1,z4,z3,z5,z223])) [6,z0,z18,z1,z4,z3,z5,z12] (N (Q [6,z0,z18,z1,z4,z3,z5,z196]) [6,z0,z18,z1,z4,z3,z65] E))) [6,z0,z18,z1,z4,z3,z42] (N (N (N (Q [6,z0,z18,z1,z4,z3,z52]) [6,z0,z18,z1,z4,z3,z52,z23] (Q [6,z0,z18,z1,z4,z3,z23,z12])) [6,z0,z18,z1,z4,z3,z12] (N (Q [6,z0,z18,z1,z3,z8,z5]) [6,z0,z18,z1,z3,z8,z5,z23] (Q [6,z0,z18,z1,z3,z61,z5]))) [6,z0,z18,z1,z3,z38,z5] (N (N (Q [6,z0,z18,z1,z3,z53,z5]) [6,z0,z83,z2,z1,z4,z3,z5] (Q [6,z0,z83,z1,z4,z44,z3,z5])) [6,z0,z83,z1,z4,z3,z5] (N (Q [6,z0,z83,z1,z4,z3,z5,z31]) [6,z0,z83,z1,z4,z3,z5,z23] E)))))
set_option maxRecDepth 100000 in
def S_54 : BT := (N (N (N (N (N (Q [6,z0,z258,z2,z1,z4,z3,z5]) [6,z0,1790849,z2,z1,z4,z3,z5] (Q [6,z0,z486,z2,z1,z4,z3,z5])) [6,z0,z486,z1,z4,z3,z5] (N (Q [6,z0,z146,z2,z1,z4,z3,z5]) [6,z0,z146,z1,z4,z3,z49,z5] (Q [6,z0,z146,z1,z4,z3,z5]))) [6,z0,z146,z1,z4,z3,z5,z52] (N (N (Q [6,z0,z146,z1,z4,z3,z5,z12]) [6,z0,z146,z1,z4,z3,z5,z482] (Q [6,z0,z166,z2,z1,z4,z3,z5])) [6,z0,z166,z1,z4,z3,z8,z5] (N (Q [6,z0,z166,z1,z4,z3,z5]) [6,z0,z166,z1,z4,z3,z5,z23] E))) [6,z0,z166,z1,z4,z3,z5,z12] (N (N (N (Q [6,z0,z166,z1,z4,z3,z5,z196]) [6,z0,z2,z2,z45,z1,z4,z3] (Q [6,z0,z2,z2,z1,z59,z4,z3])) [6,z0,z2,z2,z1,z48,z3,z5] (N (Q [6,z0,z2,z2,z1,z54,z3,z5]) [6,z0,z2,z2,z1,z4,z24,z5] (Q [6,z0,z2,z2,z1,z4,z3,z34]))) [6,z0,z2,z2,z1,z4,z3,z5] (N (N (Q [6,z0,z2,z2,z1,z4,z3,z21]) [6,z0,z2,z2,z1,z4,z3,z41] (Q [6,z0,z2,z2,z1,z4,z40,z5])) [6,z0,z2,z2,z1,z33,z3,z5] (N (Q [6,z0,z2,z2,z1,z3,z27,z5]) [6,z0,z2,z2,z25,z4,z3,z5] E)))) [6,z0,z2,1790911,z1,z4,z3,z5] (N (N (N (N (Q [6,z0,z2,z272,z1,z4,z3,z5]) [6,z0,z2,z423,z1,z4,z3,z5] (Q [6,z0,z2,1791925,z1,z4,z3,z5])) [6,z0,z2,z267,z1,z4,z3,z5] (N (Q [6,z0,z2,1792957,z1,z4,z3,z5]) [6,z0,z2,z55,z1,z4,z3,z5] (Q [6,z0,z2,z55,z1,z4,z3,z21]))) [6,z0,z2,z55,z1,z33,z3,z5] (N (N (Q [6,z0,z2,z55,z25,z4,z3,z5]) [6,z0,z2,1793023,z1,z4,z3,z5] (Q [6,z0,z2,1793981,z1,z4,z3,z5])) [6,z0,z2,1793983,z1,z4,z3,z5] (N (Q [6,z0,z2,1794037,z1,z4,z3,z5]) [6,z0,z2,z212,z1,z4,z3,z5] E))) [6,z0,z2,1799157,z1,z4,z3,z5] (N (N (N (Q [6,z0,z2,1809401,z1,z4,z3,z5]) [6,z0,z2,z379,z1,z4,z3,z5] (Q [6,z0,z2,z380,z1,z4,z3,z5])) [6,z0,z2,z288,z1,z4,z3,z5] (N (Q [6,z0,z2,z381,z1,z4,z3,z5]) [6,z0,z2,z226,z1,z4,z3,z5] (Q [6,z0,z2,z382,z1,z4,z3,z5]))) [6,z0,z2,1826816,z1,z4,z3,z5] (N (N (Q [6,z0,z2,z487,z1,z4,z3,z5]) [6,z0,z2,z487,z1,z3,z5] (Q [6,z0,z2,z488,z1,z4,z3,z5])) [6,z0,z2,z488,z1,z3,z5] (N (Q [6,z0,z2,1831861,z1,z4,z3,z5]) [6,z0,z2,1831873,z1,z4,z3,z5] E)))))
set_option maxRecDepth 100000 in
def S_55 : BT := (N (N (N (N (N (Q [6,z0,z2,1835007,z1,z4,z3,z5]) [6,z0,z2,1842094,z1,z4,z3,z5] (Q [6,z0,z2,1842174,z1,z4,z3,z5])) [6,z0,z2,1864646,z1,z4,z3,z5] (N (Q [6,z0,z2,z489,z1,z4,z3,z5]) [6,z0,z2,z489,z4,z3,z5] (Q [6,z0,z2,z200,z193,z1,z4,z3]))) [6,z0,z2,z200,z1,z4,z3] (N (N (Q [6,z0,z2,z200,z1,z4,z3,z5]) [6,z0,z2,z490,z1,z4,z3,z5] (Q [6,z0,z2,2028416,z1,z4,z3,z5])) [6,z0,z2,z193,z1,z4,z3,z5] (N (Q [6,z0,z2,2030591,z1,z4,z3,z5]) [6,z0,z2,z323,z1,z4,z3] E))) [6,z0,z2,z323,z1,z4,z3,z5] (N (N (N (Q [6,z0,z2,z405,z1,z4,z3,z5]) [6,z0,z2,z266,z1,z4,z3,z5] (Q [6,z0,z2,z247,z1,z4,z3,z5])) [6,z0,z2,z406,z1,z4,z3,z5] (N (Q [6,z0,z2,z154,z1,z4,z3,z5]) [6,z0,z2,z407,z1,z4,z3,z5] (Q [6,z0,z2,z351,z1,z4,z3]))) [6,z0,z2,z351,z1,z4,z3,z5] (N (N (Q [6,z0,z2,z491,z1,z4,z3,z5]) [6,z0,z2,z491,z4,z3,z5] (Q [6,z0,z2,2061237,z1,z4,z3,z5])) [6,z0,z2,2061239,z1,z4,z3,z5] (N (Q [6,z0,z2,z215,z1,z4,z3,z5]) [6,z0,z2,2064383,z1,z4,z3,z5] E)))) [6,z0,z2,2071487,z1,z4,z3,z5] (N (N (N (N (Q [6,z0,z2,z319,z1,z4,z3,z5]) [6,z0,z2,z45,z45,z1,z4,z3] (Q [6,z0,z2,z45,z280,z1,z4,z3])) [6,z0,z2,z45,z183,z1,z4,z3] (N (Q [6,z0,z2,z45,z160,z1,z4,z3]) [6,z0,z2,z45,z216,z1,z4,z3] (Q [6,z0,z2,z45,z43,z1,z4,z3]))) [6,z0,z2,z45,z1,z56,z4,z3] (N (N (Q [6,z0,z2,z45,z1,z47,z4,z3]) [6,z0,z2,z45,z1,z46,z4,z3] (Q [6,z0,z2,z45,z1,z4,z4,z3])) [6,z0,z2,z45,z1,z4,z44,z3] (N (Q [6,z0,z2,z45,z1,z4,z29,z3]) [6,z0,z2,z45,z1,z4,z3] E))) [6,z0,z2,z45,z1,z4,z3,z3] (N (N (N (Q [6,z0,z2,z45,z1,z4,z3,z20]) [6,z0,z2,z45,z1,z4,z3,z37] (Q [6,z0,z2,z45,z1,z4,z3,z49])) [6,z0,z2,z45,z1,z4,z3,z16] (N (Q [6,z0,z2,z45,z1,z4,z3,z8]) [6,z0,z2,z45,z1,z4,z3,z30] (Q [6,z0,z2,z45,z1,z4,z3,z38]))) [6,z0,z2,z45,z1,z4,z3,z53] (N (N (Q [6,z0,z2,z45,z1,z4,z3,z5]) [6,z0,z2,z45,z1,z4,z3,z31] (Q [6,z0,z2,z45,z1,z4,z3,z42])) [6,z0,z2,z45,z1,z4,z3,z138] (N (Q [6,z0,z2,z45,z1,z4,z3,z52]) [6,z0,z2,z45,z1,z4,z3,z23] E)))))
set_option maxRecDepth 100000 in
def S_56 : BT := (N (N (N (N (N (Q [6,z0,z2,z45,z1,z4,z3,z66]) [6,z0,z2,2089023,z1,z4,z3,z5] (Q [6,z0,z2,z280,z1,z4,z3,z5])) [6,z0,z2,z280,z1,z4,z3,z73] (N (Q [6,z0,z2,z280,z1,z3,z8,z5]) [6,z0,z2,2089983,z1,z4,z3,z5] (Q [6,z0,z2,z183,z1,z4,z3,z5]))) [6,z0,z2,z183,z1,z4,z3,z12] (N (N (Q [6,z0,z2,2092015,z1,z4,z3,z5]) [6,z0,z2,z160,z1,z4,z3,z5] (Q [6,z0,z2,z160,z1,z4,z3,z23])) [6,z0,z2,z216,z1,z4,z3,z5] (N (Q [6,z0,z2,2094071,z1,z4,z3,z5]) [6,z0,z2,2094079,z1,z4,z3,z5] E))) [6,z0,z2,2095289,z1,z4,z3,z5] (N (N (N (Q [6,z0,z2,z479,z1,z4,z3,z5]) [6,z0,z2,2095934,z1,z4,z3,z5] (Q [6,z0,z2,z484,z1,z4,z3,z5])) [6,z0,z2,2096061,z1,z4,z3,z5] (N (Q [6,z0,z2,2096063,z1,z4,z3,z5]) [6,z0,z2,2096064,z1,z4,z3,z5] (Q [6,z0,z2,2096111,z1,z4,z3,z5]))) [6,z0,z2,z315,z1,z4,z3,z5] (N (N (Q [6,z0,z2,z43,z1,z48,z3,z5]) [6,z0,z2,z43,z1,z156,z3,z5] (Q [6,z0,z2,z43,z1,z54,z3,z5])) [6,z0,z2,z43,z1,z4,z24,z5] (N (Q [6,z0,z2,z43,z1,z4,z133,z5]) [6,z0,z2,z43,z1,z4,z3,z34] E)))) [6,z0,z2,z43,z1,z4,z3,z5] (N (N (N (N (Q [6,z0,z2,z43,z1,z4,z3,z324]) [6,z0,z2,z43,z1,z4,z3,z21] (Q [6,z0,z2,z43,z1,z4,z3,z41])) [6,z0,z2,z43,z1,z4,z40,z5] (N (Q [6,z0,z2,z43,z1,z33,z3,z5]) [6,z0,z2,z43,z1,z3,z27,z5] (Q [6,z0,z2,z43,z25,z4,z3,z5]))) [6,z0,z2,2097151,z1,z4,z3,z5] (N (N (Q [6,z0,z2,z1,z224,z4,z3,z5]) [6,z0,z2,z1,z224,z4,z3,z41] (Q [6,z0,z2,z1,z224,z4,z40,z5])) [6,z0,z2,z1,z224,z3,z27,z5] (N (Q [6,z0,z2,z1,3147008,z4,z3,z5]) [6,z0,z2,z1,z492,z4,z24,z5] E))) [6,z0,z2,z1,z492,z4,z3,z5] (N (N (N (Q [6,z0,z2,z1,3148352,z4,z3,z5]) [6,z0,z2,z1,3149632,z4,z3,z5] (Q [6,z0,z2,z1,z493,z48,z3,z5])) [6,z0,z2,z1,z493,z4,z3,z5] (N (Q [6,z0,z2,z1,3150644,z4,z3,z5]) [6,z0,z2,z1,3151104,z4,z3,z5] (Q [6,z0,z2,z1,z176,z4,z3,z5]))) [6,z0,z2,z1,z176,z4,z3,z207] (N (N (Q [6,z0,z2,z1,z176,z4,z191,z5]) [6,z0,z2,z1,z176,z3,z8,z5] (Q [6,z0,z2,z1,z176,z3,z222,z5])) [6,z0,z2,z1,3151668,z4,z3,z5] (N (Q [6,z0,z2,z1,z47,z48,z3,z5]) [6,z0,z2,z1,z47,z4,z24,z5] E)))))
set_option maxRecDepth 100000 in
def S_57 : BT := (N (N (N (N (N (Q [6,z0,z2,z1,z47,z4,z3,z5]) [6,z0,z2,z1,z47,z4,z3,z115] (Q [6,z0,z2,z1,z47,z4,z3,z21])) [6,z0,z2,z1,z47,z4,z3,z158] (N (Q [6,z0,z2,z1,z47,z4,z3,z41]) [6,z0,z2,z1,z47,z4,z40,z5] (Q [6,z0,z2,z1,z47,z4,z34]))) [6,z0,z2,z1,z47,z33,z3,z5] (N (N (Q [6,z0,z2,z1,z47,z3,z27,z5]) [6,z0,z2,z1,z47,z3,z118,z5] (Q [6,z0,z2,z1,z47,z3,z8,z5])) [6,z0,z2,z1,z47,z3,z8,z41] (N (Q [6,z0,z2,z1,z47,z27,z5]) [6,z0,z2,z1,z47,z8,z5,z12] E))) [6,z0,z2,z1,3153680,z4,z3,z5] (N (N (N (Q [6,z0,z2,z1,3153700,z4,z3,z5]) [6,z0,z2,z1,3153712,z4,z3,z5] (Q [6,z0,z2,z1,z172,z46,z3,z5])) [6,z0,z2,z1,z172,z4,z3,z5] (N (Q [6,z0,z2,z1,z172,z3,z8,z5]) [6,z0,z2,z1,z172,z3,z38,z5] (Q [6,z0,z2,z1,z172,z3,z199,z5]))) [6,z0,z2,z1,z172,z3,z53,z5] (N (N (Q [6,z0,z2,z1,z107,z46,z3,z5]) [6,z0,z2,z1,z107,z4,z3,z5] (Q [6,z0,z2,z1,z107,z3,z8,z5])) [6,z0,z2,z1,z107,z3,z38,z5] (N (Q [6,z0,z2,z1,z107,z3,z85,z5]) [6,z0,z2,z1,3153726,z4,z3,z5] E)))) [6,z0,z2,z1,z102,z4,z29,z5] (N (N (N (N (Q [6,z0,z2,z1,z102,z4,z3,z5]) [6,z0,z2,z1,z102,z4,z3,z122] (Q [6,z0,z2,z1,z102,z4,z8,z5])) [6,z0,z2,z1,z102,z4,z30,z5] (N (Q [6,z0,z2,z1,z102,z4,z175,z5]) [6,z0,z2,z1,z102,z33,z3,z5] (Q [6,z0,z2,z1,z102,z44,z8,z5]))) [6,z0,z2,z1,z102,z3,z8,z5] (N (N (Q [6,z0,z2,z1,3153856,z4,z3,z5]) [6,z0,z2,z1,z494,z4,z3] (Q [6,z0,z2,z1,z494,z4,z3,z5])) [6,z0,z2,z1,3301157,z4,z3,z5] (N (Q [6,z0,z2,z1,3301237,z4,z3,z5]) [6,z0,z2,z1,z383,z4,z3,z5] E))) [6,z0,z2,z1,z46,z48,z3,z5] (N (N (N (Q [6,z0,z2,z1,z46,z4,z24,z5]) [6,z0,z2,z1,z46,z4,z3,z64] (Q [6,z0,z2,z1,z46,z4,z3,z34])) [6,z0,z2,z1,z46,z4,z3,z5] (N (Q [6,z0,z2,z1,z46,z4,z3,z21]) [6,z0,z2,z1,z46,z4,z3,z41] (Q [6,z0,z2,z1,z46,z4,z40,z5]))) [6,z0,z2,z1,z46,z33,z3,z5] (N (N (Q [6,z0,z2,z1,z46,z137,z3,z5]) [6,z0,z2,z1,z46,z159,z3,z5] (Q [6,z0,z2,z1,z46,z3,z27,z5])) [6,z0,z2,z1,3407934,z4,z3,z5] (N (Q [6,z0,z2,z1,3408420,z4,z3,z5]) [6,z0,z2,z1,3408646,z4,z3,z5] E)))))
set_option maxRecDepth 100000 in
def S_58 : BT := (N (N (N (N (N (Q [6,z0,z2,z1,z495,z4,z3,z21]) [6,z0,z2,z1,z278,z4,z24,z5] (Q [6,z0,z2,z1,z278,z4,z3,z5])) [6,z0,z2,z1,3410496,z4,z3,z5] (N (Q [6,z0,z2,z1,3411726,z4,z3,z5]) [6,z0,z2,z1,z121,z4,z3,z5] (Q [6,z0,z2,z1,z121,z3,z5]))) [6,z0,z2,z1,z121,z3,z5,z126] (N (N (Q [6,z0,z2,z1,3412736,z4,z3,z5]) [6,z0,z2,z1,z48,z48,z3,z5] (Q [6,z0,z2,z1,z48,z4,z3,z5])) [6,z0,z2,z1,z48,z496,z3,z5] (N (Q [6,z0,z2,z1,z48,z44,z3,z5]) [6,z0,z2,z1,z48,z29,z3,z5] E))) [6,z0,z2,z1,z48,z274,z3,z5] (N (N (N (Q [6,z0,z2,z1,z48,z3,z3,z5]) [6,z0,z2,z1,z48,z3,z20,z5] (Q [6,z0,z2,z1,z48,z3,z37,z5])) [6,z0,z2,z1,z48,z3,z49,z5] (N (Q [6,z0,z2,z1,z48,z3,z16,z5]) [6,z0,z2,z1,z48,z3,z497,z5] (Q [6,z0,z2,z1,z48,z3,z8,z5]))) [6,z0,z2,z1,z48,z3,z30,z5] (N (N (Q [6,z0,z2,z1,z48,z3,z198,z5]) [6,z0,z2,z1,z48,z3,z38,z5] (Q [6,z0,z2,z1,z48,z3,4169661,z5])) [6,z0,z2,z1,z48,z3,z53,z5] (N (Q [6,z0,z2,z1,z48,z3,z5]) [6,z0,z2,z1,z48,z3,z5,z5] E)))) [6,z0,z2,z1,z48,z3,z5,z31] (N (N (N (N (Q [6,z0,z2,z1,z48,z3,z5,z65]) [6,z0,z2,z1,z48,z3,z5,z42] (Q [6,z0,z2,z1,z48,z3,z5,z138])) [6,z0,z2,z1,z48,z3,z5,z52] (N (Q [6,z0,z2,z1,z48,z3,z5,z23]) [6,z0,z2,z1,z48,z3,z5,z218] (Q [6,z0,z2,z1,z48,z3,z5,z223]))) [6,z0,z2,z1,z48,z3,z5,z12] (N (N (Q [6,z0,z2,z1,z48,z3,z5,z177]) [6,z0,z2,z1,z48,z3,z65] (Q [6,z0,z2,z1,3413264,z4,z3,z5])) [6,z0,z2,z1,z162,z4,z3,z5] (N (Q [6,z0,z2,z1,z162,z3,z5]) [6,z0,z2,z1,z162,z3,z5,z174] E))) [6,z0,z2,z1,3413782,z4,z3,z5] (N (N (N (Q [6,z0,z2,z1,z156,z4,z3,z5]) [6,z0,z2,z1,z156,z3,z5] (Q [6,z0,z2,z1,z156,z3,z5,z31])) [6,z0,z2,z1,z156,z3,z5,z42] (N (Q [6,z0,z2,z1,z156,z3,z5,z138]) [6,z0,z2,z1,z195,z4,z3,z5] (Q [6,z0,z2,z1,z195,z4,z3,z41]))) [6,z0,z2,z1,z195,z4,z40,z5] (N (N (Q [6,z0,z2,z1,z195,z3,z8,z5]) [6,z0,z2,z1,z195,z8,z5,z12] (Q [6,z0,z2,z1,3415814,z4,z3,z5])) [6,z0,z2,z1,z103,z4,z3,z34] (N (Q [6,z0,z2,z1,z103,z4,z3,z5]) [6,z0,z2,z1,z103,z3,z8,z5] E)))))
set_option maxRecDepth 100000 in
def S_59 : BT := (N (N (N (N (N (Q [6,z0,z2,z1,z147,z4,z3,z5]) [6,z0,z2,z1,z147,z3,z37,z5] (Q [6,z0,z2,z1,z147,z3,z5])) [6,z0,z2,z1,z147,z3,z5,z42] (N (Q [6,z0,z2,z1,z147,z3,z5,z12]) [6,z0,z2,z1,z147,z3,z5,z177] (Q [6,z0,z2,z1,z205,z4,z3,z5]))) [6,z0,z2,z1,z205,z3,z16,z5] (N (N (Q [6,z0,z2,z1,z205,z3,z5]) [6,z0,z2,z1,z205,z3,z5,z42] (Q [6,z0,z2,z1,z205,z3,z5,z218])) [6,z0,z2,z1,z4,z4,z24,z5] (N (Q [6,z0,z2,z1,z4,z4,z3,z34]) [6,z0,z2,z1,z4,z4,z3,z5] E))) [6,z0,z2,z1,z4,z4,z3,z21] (N (N (N (Q [6,z0,z2,z1,z4,z4,z3,z41]) [6,z0,z2,z1,z4,z4,z40,z5] (Q [6,z0,z2,z1,z4,3415871,z3,z5])) [6,z0,z2,z1,z4,z33,z3,z5] (N (Q [6,z0,z2,z1,z4,z33,z3,z21]) [6,z0,z2,z1,z4,3415935,z3,z5] (Q [6,z0,z2,z1,z4,3415998,z3,z5]))) [6,z0,z2,z1,z4,3415999,z3,z5] (N (N (Q [6,z0,z2,z1,z4,3416062,z3,z5]) [6,z0,z2,z1,z4,z114,z3,z5] (Q [6,z0,z2,z1,z4,z114,z3,z12])) [6,z0,z2,z1,z4,3424126,z3,z5] (N (Q [6,z0,z2,z1,z4,z250,z3,z5]) [6,z0,z2,z1,z4,3432448,z3,z5] E)))) [6,z0,z2,z1,z4,z498,z3,z5] (N (N (N (N (Q [6,z0,z2,z1,z4,z499,z3,z5]) [6,z0,z2,z1,z4,3440446,z3,z5] (Q [6,z0,z2,z1,z4,3440454,z3,z5])) [6,z0,z2,z1,z4,z137,z3,z5] (N (Q [6,z0,z2,z1,z4,3440639,z3,z5]) [6,z0,z2,z1,z4,3465216,z3,z5] (Q [6,z0,z2,z1,z4,z242,z3,z5]))) [6,z0,z2,z1,z4,3473278,z3,z5] (N (N (Q [6,z0,z2,z1,z4,3473407,z3,z5]) [6,z0,z2,z1,z4,z311,z3,z5] (Q [6,z0,z2,z1,z4,3546943,z3,z5])) [6,z0,z2,z1,z4,3555328,z3,z5] (N (Q [6,z0,z2,z1,z4,3555877,z3,z5]) [6,z0,z2,z1,z4,z150,z3,z5] E))) [6,z0,z2,z1,z4,z168,z3,z5] (N (N (N (Q [6,z0,z2,z1,z4,3563391,z3,z5]) [6,z0,z2,z1,z4,z384,z3,z5] (Q [6,z0,z2,z1,z4,z94,z29,z3])) [6,z0,z2,z1,z4,z94,z3,z5] (N (Q [6,z0,z2,z1,z4,z94,z3,z31]) [6,z0,z2,z1,z4,z94,z3,z23] (Q [6,z0,z2,z1,z4,z94,z3,z88]))) [6,z0,z2,z1,z4,z120,z3,z5] (N (N (Q [6,z0,z2,z1,z4,z120,z40,z5]) [6,z0,z2,z1,z4,3600239,z3,z5] (Q [6,z0,z2,z1,z4,3601205,z3,z5])) [6,z0,z2,z1,z4,z496,z3,z5] (N (Q [6,z0,z2,z1,z4,3604224,z3,z5]) [6,z0,z2,z1,z4,z159,z3,z5] E)))))
set_option maxRecDepth 100000 in
def S_60 : BT := (N (N (N (N (N (Q [6,z0,z2,z1,z4,3604288,z3,z5]) [6,z0,z2,z1,z4,z255,z3,z5] (Q [6,z0,z2,z1,z4,z255,z3,z41])) [6,z0,z2,z1,z4,z317,z3,z5] (N (Q [6,z0,z2,z1,z4,z44,z24,z5]) [6,z0,z2,z1,z4,z44,z76,z5] (Q [6,z0,z2,z1,z4,z44,z3,z34]))) [6,z0,z2,z1,z4,z44,z3,z5] (N (N (Q [6,z0,z2,z1,z4,z44,z3,z21]) [6,z0,z2,z1,z4,z44,z3,z41] (Q [6,z0,z2,z1,z4,z44,z3,z122])) [6,z0,z2,z1,z4,z44,z40,z5] (N (Q [6,z0,z2,z1,z4,3604479,z3,z5]) [6,z0,z2,z1,z4,3628863,z3,z5] E))) [6,z0,z2,z1,z4,3661824,z3,z5] (N (N (N (Q [6,z0,z2,z1,z4,z500,z3,z5]) [6,z0,z2,z1,z4,z500,z5] (Q [6,z0,z2,z1,z4,3665791,z3,z5])) [6,z0,z2,z1,z4,3669822,z3,z5] (N (Q [6,z0,z2,z1,z4,z236,z3,z5]) [6,z0,z2,z1,z4,3669887,z3,z5] (Q [6,z0,z2,z1,z4,3670015,z3,z5]))) [6,z0,z2,z1,z4,z29,z24,z5] (N (N (Q [6,z0,z2,z1,z4,z29,z3,z34]) [6,z0,z2,z1,z4,z29,z3,z51] (Q [6,z0,z2,z1,z4,z29,z3,z5])) [6,z0,z2,z1,z4,z29,z3,z21] (N (Q [6,z0,z2,z1,z4,z29,z3,z135]) [6,z0,z2,z1,z4,z29,z3,z95] E)))) [6,z0,z2,z1,z4,z29,z3,z41] (N (N (N (N (Q [6,z0,z2,z1,z4,z29,z3,z12]) [6,z0,z2,z1,z4,z29,z136,z5] (Q [6,z0,z2,z1,z4,z29,z155,z5])) [6,z0,z2,z1,z4,z29,z37,z12] (N (Q [6,z0,z2,z1,z4,z29,z40,z5]) [6,z0,z2,z1,z4,z29,z8,z12] (Q [6,z0,z2,z1,z4,z29,z41]))) [6,z0,z2,z1,z4,3670208,z3,z5] (N (N (Q [6,z0,z2,z1,z4,3670528,z3,z5]) [6,z0,z2,z1,z4,z301,z3,z5] (Q [6,z0,z2,z1,z4,z314,z3,z5])) [6,z0,z2,z1,z4,z314,z5] (N (Q [6,z0,z2,z1,z4,z24,z24,z5]) [6,z0,z2,z1,z4,z24,z3,z5] E))) [6,z0,z2,z1,z4,z24,z3,z21] (N (N (N (Q [6,z0,z2,z1,z4,z24,z3,z12]) [6,z0,z2,z1,z4,z24,z20,z5] (Q [6,z0,z2,z1,z4,z24,z501,z5])) [6,z0,z2,z1,z4,z24,z37,z5] (N (Q [6,z0,z2,z1,z4,z24,z16,z5]) [6,z0,z2,z1,z4,z24,z50,z5] (Q [6,z0,z2,z1,z4,z24,z8,z5]))) [6,z0,z2,z1,z4,z24,z62,z5] (N (N (Q [6,z0,z2,z1,z4,z24,z30,z5]) [6,z0,z2,z1,z4,z24,z38,z5] (Q [6,z0,z2,z1,z4,z24,z5])) [6,z0,z2,z1,z4,z24,z5,z5] (N (Q [6,z0,z2,z1,z4,z24,z5,z21]) [6,z0,z2,z1,z4,z24,z5,z31] E)))))
set_option maxRecDepth 100000 in
def S_61 : BT := (N (N (N (N (N (Q [6,z0,z2,z1,z4,z24,z5,z138]) [6,z0,z2,z1,z4,z24,z5,z23] (Q [6,z0,z2,z1,z4,z24,z5,z88])) [6,z0,z2,z1,z4,z24,z5,z12] (N (Q [6,z0,z2,z1,z4,z24,z5,z217]) [6,z0,z2,z1,z4,z24,z21] (Q [6,z0,z2,z1,z4,z24,z21,z31]))) [6,z0,z2,z1,z4,z24,z31,z12] (N (N (Q [6,z0,z2,z1,z4,z24,z12]) [6,z0,z2,z1,z4,3674240,z3,z5] (Q [6,z0,z2,z1,z4,3674880,z3,z5])) [6,z0,z2,z1,z4,3674932,z3,z5] (N (Q [6,z0,z2,z1,z4,z274,z3,z5]) [6,z0,z2,z1,z4,z234,z3,z5] E))) [6,z0,z2,z1,z4,z234,z136,z5] (N (N (N (Q [6,z0,z2,z1,z4,3675536,z3,z5]) [6,z0,z2,z1,z4,3675584,z3,z5] (Q [6,z0,z2,z1,z4,3676032,z3,z5])) [6,z0,z2,z1,z4,3676096,z3,z5] (N (Q [6,z0,z2,z1,z4,z133,z3,z5]) [6,z0,z2,z1,z4,z133,z5] (Q [6,z0,z2,z1,z4,z133,z5,z31]))) [6,z0,z2,z1,z4,z133,z5,z42] (N (N (Q [6,z0,z2,z1,z4,z133,z5,z138]) [6,z0,z2,z1,z4,z63,z3,z5] (Q [6,z0,z2,z1,z4,z63,z3,z41])) [6,z0,z2,z1,z4,z63,z3,z12] (N (Q [6,z0,z2,z1,z4,z63,z5]) [6,z0,z2,z1,z4,z63,z41] E)))) [6,z0,z2,z1,z4,z76,z3,z5] (N (N (N (N (Q [6,z0,z2,z1,z4,z76,z5]) [6,z0,z2,z1,z4,z76,z5,z31] (Q [6,z0,z2,z1,z4,z76,z5,z23])) [6,z0,z2,z1,z4,z76,z5,z88] (N (Q [6,z0,z2,z1,z4,z79,z3,z5]) [6,z0,z2,z1,z4,z79,z5] (Q [6,z0,z2,z1,z4,3678132,z3,z5]))) [6,z0,z2,z1,z4,3678140,z3,z5] (N (N (Q [6,z0,z2,z1,z4,z3,z3,z34]) [6,z0,z2,z1,z4,z3,z3,z5] (Q [6,z0,z2,z1,z4,z3,z3,z21])) [6,z0,z2,z1,z4,z3,z3,z41] (N (Q [6,z0,z2,z1,z4,z3,z502,z5]) [6,z0,z2,z1,z4,z3,3678150,z5] E))) [6,z0,z2,z1,z4,z3,z191,z5] (N (N (N (Q [6,z0,z2,z1,z4,z3,3678180,z5]) [6,z0,z2,z1,z4,z3,3678191,z5] (Q [6,z0,z2,z1,z4,z3,z152,z5])) [6,z0,z2,z1,z4,z3,z187,z5] (N (Q [6,z0,z2,z1,z4,z3,3678197,z5]) [6,z0,z2,z1,z4,z3,3678204,z5] (Q [6,z0,z2,z1,z4,z3,3678206,z5]))) [6,z0,z2,z1,z4,z3,z148,z5] (N (N (Q [6,z0,z2,z1,z4,z3,3694532,z5]) [6,z0,z2,z1,z4,z3,z503,z5] (Q [6,z0,z2,z1,z4,z3,z184,z5])) [6,z0,z2,z1,z4,z3,z184,z95] (N (Q [6,z0,z2,z1,z4,z3,z184,z12]) [6,z0,z2,z1,z4,z3,3740048,z5] E)))))
set_option maxRecDepth 100000 in
def S_62 : BT := (N (N (N (N (N (Q [6,z0,z2,z1,z4,z3,z505,z5]) [6,z0,z2,z1,z4,z3,z20,z34] (Q [6,z0,z2,z1,z4,z3,z20,z5])) [6,z0,z2,z1,z4,z3,z20,z21] (N (Q [6,z0,z2,z1,z4,z3,z20,z207]) [6,z0,z2,z1,z4,z3,z20,z41] (Q [6,z0,z2,z1,z4,z3,z337,z5]))) [6,z0,z2,z1,z4,z3,z506,z5] (N (N (Q [6,z0,z2,z1,z4,z3,3741584,z5]) [6,z0,z2,z1,z4,z3,3741620,z5] (Q [6,z0,z2,z1,z4,z3,3741654,z5])) [6,z0,z2,z1,z4,z3,3743632,z5] (N (Q [6,z0,z2,z1,z4,z3,3743680,z5]) [6,z0,z2,z1,z4,z3,z136,z5] E))) [6,z0,z2,z1,z4,z3,z251,z5] (N (N (N (Q [6,z0,z2,z1,z4,z3,z507,z5]) [6,z0,z2,z1,z4,z3,z508,z5] (Q [6,z0,z2,z1,z4,z3,3817472,z5])) [6,z0,z2,z1,z4,z3,3818021,z5] (N (Q [6,z0,z2,z1,z4,z3,z149,z5]) [6,z0,z2,z1,z4,z3,z167,z5] (Q [6,z0,z2,z1,z4,z3,3825653,z5]))) [6,z0,z2,z1,z4,z3,z385,z5] (N (N (Q [6,z0,z2,z1,z4,z3,z386,z5]) [6,z0,z2,z1,z4,z3,z295,z5] (Q [6,z0,z2,z1,z4,z3,3866624,z5])) [6,z0,z2,z1,z4,z3,3870897,z5] (N (Q [6,z0,z2,z1,z4,z3,3872177,z5]) [6,z0,z2,z1,z4,z3,3874737,z5] E)))) [6,z0,z2,z1,z4,z3,3874741,z5] (N (N (N (N (Q [6,z0,z2,z1,z4,z3,3874752,z5]) [6,z0,z2,z1,z4,z3,z277,z5] (Q [6,z0,z2,z1,z4,z3,3874805,z5])) [6,z0,z2,z1,z4,z3,z243,z5] (N (Q [6,z0,z2,z1,z4,z3,z243,z12]) [6,z0,z2,z1,z4,z3,3885669,z5] (Q [6,z0,z2,z1,z4,z3,z261,z5]))) [6,z0,z2,z1,z4,z3,3888528,z5] (N (N (Q [6,z0,z2,z1,z4,z3,z262,z5]) [6,z0,z2,z1,z4,z3,z501,z5] (Q [6,z0,z2,z1,z4,z3,3890232,z5])) [6,z0,z2,z1,z4,z3,3890304,z5] (N (Q [6,z0,z2,z1,z4,z3,3890353,z5]) [6,z0,z2,z1,z4,z3,3890944,z5] E))) [6,z0,z2,z1,z4,z3,3890996,z5] (N (N (N (Q [6,z0,z2,z1,z4,z3,z279,z5]) [6,z0,z2,z1,z4,z3,z279,z41] (Q [6,z0,z2,z1,z4,z3,z509,z5])) [6,z0,z2,z1,z4,z3,z155,z5] (N (Q [6,z0,z2,z1,z4,z3,3891137,z5]) [6,z0,z2,z1,z4,z3,3891173,z5] (Q [6,z0,z2,z1,z4,z3,z481,z5]))) [6,z0,z2,z1,z4,z3,z485,z5] (N (N (Q [6,z0,z2,z1,z4,z3,z37,z34]) [6,z0,z2,z1,z4,z3,z37,z5] (Q [6,z0,z2,z1,z4,z3,z37,z21])) [6,z0,z2,z1,z4,z3,z37,z41] (N (Q [6,z0,z2,z1,z4,z3,3891197,z5]) [6,z0,z2,z1,z4,z3,3891199,z5] E)))))
set_option maxRecDepth 100000 in
def S_63 : BT := (N (N (N (N (N (Q [6,z0,z2,z1,z4,z3,z64,z42]) [6,z0,z2,z1,z4,z3,z64,z12] (Q [6,z0,z2,z1,z4,z3,z387,z5])) [6,z0,z2,z1,z4,z3,z227,z5] (N (Q [6,z0,z2,z1,z4,z3,z389,z5]) [6,z0,z2,z1,z4,z3,z390,z5] (Q [6,z0,z2,z1,z4,z3,z391,z5]))) [6,z0,z2,z1,z4,z3,z392,z5] (N (N (Q [6,z0,z2,z1,z4,z3,z16,z34]) [6,z0,z2,z1,z4,z3,z16,z74] (Q [6,z0,z2,z1,z4,z3,z16,z5])) [6,z0,z2,z1,z4,z3,z16,z21] (N (Q [6,z0,z2,z1,z4,z3,z16,z41]) [6,z0,z2,z1,z4,z3,z393,z5] E))) [6,z0,z2,z1,z4,z3,z394,z5] (N (N (N (Q [6,z0,z2,z1,z4,z3,z129,z5]) [6,z0,z2,z1,z4,z3,z395,z5] (Q [6,z0,z2,z1,z4,z3,3923968,z5])) [6,z0,z2,z1,z4,z3,z510,z5] (N (Q [6,z0,z2,z1,z4,z3,3929489,z5]) [6,z0,z2,z1,z4,z3,z358,z5] (Q [6,z0,z2,z1,z4,z3,3930101,z5]))) [6,z0,z2,z1,z4,z3,3932096,z5] (N (N (Q [6,z0,z2,z1,z4,z3,z192,z5]) [6,z0,z2,z1,z4,z3,3932113,z5] (Q [6,z0,z2,z1,z4,z3,3932149,z5])) [6,z0,z2,z1,z4,z3,3932157,z5] (N (Q [6,z0,z2,z1,z4,z3,3932159,z5]) [6,z0,z2,z1,z4,z3,z111,z5] E)))) [6,z0,z2,z1,z4,z3,z111,z12] (N (N (N (N (Q [6,z0,z2,z1,z4,z3,3934766,z5]) [6,z0,z2,z1,z4,z3,z303,z5] (Q [6,z0,z2,z1,z4,z3,3937152,z5])) [6,z0,z2,z1,z4,z3,3937204,z5] (N (Q [6,z0,z2,z1,z4,z3,z27,z5]) [6,z0,z2,z1,z4,z3,z27,z12] (Q [6,z0,z2,z1,z4,z3,z50,z5]))) [6,z0,z2,z1,z4,z3,z118,z5] (N (N (Q [6,z0,z2,z1,z4,z3,z40,z5]) [6,z0,z2,z1,z4,z3,3940294,z5] (Q [6,z0,z2,z1,z4,z3,z204,z5])) [6,z0,z2,z1,z4,z3,z497,z5] (N (Q [6,z0,z2,z1,z4,z3,z8,z34]) [6,z0,z2,z1,z4,z3,z8,z5] E))) [6,z0,z2,z1,z4,z3,z8,z21] (N (N (N (Q [6,z0,z2,z1,z4,z3,z8,z41]) [6,z0,z2,z1,z4,z3,3940351,z5] (Q [6,z0,z2,z1,z4,z3,z511,z5])) [6,z0,z2,z1,z4,z3,3956736,z5] (N (Q [6,z0,z2,z1,z4,z3,z512,z5]) [6,z0,z2,z1,z4,z3,z353,z5] (Q [6,z0,z2,z1,z4,z3,z208,z5]))) [6,z0,z2,z1,z4,z3,3964926,z5] (N (N (Q [6,z0,z2,z1,z4,z3,3964927,z5]) [6,z0,z2,z1,z4,z3,3997646,z5] (Q [6,z0,z2,z1,z4,z3,3997696,z5])) [6,z0,z2,z1,z4,z3,z513,z5] (N (Q [6,z0,z2,z1,z4,z3,z359,z5]) [6,z0,z2,z1,z4,z3,z222,z5] E)))))
set_option maxRecDepth 100000 in
def S_64 : BT := (N (N (N (N (N (Q [6,z0,z2,z1,z4,z3,4005887,z5]) [6,z0,z2,z1,z4,z3,z329,z5] (Q [6,z0,z2,z1,z4,z3,4022272,z5])) [6,z0,z2,z1,z4,z3,z514,z5] (N (Q [6,z0,z2,z1,z4,z3,z515,z5]) [6,z0,z2,z1,z4,z3,4030422,z5] (Q [6,z0,z2,z1,z4,z3,4030462,z5]))) [6,z0,z2,z1,z4,z3,4030463,z5] (N (N (Q [6,z0,z2,z1,z4,z3,4063198,z5]) [6,z0,z2,z1,z4,z3,4087727,z5] (Q [6,z0,z2,z1,z4,z3,4087743,z5])) [6,z0,z2,z1,z4,z3,4087791,z5] (N (Q [6,z0,z2,z1,z4,z3,4087807,z5]) [6,z0,z2,z1,z4,z3,z34] E))) [6,z0,z2,z1,z4,z3,z34,z34] (N (N (N (Q [6,z0,z2,z1,z4,z3,z34,z62]) [6,z0,z2,z1,z4,z3,z34,z516] (Q [6,z0,z2,z1,z4,z3,z34,z51])) [6,z0,z2,z1,z4,z3,z34,z30] (N (Q [6,z0,z2,z1,z4,z3,z34,z175]) [6,z0,z2,z1,z4,z3,z34,z38] (Q [6,z0,z2,z1,z4,z3,z34,z5]))) [6,z0,z2,z1,z4,z3,z34,z31] (N (N (Q [6,z0,z2,z1,z4,z3,z34,z42]) [6,z0,z2,z1,z4,z3,z34,z23] (Q [6,z0,z2,z1,z4,z3,z34,z12])) [6,z0,z2,z1,z4,z3,z34,z217] (N (Q [6,z0,z2,z1,z4,z3,z34,z66]) [6,z0,z2,z1,z4,z3,z62,z5] E)))) [6,z0,z2,z1,z4,z3,z62,z12] (N (N (N (N (Q [6,z0,z2,z1,z4,z3,4125605,z5]) [6,z0,z2,z1,z4,z3,4127727,z5] (Q [6,z0,z2,z1,z4,z3,4128558,z5])) [6,z0,z2,z1,z4,z3,z516,z5] (N (Q [6,z0,z2,z1,z4,z3,4128623,z5]) [6,z0,z2,z1,z4,z3,z517,z5] (Q [6,z0,z2,z1,z4,z3,z51,z5]))) [6,z0,z2,z1,z4,z3,z51,z31] (N (N (Q [6,z0,z2,z1,z4,z3,z51,z23]) [6,z0,z2,z1,z4,z3,4128741,z5] (Q [6,z0,z2,z1,z4,z3,4128750,z5])) [6,z0,z2,z1,z4,z3,z30,z5] (N (Q [6,z0,z2,z1,z4,z3,z30,z269]) [6,z0,z2,z1,z4,z3,z30,z21] E))) [6,z0,z2,z1,z4,z3,z30,z41] (N (N (N (Q [6,z0,z2,z1,z4,z3,4128766,z5]) [6,z0,z2,z1,z4,z3,z175,z5] (Q [6,z0,z2,z1,z4,z3,z518])) [6,z0,z2,z1,z4,z3,z518,z5] (N (Q [6,z0,z2,z1,z4,z3,4133041,z5]) [6,z0,z2,z1,z4,z3,z519,z5] (Q [6,z0,z2,z1,z4,z3,z253,z5]))) [6,z0,z2,z1,z4,z3,4136959,z5] (N (N (Q [6,z0,z2,z1,z4,z3,z77]) [6,z0,z2,z1,z4,z3,z77,z5] (Q [6,z0,z2,z1,z4,z3,z77,z23])) [6,z0,z2,z1,z4,z3,z77,z12] (N (Q [6,z0,z2,z1,z4,z3,4147759,z5]) [6,z0,z2,z1,z4,z3,z198,z5] E)))))
set_option maxRecDepth 100000 in
def S_65 : BT := (N (N (N (N (N (Q [6,z0,z2,z1,z4,z3,4152505,z5]) [6,z0,z2,z1,z4,z3,z61,z5] (Q [6,z0,z2,z1,z4,z3,z61,z12])) [6,z0,z2,z1,z4,z3,4153151,z5] (N (Q [6,z0,z2,z1,z4,z3,4153216,z5]) [6,z0,z2,z1,z4,z3,4153269,z5] (Q [6,z0,z2,z1,z4,z3,4153277,z5]))) [6,z0,z2,z1,z4,z3,4153278,z5] (N (N (Q [6,z0,z2,z1,z4,z3,z38,z74]) [6,z0,z2,z1,z4,z3,z38,z5] (Q [6,z0,z2,z1,z4,z3,z38,z270])) [6,z0,z2,z1,z4,z3,z38,z21] (N (Q [6,z0,z2,z1,z4,z3,z38,z41]) [6,z0,z2,z1,z4,z3,4153280,z5] E))) [6,z0,z2,z1,z4,z3,z520,z5] (N (N (N (Q [6,z0,z2,z1,z4,z3,4153342,z5]) [6,z0,z2,z1,z4,z3,z199,z5] (Q [6,z0,z2,z1,z4,z3,4159479,z5])) [6,z0,z2,z1,z4,z3,4161527,z5] (N (Q [6,z0,z2,z1,z4,z3,4161535,z5]) [6,z0,z2,z1,z4,z3,z74] (Q [6,z0,z2,z1,z4,z3,z74,z85]))) [6,z0,z2,z1,z4,z3,z74,z5] (N (N (Q [6,z0,z2,z1,z4,z3,z396,z5]) [6,z0,z2,z1,z4,z3,z289,z5] (Q [6,z0,z2,z1,z4,z3,z397,z5])) [6,z0,z2,z1,z4,z3,z85,z5] (N (Q [6,z0,z2,z1,z4,z3,z398,z5]) [6,z0,z2,z1,z4,z3,z5] E)))) [6,z0,z2,z1,z4,z3,z5,z5] (N (N (N (N (Q [6,z0,z2,z1,z4,z3,z5,4186113]) [6,z0,z2,z1,z4,z3,z5,4186118] (Q [6,z0,z2,z1,z4,z3,z5,z269])) [6,z0,z2,z1,z4,z3,z5,4186145] (N (Q [6,z0,z2,z1,z4,z3,z5,4186159]) [6,z0,z2,z1,z4,z3,z5,4186165] (Q [6,z0,z2,z1,z4,z3,z5,4186174]))) [6,z0,z2,z1,z4,z3,z5,z185] (N (N (Q [6,z0,z2,z1,z4,z3,z5,z270]) [6,z0,z2,z1,z4,z3,z5,4186177] (Q [6,z0,z2,z1,z4,z3,z5,4186178])) [6,z0,z2,z1,z4,z3,z5,4186240] (N (Q [6,z0,z2,z1,z4,z3,z5,4186241]) [6,z0,z2,z1,z4,z3,z5,4186304] E))) [6,z0,z2,z1,z4,z3,z5,z220] (N (N (N (Q [6,z0,z2,z1,z4,z3,z5,4186367]) [6,z0,z2,z1,z4,z3,z5,z265] (Q [6,z0,z2,z1,z4,z3,z5,z127])) [6,z0,z2,z1,z4,z3,z5,z521] (N (Q [6,z0,z2,z1,z4,z3,z5,z244]) [6,z0,z2,z1,z4,z3,z5,4186694] (Q [6,z0,z2,z1,z4,z3,z5,z352]))) [6,z0,z2,z1,z4,z3,z5,4186886] (N (N (Q [6,z0,z2,z1,z4,z3,z5,z229]) [6,z0,z2,z1,z4,z3,z5,z128] (Q [6,z0,z2,z1,z4,z3,z5,4187007])) [6,z0,z2,z1,z4,z3,z5,4187079] (N (Q [6,z0,z2,z1,z4,z3,z5,z115]) [6,z0,z2,z1,z4,z3,z5,4188717] E)))))
set_option maxRecDepth 100000 in
def S_66 : BT := (N (N (N (N (N (Q [6,z0,z2,z1,z4,z3,z5,4188719]) [6,z0,z2,z1,z4,z3,z5,z21] (Q [6,z0,z2,z1,z4,z3,z5,4188773])) [6,z0,z2,z1,z4,z3,z5,4188782] (N (Q [6,z0,z2,z1,z4,z3,z5,z31]) [6,z0,z2,z1,z4,z3,z5,4188799] (Q [6,z0,z2,z1,z4,z3,z5,4188911]))) [6,z0,z2,z1,z4,z3,z5,4189039] (N (N (Q [6,z0,z2,z1,z4,z3,z5,4190030]) [6,z0,z2,z1,z4,z3,z5,4190159] (Q [6,z0,z2,z1,z4,z3,z5,z89])) [6,z0,z2,z1,z4,z3,z5,4190336] (N (Q [6,z0,z2,z1,z4,z3,z5,z126]) [6,z0,z2,z1,z4,z3,z5,4190608] E))) [6,z0,z2,z1,z4,z3,z5,z461] (N (N (N (Q [6,z0,z2,z1,z4,z3,z5,z158]) [6,z0,z2,z1,z4,z3,z5,z65] (Q [6,z0,z2,z1,z4,z3,z5,4191029])) [6,z0,z2,z1,z4,z3,z5,z135] (N (Q [6,z0,z2,z1,z4,z3,z5,4191141]) [6,z0,z2,z1,z4,z3,z5,4191153] (Q [6,z0,z2,z1,z4,z3,z5,4191156]))) [6,z0,z2,z1,z4,z3,z5,z42] (N (N (Q [6,z0,z2,z1,z4,z3,z5,4191167]) [6,z0,z2,z1,z4,z3,z5,4191221] (Q [6,z0,z2,z1,z4,z3,z5,4191223])) [6,z0,z2,z1,z4,z3,z5,z207] (N (Q [6,z0,z2,z1,z4,z3,z5,4191616]) [6,z0,z2,z1,z4,z3,z5,z95] E)))) [6,z0,z2,z1,z4,z3,z5,z174] (N (N (N (N (Q [6,z0,z2,z1,z4,z3,z5,4191697]) [6,z0,z2,z1,z4,z3,z5,4191743] (Q [6,z0,z2,z1,z4,z3,z5,4192181])) [6,z0,z2,z1,z4,z3,z5,4192191] (N (Q [6,z0,z2,z1,z4,z3,z5,4192214]) [6,z0,z2,z1,z4,z3,z5,4192215] (Q [6,z0,z2,z1,z4,z3,z5,4192255]))) [6,z0,z2,z1,z4,z3,z5,4193023] (N (N (Q [6,z0,z2,z1,z4,z3,z5,z468]) [6,z0,z2,z1,z4,z3,z5,4193151] (Q [6,z0,z2,z1,z4,z3,z5,4193213])) [6,z0,z2,z1,z4,z3,z5,4193215] (N (Q [6,z0,z2,z1,z4,z3,z5,z477]) [6,z0,z2,z1,z4,z3,z5,4193263] E))) [6,z0,z2,z1,z4,z3,z5,z522] (N (N (N (Q [6,z0,z2,z1,z4,z3,z5,z138]) [6,z0,z2,z1,z4,z3,z5,z41] (Q [6,z0,z2,z1,z4,z3,z5,4194094])) [6,z0,z2,z1,z4,z3,z5,z523] (N (Q [6,z0,z2,z1,z4,z3,z5,z524]) [6,z0,z2,z1,z4,z3,z5,z23] (Q [6,z0,z2,z1,z4,z3,z5,4194111]))) [6,z0,z2,z1,z4,z3,z5,z122] (N (N (Q [6,z0,z2,z1,z4,z3,z5,z525]) [6,z0,z2,z1,z4,z3,z5,z241] (Q [6,z0,z2,z1,z4,z3,z5,z88])) [6,z0,z2,z1,z4,z3,z5,4194176] (N (Q [6,z0,z2,z1,z4,z3,z5,z526]) [6,z0,z2,z1,z4,z3,z5,z218] E)))))
set_option maxRecDepth 100000 in
def S_67 : BT := (N (N (N (N (N (Q [6,z0,z2,z1,z4,z3,z5,z223]) [6,z0,z2,z1,z4,z3,z5,z12] (Q [6,z0,z2,z1,z4,z3,z5,4194241])) [6,z0,z2,z1,z4,z3,z5,4194246] (N (Q [6,z0,z2,z1,z4,z3,z5,4194247]) [6,z0,z2,z1,z4,z3,z5,4194256] (Q [6,z0,z2,z1,z4,z3,z5,4194277]))) [6,z0,z2,z1,z4,z3,z5,4194286] (N (N (Q [6,z0,z2,z1,z4,z3,z5,z217]) [6,z0,z2,z1,z4,z3,z5,4194289] (Q [6,z0,z2,z1,z4,z3,z5,4194292])) [6,z0,z2,z1,z4,z3,z5,z177] (N (Q [6,z0,z2,z1,z4,z3,z5,4194301]) [6,z0,z2,z1,z4,z3,z5,z196] E))) [6,z0,z2,z1,z4,z3,z5,z66] (N (N (N (Q [6,z0,z2,z1,z4,z3,z269]) [6,z0,z2,z1,z4,z3,z185,z12] (Q [6,z0,z2,z1,z4,z3,z270])) [6,z0,z2,z1,z4,z3,z220,z23] (N (Q [6,z0,z2,z1,z4,z3,z265]) [6,z0,z2,z1,z4,z3,z127] (Q [6,z0,z2,z1,z4,z3,z521]))) [6,z0,z2,z1,z4,z3,z244,z12] (N (N (Q [6,z0,z2,z1,z4,z3,z352]) [6,z0,z2,z1,z4,z3,z229] (Q [6,z0,z2,z1,z4,z3,z128,z52])) [6,z0,z2,z1,z4,z3,z128,z12] (N (Q [6,z0,z2,z1,z4,z3,z115]) [6,z0,z2,z1,z4,z3,z186,z42] E)))) [6,z0,z2,z1,z4,z3,z186,z12] (N (N (N (N (Q [6,z0,z2,z1,z4,z3,z21]) [6,z0,z2,z1,z4,z3,z21,z21] (Q [6,z0,z2,z1,z4,z3,z21,z31])) [6,z0,z2,z1,z4,z3,z21,z42] (N (Q [6,z0,z2,z1,z4,z3,z21,z174]) [6,z0,z2,z1,z4,z3,z21,z522] (Q [6,z0,z2,z1,z4,z3,z21,z23]))) [6,z0,z2,z1,z4,z3,z21,z241] (N (N (Q [6,z0,z2,z1,z4,z3,z21,z12]) [6,z0,z2,z1,z4,z3,z31,z135] (Q [6,z0,z2,z1,z4,z3,z31,z95])) [6,z0,z2,z1,z4,z3,z31,z41] (N (Q [6,z0,z2,z1,z4,z3,z31,z12]) [6,z0,z2,z1,z4,z3,z89] E))) [6,z0,z2,z1,z4,z3,z126,z23] (N (N (N (Q [6,z0,z2,z1,z4,z3,z158]) [6,z0,z2,z1,z4,z3,z65] (Q [6,z0,z2,z1,z4,z3,z65,z52])) [6,z0,z2,z1,z4,z3,z65,z12] (N (Q [6,z0,z2,z1,z4,z3,z135,z23]) [6,z0,z2,z1,z4,z3,z42,z41] (Q [6,z0,z2,z1,z4,z3,z42,z23]))) [6,z0,z2,z1,z4,z3,z207] (N (N (Q [6,z0,z2,z1,z4,z3,z95,z23]) [6,z0,z2,z1,z4,z3,z41] (Q [6,z0,z2,z1,z4,z3,z41,z41])) [6,z0,z2,z1,z4,z3,z41,z23] (N (Q [6,z0,z2,z1,z4,z3,z41,z525]) [6,z0,z2,z1,z4,z3,z41,z526] E)))))
set_option maxRecDepth 100000 in
def S_68 : BT := (N (N (N (N (N (Q [6,z0,z2,z1,z4,z3,z523]) [6,z0,z2,z1,z4,z3,z524] (Q [6,z0,z2,z1,z4,z3,z23,z12])) [6,z0,z2,z1,z4,z3,z23,z177] (N (Q [6,z0,z2,z1,z4,z3,z122]) [6,z0,z2,z1,z4,z3,z88,z12] (Q [6,z0,z2,z1,z4,z502,z5]))) [6,z0,z2,z1,z4,z191,z20,z5] (N (N (Q [6,z0,z2,z1,z4,z191,z5]) [6,z0,z2,z1,z4,z191,z5,z31] (Q [6,z0,z2,z1,z4,z152,z5])) [6,z0,z2,z1,z4,z187,z49,z5] (N (Q [6,z0,z2,z1,z4,z187,z5,z12]) [6,z0,z2,z1,z4,z148,z5,z12] E))) [6,z0,z2,z1,z4,z503,z5] (N (N (N (Q [6,z0,z2,z1,z4,z20,z40,z5]) [6,z0,z2,z1,z4,z136,z8,z5] (Q [6,z0,z2,z1,z4,z136,z30,z5])) [6,z0,z2,z1,z4,z251,z51,z5] (N (Q [6,z0,z2,z1,z4,z508,z5]) [6,z0,z2,z1,z4,z149,z5] (Q [6,z0,z2,z1,z4,z167,z5,z12]))) [6,z0,z2,z1,z4,z295,z5] (N (N (Q [6,z0,z2,z1,z4,z277,z8,z5]) [6,z0,z2,z1,z4,z155,z8,z5] (Q [6,z0,z2,z1,z4,z155,z30,z5])) [6,z0,z2,z1,z4,z37,z40,z5] (N (Q [6,z0,z2,z1,z4,z37,3981258,z5]) [6,z0,z2,z1,z4,z37,z51,z5] E)))) [6,z0,z2,z1,z4,z16,z40,z5] (N (N (N (N (Q [6,z0,z2,z1,z4,z192,z8,z5]) [6,z0,z2,z1,z4,z111,z40,z5] (Q [6,z0,z2,z1,z4,z111,z8,z12])) [6,z0,z2,z1,z4,z40,z40,z5] (N (Q [6,z0,z2,z1,z4,z40,z8,z5]) [6,z0,z2,z1,z4,z40,z30,z5] (Q [6,z0,z2,z1,z4,z40,z198,z5]))) [6,z0,z2,z1,z4,z40,z38,z5] (N (N (Q [6,z0,z2,z1,z4,z40,z520,z5]) [6,z0,z2,z1,z4,z40,z5] (Q [6,z0,z2,z1,z4,z40,z5,z5])) [6,z0,z2,z1,z4,z40,z5,z31] (N (Q [6,z0,z2,z1,z4,z40,z5,z42]) [6,z0,z2,z1,z4,z40,z5,z23] E))) [6,z0,z2,z1,z4,z40,z5,z12] (N (N (N (Q [6,z0,z2,z1,z4,z40,z23]) [6,z0,z2,z1,z4,z204,z5,z12] (Q [6,z0,z2,z1,z4,z8,z51,z5])) [6,z0,z2,z1,z4,z8,z5,z21] (N (Q [6,z0,z2,z1,z4,z8,z5,z12]) [6,z0,z2,z1,z4,z8,z21] (Q [6,z0,z2,z1,z4,z8,z31,z12]))) [6,z0,z2,z1,z4,z8,z41] (N (N (Q [6,z0,z2,z1,z4,z8,z23,z12]) [6,z0,z2,z1,z4,z511,z5] (Q [6,z0,z2,z1,z4,z353,z5])) [6,z0,z2,z1,z4,z34,z51] (N (Q [6,z0,z2,z1,z4,z34,z12]) [6,z0,z2,z1,z4,z51,z5] E)))))
set_option maxRecDepth 100000 in
def S_69 : BT := (N (N (N (N (N (Q [6,z0,z2,z1,z4,z30,z41]) [6,z0,z2,z1,z33,z33,z3,z5] (Q [6,z0,z2,z1,z33,z44,z3,z5])) [6,z0,z2,z1,z33,z29,z3,z5] (N (Q [6,z0,z2,z1,z33,z3,z3,z5]) [6,z0,z2,z1,z33,z3,z20,z5] (Q [6,z0,z2,z1,z33,z3,z37,z5]))) [6,z0,z2,z1,z33,z3,z16,z5] (N (N (Q [6,z0,z2,z1,z33,z3,z8,z5]) [6,z0,z2,z1,z33,z3,z30,z5] (Q [6,z0,z2,z1,z33,z3,z38,z5])) [6,z0,z2,z1,z33,z3,z199,z5] (N (Q [6,z0,z2,z1,z33,z3,z5]) [6,z0,z2,z1,z33,z3,z5,z5] E))) [6,z0,z2,z1,z33,z3,z5,z21] (N (N (N (Q [6,z0,z2,z1,z33,z3,z5,z31]) [6,z0,z2,z1,z33,z3,z5,z42] (Q [6,z0,z2,z1,z33,z3,z5,z174])) [6,z0,z2,z1,z33,z3,z5,z23] (N (Q [6,z0,z2,z1,z33,z3,z5,z241]) [6,z0,z2,z1,z33,z3,z5,z12] (Q [6,z0,z2,z1,z33,z3,z21]))) [6,z0,z2,z1,z114,z3,z5,z23] (N (N (Q [6,z0,z2,z1,z250,z3,z5]) [6,z0,z2,z1,z137,z3,z8,z5] (Q [6,z0,z2,z1,z137,z3,z38,z5])) [6,z0,z2,z1,z137,z3,z53,z5] (N (Q [6,z0,z2,z1,z311,z3,z5]) [6,z0,z2,z1,z150,z3,z5] E)))) [6,z0,z2,z1,z168,z3,z8,z5] (N (N (N (N (Q [6,z0,z2,z1,z168,z3,z5,z23]) [6,z0,z2,z1,z159,z3,z8,z5] (Q [6,z0,z2,z1,z159,z3,z38,z5])) [6,z0,z2,z1,z255,z3,z8,z5] (N (Q [6,z0,z2,z1,z44,z3,z27,z5]) [6,z0,z2,z1,z44,z3,z118,z5] (Q [6,z0,z2,z1,z44,z3,z8,z5]))) [6,z0,z2,z1,z44,z3,z222,z5] (N (N (Q [6,z0,z2,z1,z44,z3,z61,z5]) [6,z0,z2,z1,z44,z8,z5,z12] (Q [6,z0,z2,z1,z236,z3,z8,z5])) [6,z0,z2,z1,z29,z3,z27,z5] (N (Q [6,z0,z2,z1,z29,z3,z27,z12]) [6,z0,z2,z1,z24,z3,z50,z5] E))) [6,z0,z2,z1,z24,z50,z5] (N (N (N (Q [6,z0,z2,z1,z24,z50,z5,z31]) [6,z0,z2,z1,z63,z3,z27,z5] (Q [6,z0,z2,z1,z63,z3,z8,z5])) [6,z0,z2,z1,z63,z27,z5] (N (Q [6,z0,z2,z1,z63,z61,z5]) [6,z0,z2,z1,z3,z3,z27,z5] (Q [6,z0,z2,z1,z3,z20,z27,z5]))) [6,z0,z2,z1,z3,z261,z27,z5] (N (N (Q [6,z0,z2,z1,z3,z37,z27,z5]) [6,z0,z2,z1,z3,z16,z27,z5] (Q [6,z0,z2,z1,z3,z510,z5])) [6,z0,z2,z1,z3,z111,z27,z5] (N (Q [6,z0,z2,z1,z3,z27,z27,z5]) [6,z0,z2,z1,z3,z27,z8,z5] E)))))
set_option maxRecDepth 100000 in
def S_70 : BT := (N (N (N (N (N (Q [6,z0,z2,z1,z3,z27,z517,z5]) [6,z0,z2,z1,z3,z27,z30,z5] (Q [6,z0,z2,z1,z3,z27,z38,z5])) [6,z0,z2,z1,z3,z27,z5] (N (Q [6,z0,z2,z1,z3,z27,z5,z5]) [6,z0,z2,z1,z3,z27,z5,z31] (Q [6,z0,z2,z1,z3,z27,z5,z42]))) [6,z0,z2,z1,z3,z27,z5,z23] (N (N (Q [6,z0,z2,z1,z3,z27,z5,z12]) [6,z0,z2,z1,z3,z27,z12] (Q [6,z0,z2,z1,z3,z50,z5])) [6,z0,z2,z1,z3,z50,z5,z31] (N (Q [6,z0,z2,z1,z3,z118,z5,z23]) [6,z0,z2,z1,z3,z8,z61,z5] E))) [6,z0,z2,z1,z3,z8,z5,z220] (N (N (N (Q [6,z0,z2,z1,z3,z8,z5,z65]) [6,z0,z2,z1,z3,z8,z5,z41] (Q [6,z0,z2,z1,z3,z8,z5,z23])) [6,z0,z2,z1,z3,z8,z5,z88] (N (Q [6,z0,z2,z1,z3,z8,z65]) [6,z0,z2,z1,z3,z8,z42,z23] (Q [6,z0,z2,z1,z3,z8,z41]))) [6,z0,z2,z1,z3,z8,z23,z12] (N (N (Q [6,z0,z2,z1,z3,z359,z5]) [6,z0,z2,z1,z3,z519,z5] (Q [6,z0,z2,z1,z3,z77,z61])) [6,z0,z2,z1,z3,z61,z5] (N (Q [6,z0,z2,z1,z3,z61,z12]) [6,z0,z2,z1,z3,z289,z5] E)))) [6,z0,z2,z1,z27,z5,z12] (N (N (N (N (Q [6,z0,z2,z1,z40,z5,z23]) [6,z0,z2,z1,z8,z5,z23,z12] (Q [6,z0,z2,z1,z8,z23,z12])) [6,z0,z2,z119,z4,z3,z5] (N (Q [6,z0,z2,z119,z4,z3,z5,z23]) [6,z0,z2,z271,z4,z3,z5] (Q [6,z0,z2,z271,z4,z3,z5,z42]))) [6,z0,z2,z93,z47,z4,z3,z5] (N (N (Q [6,z0,z2,z93,z4,z3,z5]) [6,z0,z2,z25,z25,z4,z3,z5] (Q [6,z0,z2,z25,z56,z4,z3,z5])) [6,z0,z2,z25,z47,z4,z3,z5] (N (Q [6,z0,z2,z25,z46,z4,z3,z5]) [6,z0,z2,z25,z4,z4,z3,z5] E))) [6,z0,z2,z25,z4,z33,z3,z5] (N (N (N (Q [6,z0,z2,z25,z4,z44,z3,z5]) [6,z0,z2,z25,z4,z29,z3,z5] (Q [6,z0,z2,z25,z4,z3,z3,z5])) [6,z0,z2,z25,z4,z3,z20,z5] (N (Q [6,z0,z2,z25,z4,z3,z37,z5]) [6,z0,z2,z25,z4,z3,z49,z5] (Q [6,z0,z2,z25,z4,z3,z16,z5]))) [6,z0,z2,z25,z4,z3,z129,z5] (N (N (Q [6,z0,z2,z25,z4,z3,z8,z5]) [6,z0,z2,z25,z4,z3,z30,z5] (Q [6,z0,z2,z25,z4,z3,z38,z5])) [6,z0,z2,z25,z4,z3,z53,z5] (N (Q [6,z0,z2,z25,z4,z3,z340,z5]) [6,z0,z2,z25,z4,z3,z5] E)))))
set_option maxRecDepth 100000 in
def S_71 : BT := (N (N (N (N (N (Q [6,z0,z2,z25,z4,z3,z5,z21]) [6,z0,z2,z25,z4,z3,z5,z31] (Q [6,z0,z2,z25,z4,z3,z5,z42])) [6,z0,z2,z25,z4,z3,z5,z174] (N (Q [6,z0,z2,z25,z4,z3,z5,z52]) [6,z0,z2,z25,z4,z3,z5,4194041] (Q [6,z0,z2,z25,z4,z3,z5,z23]))) [6,z0,z2,z25,z4,z3,z5,z12] (N (N (Q [6,z0,z2,z25,z4,z3,z21]) [6,z0,z2,z25,z33,z3,z5] (Q [6,z0,z2,z249,z4,z3,z5,z52])) [6,z0,z2,z101,z4,z3,z5] (N (Q [6,z0,z2,z157,z4,z3,z49,z5]) [6,z0,z2,z157,z4,z3,z5,z52] E))) [6,z0,z2,z273,z4,z3,z49,z5] (N (N (N (Q [6,z0,z2,z273,z4,z3,z16,z5]) [6,z0,z2,z273,z4,z3,z53,z5] (Q [6,z0,z2,z132,z46,z4,z3,z5])) [6,z0,z2,z132,z4,z3,z5] (N (Q [6,z0,z2,z293,z4,z3,z5]) [6,z0,z2,z180,z4,z3,z49,z5] (Q [6,z0,z2,z180,z4,z3,z5,z52]))) [6,z0,z2,z294,z4,z3,z49,z5] (N (N (Q [6,z0,z2,z294,z4,z3,z16,z5]) [6,z0,z2,z294,z4,z3,z53,z5] (Q [6,z0,z2,z59,z56,z4,z3,z49])) [6,z0,z2,z209,z4,z3,z49,z5] (N (Q [6,z0,z2,z209,z4,z3,z16,z5]) [6,z0,z2,z209,z4,z3,z53,z5] E)))) [6,z0,z2,z460,z4,z3,z49,z5] (N (N (N (N (Q [6,z0,z2,z56,z4,z3,z321,z5]) [6,z0,z2,z56,z4,z3,z131,z5] (Q [6,z0,z2,z56,z4,z3,z322,z5])) [6,z0,z2,z56,z4,z3,z292,z5] (N (Q [6,z0,z2,z56,z4,z3,z49,z5]) [6,z0,z2,z56,z4,z3,z86,z5] (Q [6,z0,z2,z56,z4,z3,z70,z5]))) [6,z0,z2,z54,z3,z49,z5] (N (N (Q [6,z0,z2,z54,z3,z16,z5]) [6,z0,z2,z54,z3,z70,z5] (Q [6,z0,z2,z54,z3,z53,z5])) [6,z0,z2,z4,z498,z3,z5] (N (Q [6,z0,z2,z4,z499,z3,z5]) [6,z0,z2,z4,z24,z281,z5] E))) [6,z0,z2,z4,z480,z49,z5] (N (N (N (Q [6,z0,z2,z4,z3,z457,z52]) [6,z0,z2,z4,z3,z131,z5] (Q [6,z0,z2,z4,z3,z281,z5])) [6,z0,z2,z4,z3,z49,z73] (N (Q [6,z0,z2,z4,z3,z64,z52]) [6,z0,z2,z4,z3,z86,z5] (Q [6,z0,z2,z4,z3,z16,z73]))) [6,z0,z2,z4,z3,z512,z5] (N (N (Q [6,z0,z2,z4,z3,z77,z527]) [6,z0,z2,z4,z3,z104,z70] (Q [6,z0,z2,z4,z3,z104,z52])) [6,z0,z2,z4,z3,z70,z5] (N (Q [6,z0,z2,z4,z3,z70,z23]) [6,z0,z2,z4,z3,z230,z52] E)))))
set_option maxRecDepth 100000 in
def S_72 : BT := (N (N (N (N (N (Q [6,z0,z2,z4,z3,z527,z5]) [6,z0,z2,z4,z40,z70,z5] (Q [6,z0,z55,z25,z4,z3,z5])) [6,z0,z4,z242,z3,z16,z5] (N (Q [6,z0,z4,z3,z261,z131,z5]) [6,z0,z4,z3,z227,z5,z52] (Q [6,z0,z4,z3,z16,z5,z126]))) [6,z0,z4,z3,z198,z70,z5] (N (N (Q [6,z210,z17,z2,z1,z4,z3,z5]) [6,z210,z17,z2,z1,z4,z5] (Q [6,z210,z2,z1,z4,z3,z5])) [6,z210,z2,z1,z4,z3,z5,z12] (N (Q [6,z139,z2,z1,z4,z3,z5]) [6,z139,z2,z1,z4,z3,z5,z23] E))) [6,z112,z6,z2,z1,z4,z3,z5] (N (N (N (Q [6,z112,z14,z2,z1,z4,z3,z5]) [6,z112,z2,z1,z4,z3,z5] (Q [6,z80,z2,z1,z4,z3,z20,z5])) [6,z80,z2,z1,z4,z3,z5,z31] (N (Q [6,z17,z15,z2,z1,z20,z5]) [6,z17,z10,z2,z4,z20,z5] (Q [6,z17,z2,z1,z4,z120,z5]))) [6,z17,z2,z1,z4,z20,z5] (N (N (Q [6,z17,z2,z1,z4,z62,z5]) [6,z173,z2,z1,z4,z44,z3,z5] (Q [6,z173,z2,z1,z4,z3,z30,z5])) [6,z165,z2,z1,z4,z3,z62,z5] (N (Q [6,z91,z123,z2,z1,z4,z3,z5]) [6,z233,z124,z2,z1,z4,z3,z5] E)))) [6,z455,z2,z1,z4,z3,z5] (N (N (N (N (Q [6,z6,z124,z2,z1,z4,z3,z5]) [6,z6,z4,z3,z20,z16,z5] (Q [6,z26,z1,z4,z3,z20,z5])) [6,z15,z123,z2,z1,z4,z3,z5] (N (Q [6,z15,z123,z2,z1,z3,z5]) [6,z15,z10,z2,z3,z20,z5] (Q [6,z15,z2,z1,z120,z3,z5]))) [6,z15,z2,z1,z3,z20,z5] (N (N (Q [6,z15,z2,z1,z3,z62,z5]) [6,z123,z2,z1,z4,z3,z5] (Q [6,z124,z28,z2,z1,z4,z3,z5])) [6,z124,z2,z1,z4,z3,z5] (N (Q [6,z105,z2,z1,z4,z44,z3,z5]) [6,z105,z2,z1,z4,z3,z30,z5] E))) [6,z97,z2,z1,z4,z44,z3,z5] (N (N (N (Q [6,z97,z2,z1,z4,z3,z30,z5]) [6,z71,z1,z4,z3,z20,z5] (Q [6,z35,z2,z1,z3,z20,z5])) [6,z10,z356,z2,z4,z3,z5] (N (Q [6,z10,z2,z4,z120,z3,z5]) [6,z10,z2,z4,z3,z20,z5] (Q [6,z10,z2,z4,z3,z62,z5]))) [6,z10,z82,z4,z3,z20,z5] (N (N (Q [6,z356,z2,z1,z4,z3,z5]) [6,z237,z2,z1,z56,z4,z3,z5] (Q [6,z260,z2,z1,z56,z4,z3,z5])) [6,z28,z1,z4,z20,z37,z5] (N (Q [6,z32,z2,z1,z4,z20,z5]) [6,z213,z1,z4,z3,z262,z5] E)))))
set_option maxRecDepth 100000 in
def S_73 : BT := (N (N (N (N (N (Q [6,z19,z1,z4,z3,z20,z42]) [6,z36,z1,z4,z3,z20,z5] (Q [6,z18,z1,z4,z3,z20,z5])) [6,z2,z490,z1,z4,z3,z5] (N (Q [6,z2,z193,z1,z56,z4,z3,z5]) [6,z2,z45,z1,z4,z3,z20] (Q [6,z2,z1,z176,z3,z222,z5]))) [6,z2,z1,z47,z4,z62,z5] (N (N (Q [6,z2,z1,z48,z3,z20,z5]) [6,z2,z1,z103,z3,z20,z5] (Q [6,z2,z1,z4,z94,z3,z31])) [6,z2,z1,z4,z120,z3,z5] (N (Q [6,z2,z1,z4,z120,z40,z5]) [6,z2,z1,z4,z44,z24,z5] E))) [6,z2,z1,z4,z44,z3,z21] (N (N (N (Q [6,z2,z1,z4,z24,z20,z5]) [6,z2,z1,z4,z24,z62,z5] (Q [6,z2,z1,z4,z24,z30,z5])) [6,z2,z1,z4,z234,z136,z5] (N (Q [6,z2,z1,z4,z63,z20,z5]) [6,z2,z1,z4,z79,z20,z5] (Q [6,z2,z1,z4,z3,z184,z95]))) [6,z2,z1,z4,z3,z504,z5] (N (N (Q [6,z2,z1,z4,z3,z505,z5]) [6,z2,z1,z4,z3,z20,z34] (Q [6,z2,z1,z4,z3,z20,z77])) [6,z2,z1,z4,z3,z20,z5] (N (Q [6,z2,z1,z4,z3,z20,z21]) [6,z2,z1,z4,z3,z20,z65] E)))) [6,z2,z1,z4,z3,z20,z207] (N (N (N (N (Q [6,z2,z1,z4,z3,z20,z41]) [6,z2,z1,z4,z3,z337,z5] (Q [6,z2,z1,z4,z3,z506,z5])) [6,z2,z1,z4,z3,z251,z31] (N (Q [6,z2,z1,z4,z3,z507,z5]) [6,z2,z1,z4,z3,z513,z5] (Q [6,z2,z1,z4,z3,z329,z5]))) [6,z2,z1,z4,z3,z514,z5] (N (N (Q [6,z2,z1,z4,z3,z34,z62]) [6,z2,z1,z4,z3,z34,z31] (Q [6,z2,z1,z4,z3,z62,z5])) [6,z2,z1,z4,z3,z62,z12] (N (Q [6,z2,z1,z4,z3,z51,z31]) [6,z2,z1,z4,z3,z30,z21] E))) [6,z2,z1,z4,z191,z20,z5] (N (N (N (Q [6,z2,z1,z4,z20,z40,z5]) [6,z2,z1,z4,z20,z51,z5] (Q [6,z2,z1,z4,z62,z5,z12])) [6,z2,z1,z4,z51,z5,z31] (N (Q [6,z2,z1,z4,z30,z5,z21]) [6,z2,z1,z4,z30,z5,z174] (Q [6,z2,z1,z33,z3,z20,z5]))) [6,z2,z1,z3,z20,z27,z5] (N (N (Q [6,z2,z1,z3,z20,z359,z5]) [6,z2,z1,z3,z20,z61,z5] (Q [6,z2,z1,z3,z27,z62,z5])) [6,z2,z25,z4,z3,z20,z5] (N (Q [6,z2,z4,z120,z3,z70,z5]) [6,z2,z4,z3,z20,z131,z5] E)))))
set_option maxRecDepth 100000 in
def S_74 : BT := (N (N (N (N (N (Q [6,z2,z4,z3,z20,z70,z5]) [6,z2,z4,z3,z131,z62,z5] (Q [7,0,z9,z0,z2,z1,z4,z3,z5])) [7,0,z13,z0,z2,z1,z4,z3] (N (Q [7,0,z13,z0,z2,z1,z4,z3,z5]) [7,0,z11,z0,z2,z1,z4,z3,z5] (Q [7,0,z0,z17,z2,z1,z4,z3,z5]))) [7,0,z0,z17,z2,z1,z4,z5] (N (N (Q [7,0,z0,z15,z2,z1,z4,z3,z5]) [7,0,z0,z15,z2,z1,z3,z5] (Q [7,0,z0,z10,z2,z1,z4,z3,z5])) [7,0,z0,z10,z2,z4,z3,z5] (N (Q [7,0,z0,z2,z1,z4,z29,z3,z5]) [7,0,z0,z2,z1,z4,z3,z20,z5] E))) [7,0,z0,z2,z1,z4,z3,z5] (N (N (N (Q [7,0,z2,z1,z4,z3,z20,z5]) [7,63,z0,z2,z1,z4,z3,z5] (Q [7,63,z0,z2,z1,z4,z3,z5,z12])) [7,193,z0,z2,z1,z4,z3,z5] (N (Q [7,193,z0,z2,z1,z4,z3,z5,z23]) [7,512,z9,z0,z2,z1,z4,z3,z5] (Q [7,512,z22,z0,z2,z1,z4,z3,z5]))) [7,512,z0,z28,z2,z1,z4,z3,z5] (N (N (Q [7,512,z0,z2,z1,z4,z3,z5]) [7,548,z22,z0,z2,z1,z4,z3,z5] (Q [7,548,z39,z0,z2,z1,z4,z3,z5])) [7,548,z0,z14,z2,z1,z4,z3,z5] (N (Q [7,548,z0,z2,z1,z4,z3,z5]) [7,838,z0,z2,z1,z4,z3,z5] E)))) [7,838,z0,z2,z1,z4,z3,z5,z52] (N (N (N (N (Q [7,z110,z9,z0,z2,z1,z4,z3,z5]) [7,z110,z39,z0,z2,z1,z4,z3,z5] (Q [7,z110,z0,z2,z1,z47,z4,z3,z5])) [7,z110,z0,z2,z1,z4,z3,z5] (N (Q [7,z9,z9,z0,z2,z1,z4,z3,z5]) [7,z9,z13,z0,z2,z1,z4,z3] (Q [7,z9,z13,z0,z2,z1,z4,z3,z5]))) [7,z9,z22,z0,z2,z1,z4,z3,z5] (N (N (Q [7,z9,z22,z2,z1,z4,z3,z5]) [7,z9,z39,z0,z2,z1,z4,z3,z5] (Q [7,z9,z11,z0,z2,z1,z4,z3,z5])) [7,z9,z11,z2,z1,z4,z3,z5] (N (Q [7,z9,z0,z0,z2,z1,z4,z3,z5]) [7,z9,z0,z17,z2,z1,z4,z3,z5] E))) [7,z9,z0,z17,z2,z1,z4,z5] (N (N (N (Q [7,z9,z0,z6,z2,z1,z4,z3,z5]) [7,z9,z0,z15,z2,z1,z4,z3,z5] (Q [7,z9,z0,z15,z2,z1,z3,z5])) [7,z9,z0,z14,z2,z1,z4,z3,z5] (N (Q [7,z9,z0,z10,z2,z1,z4,z3,z5]) [7,z9,z0,z10,z2,z4,z3,z5] (Q [7,z9,z0,z28,z2,z1,z4,z3,z5]))) [7,z9,z0,z28,z2,z1,z4,z5] (N (N (Q [7,z9,z0,z19,z2,z1,z4,z3,z5]) [7,z9,z0,z2,z2,z1,z4,z3,z5] (Q [7,z9,z0,z2,z55,z1,z4,z3,z5])) [7,z9,z0,z2,z43,z1,z4,z3,z5] (N (Q [7,z9,z0,z2,z1,z47,z4,z3,z5]) [7,z9,z0,z2,z1,z46,z4,z3,z5] E)))))
set_option maxRecDepth 100000 in
def S_75 : BT := (N (N (N (N (N (Q [7,z9,z0,z2,z1,z4,z33,z3,z5]) [7,z9,z0,z2,z1,z4,z44,z3,z5] (Q [7,z9,z0,z2,z1,z4,z29,z3,z5])) [7,z9,z0,z2,z1,z4,z29,z5] (N (Q [7,z9,z0,z2,z1,z4,z3,z3,z5]) [7,z9,z0,z2,z1,z4,z3,z20,z5] (Q [7,z9,z0,z2,z1,z4,z3,z37,z5]))) [7,z9,z0,z2,z1,z4,z3,z16,z5] (N (N (Q [7,z9,z0,z2,z1,z4,z3,z8,z5]) [7,z9,z0,z2,z1,z4,z3,z30,z5] (Q [7,z9,z0,z2,z1,z4,z3,z38,z5])) [7,z9,z0,z2,z1,z4,z3,z5] (N (Q [7,z9,z0,z2,z1,z4,z3,z5,z5]) [7,z9,z0,z2,z1,z4,z3,z5,z21] E))) [7,z9,z0,z2,z1,z4,z3,z5,z31] (N (N (N (Q [7,z9,z0,z2,z1,z4,z3,z5,z42]) [7,z9,z0,z2,z1,z4,z3,z5,z174] (Q [7,z9,z0,z2,z1,z4,z3,z5,z23])) [7,z9,z0,z2,z1,z4,z3,z5,z12] (N (Q [7,z9,z0,z2,z1,z4,z3,z21]) [7,z9,z0,z2,z1,z4,z8,z5] (Q [7,z9,z0,z2,z1,z4,z30,z5]))) [7,z9,z0,z2,z1,z33,z3,z5] (N (N (Q [7,z9,z0,z2,z25,z4,z3,z5]) [7,z9,z2,z1,z4,z44,z3,z5] (Q [7,z9,z2,z1,z4,z3,z20,z5])) [7,z9,z2,z1,z4,z3,z30,z5] (N (Q [7,z9,z2,z1,z4,z30,z5]) [7,z211,z13,z0,z2,z1,z4,z3] E)))) [7,z211,z13,z0,z2,z1,z4,z3,z5] (N (N (N (N (Q [7,z211,z0,z2,z1,z4,z3,z5]) [7,z72,z0,z6,z2,z1,z4,z3,z5] (Q [7,z72,z0,z14,z2,z1,z4,z3,z5])) [7,z72,z0,z2,z1,z4,z3,z5] (N (Q [7,z163,z13,z0,z2,z1,z4,z3]) [7,z163,z13,z0,z2,z1,z4,z3,z5] (Q [7,z163,z0,z2,z1,z4,z3,z5]))) [7,z141,z0,z2,z1,z4,z3,z5] (N (N (Q [7,z141,z0,z2,z1,z4,z3,z5,z31]) [7,z142,z13,z0,z2,z1,z4,z3] (Q [7,z142,z13,z0,z2,z1,z4,z3,z5])) [7,z142,z0,z2,z1,z4,z3,z5] (N (Q [7,z90,z13,z0,z2,z1,z4,z3]) [7,z90,z13,z0,z2,z1,z4,z3,z5] E))) [7,z90,z0,z2,z1,z4,z3,z5] (N (N (N (Q [7,z13,z13,z0,z2,z1,z4,z3]) [7,z13,z13,z0,z2,z1,z4,z3,z5] (Q [7,z13,z22,z0,z2,z1,z4,z3])) [7,z13,z22,z0,z2,z1,z4,z3,z5] (N (Q [7,z13,z39,z0,z2,z1,z4,z3]) [7,z13,z39,z0,z2,z1,z4,z3,z5] (Q [7,z13,z11,z0,z2,z1,z4,z3]))) [7,z13,z11,z0,z2,z1,z4,z3,z5] (N (N (Q [7,z13,z0,z0,z2,z1,z4,z3]) [7,z13,z0,z0,z2,z1,z4,z3,z5] (Q [7,z13,z0,z80,z2,z1,z4,z3])) [7,z13,z0,z80,z2,z1,z4,z3,z5] (N (Q [7,z13,z0,z17,z2,z1,z4]) [7,z13,z0,z17,z2,z1,z4,z3] E)))))
set_option maxRecDepth 100000 in
def S_76 : BT := (N (N (N (N (N (Q [7,z13,z0,z17,z2,z1,z4,z5]) [7,z13,z0,z6,z2,z1,z4,z3] (Q [7,z13,z0,z6,z2,z1,z4,z3,z5])) [7,z13,z0,z15,z2,z1,z4,z3] (N (Q [7,z13,z0,z15,z2,z1,z4,z3,z5]) [7,z13,z0,z15,z2,z1,z3] (Q [7,z13,z0,z15,z2,z1,z3,z5]))) [7,z13,z0,z14,z2,z1,z4,z3] (N (N (Q [7,z13,z0,z14,z2,z1,z4,z3,z5]) [7,z13,z0,z10,z2,z1,z4,z3] (Q [7,z13,z0,z10,z2,z1,z4,z3,z5])) [7,z13,z0,z10,z2,z4,z3] (N (Q [7,z13,z0,z10,z2,z4,z3,z5]) [7,z13,z0,z28,z2,z1,z4,z3] E))) [7,z13,z0,z28,z2,z1,z4,z3,z5] (N (N (N (Q [7,z13,z0,z19,z2,z1,z4,z3]) [7,z13,z0,z19,z2,z1,z4,z3,z5] (Q [7,z13,z0,z2,z2,z1,z4,z3])) [7,z13,z0,z2,z2,z1,z4,z3,z5] (N (Q [7,z13,z0,z2,z212,z1,z4,z3]) [7,z13,z0,z2,z212,z1,z4,z3,z5] (Q [7,z13,z0,z2,z43,z1,z4,z3]))) [7,z13,z0,z2,z43,z1,z4,z3,z5] (N (N (Q [7,z13,z0,z2,z1,z47,z4,z3]) [7,z13,z0,z2,z1,z47,z4,z3,z5] (Q [7,z13,z0,z2,z1,z46,z4,z3])) [7,z13,z0,z2,z1,z46,z4,z3,z5] (N (Q [7,z13,z0,z2,z1,z4,z4,z3]) [7,z13,z0,z2,z1,z4,z4,z3,z5] E)))) [7,z13,z0,z2,z1,z4,z114,z3] (N (N (N (N (Q [7,z13,z0,z2,z1,z4,z114,z3,z5]) [7,z13,z0,z2,z1,z4,z44,z3] (Q [7,z13,z0,z2,z1,z4,z44,z3,z5])) [7,z13,z0,z2,z1,z4,z29,z3] (N (Q [7,z13,z0,z2,z1,z4,z29,z3,z5]) [7,z13,z0,z2,z1,z4,z3] (Q [7,z13,z0,z2,z1,z4,z3,z3]))) [7,z13,z0,z2,z1,z4,z3,z3,z5] (N (N (Q [7,z13,z0,z2,z1,z4,z3,z148]) [7,z13,z0,z2,z1,z4,z3,z148,z5] (Q [7,z13,z0,z2,z1,z4,z3,z20])) [7,z13,z0,z2,z1,z4,z3,z20,z5] (N (Q [7,z13,z0,z2,z1,z4,z3,z37]) [7,z13,z0,z2,z1,z4,z3,z37,z5] E))) [7,z13,z0,z2,z1,z4,z3,z16] (N (N (N (Q [7,z13,z0,z2,z1,z4,z3,z16,z5]) [7,z13,z0,z2,z1,z4,z3,z8] (Q [7,z13,z0,z2,z1,z4,z3,z8,z5])) [7,z13,z0,z2,z1,z4,z3,z30] (N (Q [7,z13,z0,z2,z1,z4,z3,z30,z5]) [7,z13,z0,z2,z1,z4,z3,z38] (Q [7,z13,z0,z2,z1,z4,z3,z38,z5]))) [7,z13,z0,z2,z1,z4,z3,z5] (N (N (Q [7,z13,z0,z2,z1,z4,z3,z5,z5]) [7,z13,z0,z2,z1,z4,z3,z5,z31] (Q [7,z13,z0,z2,z1,z4,z3,z5,z42])) [7,z13,z0,z2,z1,z4,z3,z5,z23] (N (Q [7,z13,z0,z2,z1,z4,z3,z5,z12]) [7,z13,z0,z2,z1,z4,z3,z5,z66] E)))))
set_option maxRecDepth 100000 in
def S_77 : BT := (N (N (N (N (N (Q [7,z13,z0,z2,z1,z4,z3,z42]) [7,z13,z0,z2,z1,z4,z3,z23] (Q [7,z13,z0,z2,z1,z4,z3,z12])) [7,z13,z0,z2,z1,z4,z3,z66] (N (Q [7,z13,z2,z1,z4,z3,z20]) [7,z13,z2,z1,z4,z3,z20,z5] (Q [7,z254,z0,z2,z1,z4,z3,z53,z5]))) [7,z254,z0,z2,z1,z4,z3,z5] (N (N (Q [7,z231,z0,z2,z1,z4,z3,z30,z5]) [7,z231,z0,z2,z1,z4,z3,z5] (Q [7,z275,z22,z0,z2,z1,z4,z3,z5])) [7,z275,z0,z6,z2,z1,z4,z3,z5] (N (Q [7,z275,z0,z2,z1,z4,z3,z5]) [7,z143,z22,z0,z2,z1,z4,z3,z5] E))) [7,z143,z11,z0,z2,z1,z4,z3,z5] (N (N (N (Q [7,z143,z0,z19,z2,z1,z4,z3,z5]) [7,z143,z0,z2,z1,z4,z3,z5] (Q [7,z22,z22,z0,z2,z1,z4,z3,z5])) [7,z22,z296,z0,z2,z1,z4,z3,z5] (N (Q [7,z22,z296,z2,z1,z4,z3,z5]) [7,z22,z39,z0,z2,z1,z4,z3,z5] (Q [7,z22,z39,z2,z1,z4,z3,z5]))) [7,z22,z11,z0,z2,z1,z4,z3,z5] (N (N (Q [7,z22,z0,z0,z2,z1,z4,z3,z5]) [7,z22,z0,z17,z2,z1,z4,z3,z5] (Q [7,z22,z0,z17,z2,z1,z4,z5])) [7,z22,z0,z6,z2,z1,z4,z3,z5] (N (Q [7,z22,z0,z6,z1,z4,z3,z5]) [7,z22,z0,z15,z2,z1,z4,z3,z5] E)))) [7,z22,z0,z15,z2,z1,z3,z5] (N (N (N (N (Q [7,z22,z0,z14,z2,z1,z4,z3,z5]) [7,z22,z0,z14,z1,z4,z3,z5] (Q [7,z22,z0,z10,z2,z1,z4,z3,z5])) [7,z22,z0,z10,z2,z4,z3,z5] (N (Q [7,z22,z0,z28,z2,z1,z4,z3,z5]) [7,z22,z0,z28,z1,z4,z3,z5] (Q [7,z22,z0,z19,z2,z1,z4,z3,z5]))) [7,z22,z0,z2,z2,z1,z4,z3,z5] (N (N (Q [7,z22,z0,z2,z43,z1,z4,z3,z5]) [7,z22,z0,z2,z246,z1,z4,z3,z5] (Q [7,z22,z0,z2,z82,z1,z4,z3,z5])) [7,z22,z0,z2,z161,z1,z4,z3,z5] (N (Q [7,z22,z0,z2,z75,z1,z4,z3,z5]) [7,z22,z0,z2,z1,z1,z4,z3,z5] E))) [7,z22,z0,z2,z1,z157,z4,z3,z5] (N (N (N (Q [7,z22,z0,z2,z1,z56,z4,z3,z5]) [7,z22,z0,z2,z1,z47,z4,z3,z5] (Q [7,z22,z0,z2,z1,z46,z4,z3,z5])) [7,z22,z0,z2,z1,z4,z4,z3,z5] (N (Q [7,z22,z0,z2,z1,z4,z168,z3,z5]) [7,z22,z0,z2,z1,z4,z44,z3,z5] (Q [7,z22,z0,z2,z1,z4,z29,z3,z5]))) [7,z22,z0,z2,z1,z4,z3,z3,z5] (N (N (Q [7,z22,z0,z2,z1,z4,z3,z20,z5]) [7,z22,z0,z2,z1,z4,z3,z167,z5] (Q [7,z22,z0,z2,z1,z4,z3,z37,z5])) [7,z22,z0,z2,z1,z4,z3,z49,z5] (N (Q [7,z22,z0,z2,z1,z4,z3,z16,z5]) [7,z22,z0,z2,z1,z4,z3,z8,z5] E)))))
set_option maxRecDepth 100000 in
def S_78 : BT := (N (N (N (N (N (Q [7,z22,z0,z2,z1,z4,z3,z30,z5]) [7,z22,z0,z2,z1,z4,z3,z38,z5] (Q [7,z22,z0,z2,z1,z4,z3,z53,z5])) [7,z22,z0,z2,z1,z4,z3,z5] (N (Q [7,z22,z0,z2,z1,z4,z3,z5,z5]) [7,z22,z0,z2,z1,z4,z3,z5,z244] (Q [7,z22,z0,z2,z1,z4,z3,z5,z31]))) [7,z22,z0,z2,z1,z4,z3,z5,z42] (N (N (Q [7,z22,z0,z2,z1,z4,z3,z5,z52]) [7,z22,z0,z2,z1,z4,z3,z5,z23] (Q [7,z22,z0,z2,z1,z4,z3,z5,z12])) [7,z22,z0,z43,z1,z4,z3,z5] (N (Q [7,z22,z0,z82,z1,z4,z3,z5]) [7,z22,z0,z1,z4,z3,z5,z42] E))) [7,z22,z2,z43,z1,z4,z3,z5] (N (N (N (Q [7,z22,z2,z1,z4,z3,z20,z5]) [7,z22,z2,z1,z4,z3,z5,z31] (Q [7,z67,z0,z2,z1,z4,z3,z37,z5])) [7,z67,z0,z2,z1,z4,z3,z5] (N (Q [7,z67,z2,z1,z4,z3,z37,z5]) [7,z67,z2,z1,z4,z3,z5] (Q [7,z57,z0,z2,z1,z4,z3,z16,z5]))) [7,z57,z0,z2,z1,z4,z3,z5] (N (N (Q [7,z57,z2,z1,z4,z3,z16,z5]) [7,z57,z2,z1,z4,z3,z5] (Q [7,z201,z0,z15,z2,z1,z4,z3,z5])) [7,z201,z0,z15,z2,z1,z3,z5] (N (Q [7,z201,z0,z2,z1,z4,z3,z5]) [7,z144,z0,z17,z2,z1,z4,z3,z5] E)))) [7,z144,z0,z17,z2,z1,z4,z5] (N (N (N (N (Q [7,z144,z0,z2,z1,z4,z3,z5]) [7,z333,z0,z2,z1,z4,z3,z8,z5] (Q [7,z333,z0,z2,z1,z4,z3,z5])) [7,z194,z39,z0,z2,z1,z4,z3,z5] (N (Q [7,z194,z11,z0,z2,z1,z4,z3,z5]) [7,z194,z0,z2,z1,z46,z4,z3,z5] (Q [7,z194,z0,z2,z1,z4,z3,z5]))) [7,z98,z0,z17,z2,z1,z4,z3,z5] (N (N (Q [7,z98,z0,z17,z2,z1,z4,z5]) [7,z98,z0,z2,z1,z4,z3,z5] (Q [7,z39,z39,z0,z2,z1,z4,z3,z5])) [7,z39,z11,z0,z2,z1,z4,z3,z5] (N (Q [7,z39,z11,z2,z1,z4,z3,z5]) [7,z39,z0,z0,z2,z1,z4,z3,z5] E))) [7,z39,z0,z17,z2,z1,z4,z3,z5] (N (N (N (Q [7,z39,z0,z17,z2,z1,z4,z5]) [7,z39,z0,z6,z2,z1,z4,z3,z5] (Q [7,z39,z0,z15,z2,z1,z4,z3,z5])) [7,z39,z0,z15,z2,z1,z3,z5] (N (Q [7,z39,z0,z14,z2,z1,z4,z3,z5]) [7,z39,z0,z14,z2,z1,z3,z5] (Q [7,z39,z0,z10,z2,z1,z4,z3,z5]))) [7,z39,z0,z10,z2,z4,z3,z5] (N (N (Q [7,z39,z0,z28,z2,z1,z4,z3,z5]) [7,z39,z0,z19,z2,z1,z4,z3,z5] (Q [7,z39,z0,z2,z2,z1,z4,z3,z5])) [7,z39,z0,z2,z154,z1,z4,z3,z5] (N (Q [7,z39,z0,z2,z43,z1,z4,z3,z5]) [7,z39,z0,z2,z1,z47,z4,z3,z5] E)))))
set_option maxRecDepth 100000 in
def S_79 : BT := (N (N (N (N (N (Q [7,z39,z0,z2,z1,z46,z4,z3,z5]) [7,z39,z0,z2,z1,z4,z4,z3,z5] (Q [7,z39,z0,z2,z1,z4,z44,z3,z5])) [7,z39,z0,z2,z1,z4,z29,z3,z5] (N (Q [7,z39,z0,z2,z1,z4,z3,z3,z5]) [7,z39,z0,z2,z1,z4,z3,z20,z5] (Q [7,z39,z0,z2,z1,z4,z3,z37,z5]))) [7,z39,z0,z2,z1,z4,z3,z16,z5] (N (N (Q [7,z39,z0,z2,z1,z4,z3,z358,z5]) [7,z39,z0,z2,z1,z4,z3,z204,z5] (Q [7,z39,z0,z2,z1,z4,z3,z8,z5])) [7,z39,z0,z2,z1,z4,z3,z30,z5] (N (Q [7,z39,z0,z2,z1,z4,z3,z38,z5]) [7,z39,z0,z2,z1,z4,z3,z5] E))) [7,z39,z0,z2,z1,z4,z3,z5,z5] (N (N (N (Q [7,z39,z0,z2,z1,z4,z3,z5,z186]) [7,z39,z0,z2,z1,z4,z3,z5,z31] (Q [7,z39,z0,z2,z1,z4,z3,z5,z42])) [7,z39,z0,z2,z1,z4,z3,z5,z23] (N (Q [7,z39,z0,z2,z1,z4,z3,z5,z12]) [7,z39,z0,z2,z1,z44,z3,z5] (Q [7,z39,z0,z2,z1,z3,z5,z23]))) [7,z39,z2,z1,z4,z44,z3,z5] (N (N (Q [7,z39,z2,z1,z4,z3,z20,z5]) [7,z39,z2,z1,z4,z3,z30,z5] (Q [7,z256,z0,z2,z1,z4,z3,z8,z5])) [7,z256,z0,z2,z1,z4,z3,z5] (N (Q [7,z225,z0,z2,z1,z4,z3,z16,z5]) [7,z225,z0,z2,z1,z4,z3,z5] E)))) [7,z297,z0,z2,z1,z4,z3,z49,z5] (N (N (N (N (Q [7,z297,z0,z2,z1,z4,z3,z5]) [7,z257,z0,z10,z2,z1,z4,z3,z5] (Q [7,z257,z0,z10,z2,z4,z3,z5])) [7,z257,z0,z2,z1,z4,z3,z5] (N (Q [7,z68,z0,z2,z1,z4,z3,z38,z5]) [7,z68,z0,z2,z1,z4,z3,z5] (Q [7,z68,z2,z1,z4,z3,z38,z5]))) [7,z68,z2,z1,z4,z3,z5] (N (N (Q [7,z11,z11,z0,z2,z1,z4,z3,z5]) [7,z11,z0,z0,z2,z1,z4,z3,z5] (Q [7,z11,z0,z17,z2,z1,z4,z3,z5])) [7,z11,z0,z17,z2,z1,z4,z5] (N (Q [7,z11,z0,z6,z2,z1,z4,z3,z5]) [7,z11,z0,z15,z2,z1,z4,z3,z5] E))) [7,z11,z0,z15,z2,z1,z3,z5] (N (N (N (Q [7,z11,z0,z14,z2,z1,z4,z3,z5]) [7,z11,z0,z10,z2,z1,z4,z3,z5] (Q [7,z11,z0,z10,z2,z4,z3,z5])) [7,z11,z0,z28,z2,z1,z4,z3,z5] (N (Q [7,z11,z0,z19,z2,z1,z4,z3]) [7,z11,z0,z19,z2,z1,z4,z3,z5] (Q [7,z11,z0,z2,z2,z1,z4,z3,z5]))) [7,z11,z0,z2,z160,z1,z4,z3,z5] (N (N (Q [7,z11,z0,z2,z43,z1,z4,z3,z5]) [7,z11,z0,z2,z1,z47,z4,z3,z5] (Q [7,z11,z0,z2,z1,z46,z4,z3,z5])) [7,z11,z0,z2,z1,z4,z4,z3,z5] (N (Q [7,z11,z0,z2,z1,z4,z159,z3,z5]) [7,z11,z0,z2,z1,z4,z44,z3,z5] E)))))
set_option maxRecDepth 100000 in
def S_80 : BT := (N (N (N (N (N (Q [7,z11,z0,z2,z1,z4,z29,z3,z5]) [7,z11,z0,z2,z1,z4,z3,z3,z5] (Q [7,z11,z0,z2,z1,z4,z3,z20,z5])) [7,z11,z0,z2,z1,z4,z3,z251,z5] (N (Q [7,z11,z0,z2,z1,z4,z3,z37,z5]) [7,z11,z0,z2,z1,z4,z3,z16,z5] (Q [7,z11,z0,z2,z1,z4,z3,z8,z5]))) [7,z11,z0,z2,z1,z4,z3,z51,z5] (N (N (Q [7,z11,z0,z2,z1,z4,z3,z30,z5]) [7,z11,z0,z2,z1,z4,z3,z38,z5] (Q [7,z11,z0,z2,z1,z4,z3,z5])) [7,z11,z0,z2,z1,z4,z3,z5,z5] (N (Q [7,z11,z0,z2,z1,z4,z3,z5,z31]) [7,z11,z0,z2,z1,z4,z3,z5,z42] E))) [7,z11,z0,z2,z1,z4,z3,z5,z23] (N (N (N (Q [7,z11,z0,z2,z1,z4,z3,z5,z12]) [7,z11,z0,z2,z1,z4,z3,z31] (Q [7,z11,z0,z2,z1,z4,z3,z23])) [7,z11,z0,z2,z1,z4,z51,z5] (N (Q [7,z11,z2,z1,z4,z3,z20,z5]) [7,z11,z2,z1,z4,z3,z5,z31] (Q [7,z11,z2,z1,z4,z3,z31]))) [7,z232,z0,z17,z2,z1,z4,z3,z5] (N (N (Q [7,z232,z0,z17,z2,z1,z4,z5]) [7,z232,z0,z2,z1,z4,z3,z5] (Q [7,z252,z0,z2,z1,z4,z3,z5])) [7,z252,z0,z2,z1,z4,z3,z5,z42] (N (Q [7,z87,z0,z2,z1,z4,z3,z5]) [7,z87,z0,z2,z1,z4,z3,z5,z23] E)))) [7,z87,z2,z1,z4,z3,z5] (N (N (N (N (Q [7,z87,z2,z1,z4,z3,z5,z23]) [7,z7,z0,z2,z1,z4,z3,z5] (Q [7,z7,z0,z2,z1,z4,z3,z5,z12])) [7,z7,z2,z1,z4,z3,z5] (N (Q [7,z7,z2,z1,z4,z3,z5,z12]) [7,z0,z0,z0,z2,z1,z4,z3,z5] (Q [7,z0,z0,z17,z2,z1,z4,z3,z5]))) [7,z0,z0,z17,z2,z1,z4,z5] (N (N (Q [7,z0,z0,z6,z2,z1,z4,z3,z5]) [7,z0,z0,z15,z2,z1,z4,z3,z5] (Q [7,z0,z0,z15,z2,z1,z3,z5])) [7,z0,z0,z14,z2,z1,z4,z3,z5] (N (Q [7,z0,z0,z10,z2,z1,z4,z3,z5]) [7,z0,z0,z10,z2,z4,z3,z5] E))) [7,z0,z0,z28,z2,z1,z4,z3,z5] (N (N (N (Q [7,z0,z0,z19,z2,z1,z4,z3,z5]) [7,z0,z0,z2,z2,z1,z4,z3,z5] (Q [7,z0,z0,z2,z43,z1,z4,z3,z5])) [7,z0,z0,z2,z1,z47,z4,z3,z5] (N (Q [7,z0,z0,z2,z1,z46,z4,z3,z5]) [7,z0,z0,z2,z1,z4,z4,z3,z5] (Q [7,z0,z0,z2,z1,z4,z44,z3,z5]))) [7,z0,z0,z2,z1,z4,z29,z3,z5] (N (N (Q [7,z0,z0,z2,z1,z4,z3,z3,z5]) [7,z0,z0,z2,z1,z4,z3,z20,z5] (Q [7,z0,z0,z2,z1,z4,z3,z37,z5])) [7,z0,z0,z2,z1,z4,z3,z16,z5] (N (Q [7,z0,z0,z2,z1,z4,z3,z8,z5]) [7,z0,z0,z2,z1,z4,z3,z30,z5] E)))))
set_option maxRecDepth 100000 in
def S_81 : BT := (N (N (N (N (N (Q [7,z0,z0,z2,z1,z4,z3,z5]) [7,z0,z0,z2,z1,z4,z3,z5,z5] (Q [7,z0,z0,z2,z1,z4,z3,z5,z31])) [7,z0,z0,z2,z1,z4,z3,z5,z42] (N (Q [7,z0,z0,z2,z1,z4,z3,z5,z23]) [7,z0,z0,z2,z1,z4,z3,z5,z12] (Q [7,z0,z80,z2,z1,z4,z3,z5]))) [7,z0,z100,z17,z2,z1,z4,z3,z5] (N (N (Q [7,z0,z100,z17,z2,z1,z4,z5]) [7,z0,z100,z2,z1,z4,z3,z5] (Q [7,z0,z17,z17,z2,z1,z4,z3,z5])) [7,z0,z17,z17,z2,z1,z4,z5] (N (Q [7,z0,z17,z173,z2,z1,z4,z3,z5]) [7,z0,z17,z173,z2,z1,z4,z5] E))) [7,z0,z17,z6,z2,z1,z4,z3,z5] (N (N (N (Q [7,z0,z17,z6,z2,z1,z4,z5]) [7,z0,z17,z15,z2,z1,z4,z3,z5] (Q [7,z0,z17,z15,z2,z1,z4,z5])) [7,z0,z17,z15,z2,z1,z3,z5] (N (Q [7,z0,z17,z15,z2,z1,z5]) [7,z0,z17,z14,z2,z1,z4,z3,z5] (Q [7,z0,z17,z14,z2,z1,z4,z5]))) [7,z0,z17,z10,z2,z1,z4,z3,z5] (N (N (Q [7,z0,z17,z10,z2,z1,z4,z5]) [7,z0,z17,z10,z2,z4,z3,z5] (Q [7,z0,z17,z10,z2,z4,z5])) [7,z0,z17,z28,z2,z1,z4,z3,z5] (N (Q [7,z0,z17,z28,z2,z1,z4,z5]) [7,z0,z17,z19,z2,z1,z4,z3,z5] E)))) [7,z0,z17,z19,z2,z1,z4,z5] (N (N (N (N (Q [7,z0,z17,z2,z2,z1,z4,z3,z5]) [7,z0,z17,z2,z2,z1,z4,z5] (Q [7,z0,z17,z2,z216,z1,z4,z3,z5])) [7,z0,z17,z2,z216,z1,z4,z5] (N (Q [7,z0,z17,z2,z43,z1,z4,z3,z5]) [7,z0,z17,z2,z43,z1,z4,z5] (Q [7,z0,z17,z2,z1,z47,z4,z3,z5]))) [7,z0,z17,z2,z1,z47,z4,z5] (N (N (Q [7,z0,z17,z2,z1,z46,z4,z3,z5]) [7,z0,z17,z2,z1,z46,z4,z5] (Q [7,z0,z17,z2,z1,z4,z4,z3,z5])) [7,z0,z17,z2,z1,z4,z4,z5] (N (Q [7,z0,z17,z2,z1,z4,z44,z3,z5]) [7,z0,z17,z2,z1,z4,z44,z5] E))) [7,z0,z17,z2,z1,z4,z236,z3,z5] (N (N (N (Q [7,z0,z17,z2,z1,z4,z236,z5]) [7,z0,z17,z2,z1,z4,z29,z3,z5] (Q [7,z0,z17,z2,z1,z4,z29,z5])) [7,z0,z17,z2,z1,z4,z3,z3,z5] (N (Q [7,z0,z17,z2,z1,z4,z3,z20,z5]) [7,z0,z17,z2,z1,z4,z3,z37,z5] (Q [7,z0,z17,z2,z1,z4,z3,z16,z5]))) [7,z0,z17,z2,z1,z4,z3,z8,z5] (N (N (Q [7,z0,z17,z2,z1,z4,z3,z30,z5]) [7,z0,z17,z2,z1,z4,z3,z38,z5] (Q [7,z0,z17,z2,z1,z4,z3,z5])) [7,z0,z17,z2,z1,z4,z3,z5,z5] (N (Q [7,z0,z17,z2,z1,z4,z3,z5,z185]) [7,z0,z17,z2,z1,z4,z3,z5,z31] E)))))
set_option maxRecDepth 100000 in
def S_82 : BT := (N (N (N (N (N (Q [7,z0,z17,z2,z1,z4,z3,z5,z23]) [7,z0,z17,z2,z1,z4,z3,z5,z12] (Q [7,z0,z17,z2,z1,z4,z3,z5,z66])) [7,z0,z17,z2,z1,z4,z20,z5] (N (Q [7,z0,z17,z2,z1,z4,z37,z5]) [7,z0,z17,z2,z1,z4,z16,z5] (Q [7,z0,z17,z2,z1,z4,z8,z5]))) [7,z0,z17,z2,z1,z4,z30,z5] (N (N (Q [7,z0,z17,z2,z1,z4,z38,z5]) [7,z0,z17,z2,z1,z4,z5] (Q [7,z0,z17,z2,z1,z4,z5,z5])) [7,z0,z17,z2,z1,z4,z5,z185] (N (Q [7,z0,z17,z2,z1,z4,z5,z31]) [7,z0,z17,z2,z1,z4,z5,z42] E))) [7,z0,z17,z2,z1,z4,z5,z23] (N (N (N (Q [7,z0,z17,z2,z1,z4,z5,z12]) [7,z0,z17,z2,z1,z4,z5,z66] (Q [7,z0,z173,z2,z1,z4,z3,z5])) [7,z0,z165,z2,z1,z4,z29,z3,z5] (N (Q [7,z0,z165,z2,z1,z4,z3,z5]) [7,z0,z91,z15,z2,z1,z4,z3,z5] (Q [7,z0,z91,z15,z2,z1,z3,z5]))) [7,z0,z91,z2,z1,z4,z3,z5] (N (N (Q [7,z0,z233,z6,z2,z1,z4,z3,z5]) [7,z0,z233,z28,z2,z1,z4,z3,z5] (Q [7,z0,z233,z2,z1,z4,z3,z5])) [7,z0,z276,z2,z1,z4,z44,z3,z5] (N (Q [7,z0,z276,z2,z1,z4,z3,z5]) [7,z0,z203,z6,z2,z1,z4,z3,z5] E)))) [7,z0,z203,z19,z2,z1,z4,z3,z5] (N (N (N (N (Q [7,z0,z203,z2,z1,z4,z3,z5]) [7,z0,z6,z6,z2,z1,z4,z3,z5] (Q [7,z0,z6,z15,z2,z1,z4,z3,z5])) [7,z0,z6,z15,z2,z1,z3,z5] (N (Q [7,z0,z6,z97,z2,z1,z4,z3,z5]) [7,z0,z6,z14,z2,z1,z4,z3,z5] (Q [7,z0,z6,z10,z2,z1,z4,z3,z5]))) [7,z0,z6,z10,z2,z4,z3,z5] (N (N (Q [7,z0,z6,z28,z2,z1,z4,z3,z5]) [7,z0,z6,z19,z2,z1,z4,z3,z5] (Q [7,z0,z6,z19,z1,z4,z3,z5])) [7,z0,z6,z2,z2,z1,z4,z3,z5] (N (Q [7,z0,z6,z2,z43,z1,z4,z3,z5]) [7,z0,z6,z2,z1,z47,z4,z3,z5] E))) [7,z0,z6,z2,z1,z46,z4,z3,z5] (N (N (N (Q [7,z0,z6,z2,z1,z4,z4,z3,z5]) [7,z0,z6,z2,z1,z4,z242,z3,z5] (Q [7,z0,z6,z2,z1,z4,z44,z3,z5])) [7,z0,z6,z2,z1,z4,z29,z3,z5] (N (Q [7,z0,z6,z2,z1,z4,z3,z3,z5]) [7,z0,z6,z2,z1,z4,z3,z20,z5] (Q [7,z0,z6,z2,z1,z4,z3,z277,z5]))) [7,z0,z6,z2,z1,z4,z3,z37,z5] (N (N (Q [7,z0,z6,z2,z1,z4,z3,z16,z5]) [7,z0,z6,z2,z1,z4,z3,z8,z5] (Q [7,z0,z6,z2,z1,z4,z3,z30,z5])) [7,z0,z6,z2,z1,z4,z3,z253,z5] (N (Q [7,z0,z6,z2,z1,z4,z3,z38,z5]) [7,z0,z6,z2,z1,z4,z3,z5] E)))))
set_option maxRecDepth 100000 in
def S_83 : BT := (N (N (N (N (N (Q [7,z0,z6,z2,z1,z4,z3,z5,z31]) [7,z0,z6,z2,z1,z4,z3,z5,z126] (Q [7,z0,z6,z2,z1,z4,z3,z5,z42])) [7,z0,z6,z2,z1,z4,z3,z5,z23] (N (Q [7,z0,z6,z2,z1,z4,z3,z5,z12]) [7,z0,z6,z2,z4,z3,z49,z5] (Q [7,z0,z6,z2,z4,z3,z16,z5]))) [7,z0,z6,z2,z4,z3,z53,z5] (N (N (Q [7,z0,z6,z4,z3,z16,z5]) [7,z0,z153,z15,z2,z1,z4,z3,z5] (Q [7,z0,z153,z15,z2,z1,z3,z5])) [7,z0,z153,z2,z1,z4,z3,z5] (N (Q [7,z0,z26,z2,z1,z56,z4,z3,z5]) [7,z0,z26,z2,z1,z4,z3,z5] E))) [7,z0,z26,z1,z56,z4,z3,z5] (N (N (N (Q [7,z0,z26,z1,z4,z3,z5]) [7,z0,z113,z15,z2,z1,z4,z3,z5] (Q [7,z0,z113,z15,z2,z1,z3,z5])) [7,z0,z113,z2,z1,z4,z3,z5] (N (Q [7,z0,z15,z15,z2,z1,z4,z3,z5]) [7,z0,z15,z15,z2,z1,z3,z5] (Q [7,z0,z15,z105,z2,z1,z4,z3,z5]))) [7,z0,z15,z105,z2,z1,z3,z5] (N (N (Q [7,z0,z15,z14,z2,z1,z4,z3,z5]) [7,z0,z15,z14,z2,z1,z3,z5] (Q [7,z0,z15,z10,z2,z1,z4,z3,z5])) [7,z0,z15,z10,z2,z1,z3,z5] (N (Q [7,z0,z15,z10,z2,z4,z3,z5]) [7,z0,z15,z10,z2,z3,z5] E)))) [7,z0,z15,z28,z2,z1,z4,z3,z5] (N (N (N (N (Q [7,z0,z15,z28,z2,z1,z3,z5]) [7,z0,z15,z19,z2,z1,z4,z3,z5] (Q [7,z0,z15,z19,z2,z1,z3,z5])) [7,z0,z15,z2,z2,z1,z4,z3,z5] (N (Q [7,z0,z15,z2,z2,z1,z3,z5]) [7,z0,z15,z2,z214,z1,z4,z3,z5] (Q [7,z0,z15,z2,z214,z1,z3,z5]))) [7,z0,z15,z2,z43,z1,z4,z3,z5] (N (N (Q [7,z0,z15,z2,z43,z1,z3,z5]) [7,z0,z15,z2,z1,z47,z4,z3,z5] (Q [7,z0,z15,z2,z1,z47,z3,z5])) [7,z0,z15,z2,z1,z46,z4,z3,z5] (N (Q [7,z0,z15,z2,z1,z46,z3,z5]) [7,z0,z15,z2,z1,z4,z4,z3,z5] E))) [7,z0,z15,z2,z1,z4,z44,z3,z5] (N (N (N (Q [7,z0,z15,z2,z1,z4,z29,z3,z5]) [7,z0,z15,z2,z1,z4,z3,z3,z5] (Q [7,z0,z15,z2,z1,z4,z3,z20,z5])) [7,z0,z15,z2,z1,z4,z3,z37,z5] (N (Q [7,z0,z15,z2,z1,z4,z3,z16,z5]) [7,z0,z15,z2,z1,z4,z3,z192,z5] (Q [7,z0,z15,z2,z1,z4,z3,z8,z5]))) [7,z0,z15,z2,z1,z4,z3,z30,z5] (N (N (Q [7,z0,z15,z2,z1,z4,z3,z38,z5]) [7,z0,z15,z2,z1,z4,z3,z5] (Q [7,z0,z15,z2,z1,z4,z3,z5,z5])) [7,z0,z15,z2,z1,z4,z3,z5,z220] (N (Q [7,z0,z15,z2,z1,z4,z3,z5,z31]) [7,z0,z15,z2,z1,z4,z3,z5,z42] E)))))
set_option maxRecDepth 100000 in
def S_84 : BT := (N (N (N (N (N (Q [7,z0,z15,z2,z1,z4,z3,z5,z12]) [7,z0,z15,z2,z1,z4,z3,z5,z66] (Q [7,z0,z15,z2,z1,z44,z3,z5])) [7,z0,z15,z2,z1,z29,z3,z5] (N (Q [7,z0,z15,z2,z1,z3,z3,z5]) [7,z0,z15,z2,z1,z3,z20,z5] (Q [7,z0,z15,z2,z1,z3,z37,z5]))) [7,z0,z15,z2,z1,z3,z16,z5] (N (N (Q [7,z0,z15,z2,z1,z3,z192,z5]) [7,z0,z15,z2,z1,z3,z8,z5] (Q [7,z0,z15,z2,z1,z3,z30,z5])) [7,z0,z15,z2,z1,z3,z38,z5] (N (Q [7,z0,z15,z2,z1,z3,z5]) [7,z0,z15,z2,z1,z3,z5,z5] E))) [7,z0,z15,z2,z1,z3,z5,z220] (N (N (N (Q [7,z0,z15,z2,z1,z3,z5,z31]) [7,z0,z15,z2,z1,z3,z5,z42] (Q [7,z0,z15,z2,z1,z3,z5,z23])) [7,z0,z15,z2,z1,z3,z5,z12] (N (Q [7,z0,z15,z2,z1,z3,z5,z66]) [7,z0,z238,z2,z1,z46,z4,z3,z5] (Q [7,z0,z238,z2,z1,z4,z3,z5]))) [7,z0,z235,z2,z1,z47,z4,z3,z5] (N (N (Q [7,z0,z235,z2,z1,z4,z3,z5]) [7,z0,z105,z2,z1,z4,z3,z5] (Q [7,z0,z97,z2,z1,z4,z3,z5])) [7,z0,z259,z14,z2,z1,z4,z3,z5] (N (Q [7,z0,z259,z19,z2,z1,z4,z3,z5]) [7,z0,z259,z2,z1,z46,z4,z3,z5] E)))) [7,z0,z259,z2,z1,z4,z3,z5] (N (N (N (N (Q [7,z0,z219,z2,z1,z56,z4,z3,z5]) [7,z0,z219,z2,z1,z4,z3,z5] (Q [7,z0,z178,z10,z2,z1,z4,z3,z5])) [7,z0,z178,z10,z2,z4,z3,z5] (N (Q [7,z0,z178,z2,z1,z4,z3,z5]) [7,z0,z197,z14,z2,z1,z4,z3,z5] (Q [7,z0,z197,z28,z2,z1,z4,z3,z5]))) [7,z0,z197,z2,z1,z47,z4,z3,z5] (N (N (Q [7,z0,z197,z2,z1,z4,z3,z5]) [7,z0,z14,z14,z2,z1,z4,z3,z5] (Q [7,z0,z14,z10,z2,z1,z4,z3,z5])) [7,z0,z14,z10,z2,z4,z3,z5] (N (Q [7,z0,z14,z260,z2,z1,z4,z3,z5]) [7,z0,z14,z28,z2,z1,z4,z3,z5] E))) [7,z0,z14,z19,z2,z1,z4,z3,z5] (N (N (N (Q [7,z0,z14,z19,z1,z4,z3,z5]) [7,z0,z14,z2,z2,z1,z4,z3,z5] (Q [7,z0,z14,z2,z43,z1,z4,z3,z5])) [7,z0,z14,z2,z246,z1,z4,z3,z5] (N (Q [7,z0,z14,z2,z82,z1,z4,z3,z5]) [7,z0,z14,z2,z161,z1,z4,z3,z5] (Q [7,z0,z14,z2,z75,z1,z4,z3,z5]))) [7,z0,z14,z2,z1,z1,z4,z3,z5] (N (N (Q [7,z0,z14,z2,z1,3140811,z4,z3,z5]) [7,z0,z14,z2,z1,z56,z4,z3,z5] (Q [7,z0,z14,z2,z1,z47,z4,z3,z5])) [7,z0,z14,z2,z1,z46,z4,z3,z5] (N (Q [7,z0,z14,z2,z1,z46,z3,z5]) [7,z0,z14,z2,z1,z4,z4,z3,z5] E)))))
set_option maxRecDepth 100000 in
def S_85 : BT := (N (N (N (N (N (Q [7,z0,z14,z2,z1,z4,z29,z3,z5]) [7,z0,z14,z2,z1,z4,z3,z3,z5] (Q [7,z0,z14,z2,z1,z4,z3,z187,z5])) [7,z0,z14,z2,z1,z4,z3,z20,z5] (N (Q [7,z0,z14,z2,z1,z4,z3,z37,z5]) [7,z0,z14,z2,z1,z4,z3,z458,z5] (Q [7,z0,z14,z2,z1,z4,z3,z49,z5]))) [7,z0,z14,z2,z1,z4,z3,z16,z5] (N (N (Q [7,z0,z14,z2,z1,z4,z3,z8,z5]) [7,z0,z14,z2,z1,z4,z3,z30,z5] (Q [7,z0,z14,z2,z1,z4,z3,z38,z5])) [7,z0,z14,z2,z1,z4,z3,z53,z5] (N (Q [7,z0,z14,z2,z1,z4,z3,z5]) [7,z0,z14,z2,z1,z4,z3,z5,z5] E))) [7,z0,z14,z2,z1,z4,z3,z5,z31] (N (N (N (Q [7,z0,z14,z2,z1,z4,z3,z5,z65]) [7,z0,z14,z2,z1,z4,z3,z5,z42] (Q [7,z0,z14,z2,z1,z4,z3,z5,z52])) [7,z0,z14,z2,z1,z4,z3,z5,z23] (N (Q [7,z0,z14,z2,z1,z4,z3,z5,z12]) [7,z0,z14,z2,z1,z4,z3,z65] (Q [7,z0,z14,z2,z1,z3,z8,z5]))) [7,z0,z14,z2,z1,z3,z38,z5] (N (N (Q [7,z0,z14,z2,z1,z3,z53,z5]) [7,z0,z14,z82,z1,z4,z3,z5] (Q [7,z0,z14,z1,z4,z3,z37,z5])) [7,z0,z14,z1,z4,z3,z16,z5] (N (Q [7,z0,z14,z1,z4,z3,z38,z5]) [7,z0,z239,z10,z2,z1,z4,z3,z5] E)))) [7,z0,z239,z10,z2,z4,z3,z5] (N (N (N (N (Q [7,z0,z239,z2,z1,z4,z3,z5]) [7,z0,z71,z2,z1,z4,z44,z3,z5] (Q [7,z0,z71,z2,z1,z4,z3,z5])) [7,z0,z71,z1,z4,z44,z3,z5] (N (Q [7,z0,z71,z1,z4,z3,z5]) [7,z0,z221,z10,z2,z1,z4,z3,z5] (Q [7,z0,z221,z10,z2,z4,z3,z5]))) [7,z0,z221,z2,z1,z4,z3,z5] (N (N (Q [7,z0,z35,z2,z43,z1,z4,z3,z5]) [7,z0,z35,z2,z43,z1,z3,z5] (Q [7,z0,z35,z2,z1,z4,z3,z5])) [7,z0,z35,z2,z1,z3,z5] (N (Q [7,z0,z190,z10,z2,z1,z4,z3,z5]) [7,z0,z190,z10,z2,z4,z3,z5] E))) [7,z0,z190,z2,z1,z4,z3,z5] (N (N (N (Q [7,z0,z10,z10,z2,z1,z4,z3,z5]) [7,z0,z10,z10,z2,z4,z3,z5] (Q [7,z0,z10,z237,z2,z1,z4,z3,z5])) [7,z0,z10,z237,z2,z4,z3,z5] (N (Q [7,z0,z10,z28,z2,z1,z4,z3,z5]) [7,z0,z10,z28,z2,z4,z3,z5] (Q [7,z0,z10,z19,z2,z1,z4,z3,z5]))) [7,z0,z10,z19,z2,z4,z3,z5] (N (N (Q [7,z0,z10,z2,z2,z1,z4,z3,z5]) [7,z0,z10,z2,z2,z4,z3,z5] (Q [7,z0,z10,z2,z215,z1,z4,z3,z5])) [7,z0,z10,z2,z215,z4,z3,z5] (N (Q [7,z0,z10,z2,z43,z1,z4,z3,z5]) [7,z0,z10,z2,z43,z4,z3,z5] E)))))
set_option maxRecDepth 100000 in
def S_86 : BT := (N (N (N (N (N (Q [7,z0,z10,z2,z82,z4,z3,z5]) [7,z0,z10,z2,z161,z1,z4,z3,z5] (Q [7,z0,z10,z2,z161,z4,z3,z5])) [7,z0,z10,z2,z75,z1,z4,z3,z5] (N (Q [7,z0,z10,z2,z75,z4,z3,z5]) [7,z0,z10,z2,z1,z1,z4,z3,z5] (Q [7,z0,z10,z2,z1,z56,z4,z3,z5]))) [7,z0,z10,z2,z1,z47,z4,z3,z5] (N (N (Q [7,z0,z10,z2,z1,z46,z4,z3,z5]) [7,z0,z10,z2,z1,z4,z4,z3,z5] (Q [7,z0,z10,z2,z1,z4,z137,z3,z5])) [7,z0,z10,z2,z1,z4,z44,z3,z5] (N (Q [7,z0,z10,z2,z1,z4,z29,z3,z5]) [7,z0,z10,z2,z1,z4,z3,z3,z5] E))) [7,z0,z10,z2,z1,z4,z3,z20,z5] (N (N (N (Q [7,z0,z10,z2,z1,z4,z3,z37,z5]) [7,z0,z10,z2,z1,z4,z3,z49,z5] (Q [7,z0,z10,z2,z1,z4,z3,z16,z5])) [7,z0,z10,z2,z1,z4,z3,z8,z5] (N (Q [7,z0,z10,z2,z1,z4,z3,z208,z5]) [7,z0,z10,z2,z1,z4,z3,z30,z5] (Q [7,z0,z10,z2,z1,z4,z3,z38,z5]))) [7,z0,z10,z2,z1,z4,z3,z53,z5] (N (N (Q [7,z0,z10,z2,z1,z4,z3,z5]) [7,z0,z10,z2,z1,z4,z3,z5,z5] (Q [7,z0,z10,z2,z1,z4,z3,z5,z128])) [7,z0,z10,z2,z1,z4,z3,z5,z31] (N (Q [7,z0,z10,z2,z1,z4,z3,z5,z42]) [7,z0,z10,z2,z1,z4,z3,z5,z52] E)))) [7,z0,z10,z2,z1,z4,z3,z5,z23] (N (N (N (N (Q [7,z0,z10,z2,z1,z4,z3,z5,z12]) [7,z0,z10,z2,z1,z4,z3,z5,z66] (Q [7,z0,z10,z2,z56,z4,z3,z5])) [7,z0,z10,z2,z47,z4,z3,z5] (N (Q [7,z0,z10,z2,z46,z4,z3,z5]) [7,z0,z10,z2,z4,z4,z3,z5] (Q [7,z0,z10,z2,z4,z137,z3,z5]))) [7,z0,z10,z2,z4,z44,z3,z5] (N (N (Q [7,z0,z10,z2,z4,z29,z3,z5]) [7,z0,z10,z2,z4,z3,z3,z5] (Q [7,z0,z10,z2,z4,z3,z20,z5])) [7,z0,z10,z2,z4,z3,z37,z5] (N (Q [7,z0,z10,z2,z4,z3,z49,z5]) [7,z0,z10,z2,z4,z3,z16,z5] E))) [7,z0,z10,z2,z4,z3,z8,z5] (N (N (N (Q [7,z0,z10,z2,z4,z3,z208,z5]) [7,z0,z10,z2,z4,z3,z30,z5] (Q [7,z0,z10,z2,z4,z3,z38,z5])) [7,z0,z10,z2,z4,z3,z53,z5] (N (Q [7,z0,z10,z2,z4,z3,z5]) [7,z0,z10,z2,z4,z3,z5,z5] (Q [7,z0,z10,z2,z4,z3,z5,z128]))) [7,z0,z10,z2,z4,z3,z5,z31] (N (N (Q [7,z0,z10,z2,z4,z3,z5,z42]) [7,z0,z10,z2,z4,z3,z5,z52] (Q [7,z0,z10,z2,z4,z3,z5,z23])) [7,z0,z10,z2,z4,z3,z5,z12] (N (Q [7,z0,z10,z2,z4,z3,z5,z66]) [7,z0,z10,z82,z4,z3,z5] E)))))
set_option maxRecDepth 100000 in
def S_87 : BT := (N (N (N (N (N (Q [7,z0,z182,z2,z1,z4,z3,z5]) [7,z0,z237,z2,z1,z4,z3,z5] (Q [7,z0,z260,z2,z1,z4,z3,z5])) [7,z0,z298,z2,z161,z1,z4,z3,z5] (N (Q [7,z0,z298,z2,z1,z4,z3,z5]) [7,z0,z96,z28,z2,z1,z4,z3,z5] (Q [7,z0,z96,z19,z2,z1,z4,z3,z5]))) [7,z0,z96,z2,z1,z4,z29,z3,z5] (N (N (Q [7,z0,z96,z2,z1,z4,z3,z5]) [7,z0,z28,z28,z2,z1,z4,z3,z5] (Q [7,z0,z28,z19,z2,z1,z4,z3,z5])) [7,z0,z28,z2,z2,z1,z4,z3,z5] (N (Q [7,z0,z28,z2,z193,z1,z4,z3,z5]) [7,z0,z28,z2,z43,z1,z4,z3,z5] E))) [7,z0,z28,z2,z161,z1,z4,z3,z5] (N (N (N (Q [7,z0,z28,z2,z161,z1,z4,z5]) [7,z0,z28,z2,z75,z1,z4,z3,z5] (Q [7,z0,z28,z2,z1,z1,z4,z3,z5])) [7,z0,z28,z2,z1,z56,z4,z3,z5] (N (Q [7,z0,z28,z2,z1,z47,z4,z3,z5]) [7,z0,z28,z2,z1,z47,z4,z5] (Q [7,z0,z28,z2,z1,z46,z4,z3,z5]))) [7,z0,z28,z2,z1,z4,z4,z3,z5] (N (N (Q [7,z0,z28,z2,z1,z4,z44,z3,z5]) [7,z0,z28,z2,z1,z4,z29,z3,z5] (Q [7,z0,z28,z2,z1,z4,z3,z3,z5])) [7,z0,z28,z2,z1,z4,z3,z20,z5] (N (Q [7,z0,z28,z2,z1,z4,z3,z37,z5]) [7,z0,z28,z2,z1,z4,z3,z292,z5] E)))) [7,z0,z28,z2,z1,z4,z3,z49,z5] (N (N (N (N (Q [7,z0,z28,z2,z1,z4,z3,z16,z5]) [7,z0,z28,z2,z1,z4,z3,z118,z5] (Q [7,z0,z28,z2,z1,z4,z3,z8,z5])) [7,z0,z28,z2,z1,z4,z3,z30,z5] (N (Q [7,z0,z28,z2,z1,z4,z3,z38,z5]) [7,z0,z28,z2,z1,z4,z3,z53,z5] (Q [7,z0,z28,z2,z1,z4,z3,z5]))) [7,z0,z28,z2,z1,z4,z3,z5,z5] (N (N (Q [7,z0,z28,z2,z1,z4,z3,z5,z31]) [7,z0,z28,z2,z1,z4,z3,z5,z135] (Q [7,z0,z28,z2,z1,z4,z3,z5,z42])) [7,z0,z28,z2,z1,z4,z3,z5,z52] (N (Q [7,z0,z28,z2,z1,z4,z3,z5,z23]) [7,z0,z28,z2,z1,z4,z3,z5,z12] E))) [7,z0,z28,z2,z1,z4,z37,z5] (N (N (N (Q [7,z0,z28,z2,z1,z4,z5,z12]) [7,z0,z28,z1,z4,z3,z37,z5] (Q [7,z0,z28,z1,z4,z37,z5])) [7,z0,z117,z2,z1,z4,z3,z8,z5] (N (Q [7,z0,z117,z2,z1,z4,z3,z5]) [7,z0,z32,z2,z43,z1,z4,z3,z5] (Q [7,z0,z32,z2,z43,z1,z4,z5]))) [7,z0,z32,z2,z1,z4,z3,z5] (N (N (Q [7,z0,z32,z2,z1,z4,z5]) [7,z0,z213,z2,z1,z4,z3,z20,z5] (Q [7,z0,z213,z2,z1,z4,z3,z5])) [7,z0,z58,z2,z1,z4,z3,z30,z5] (N (Q [7,z0,z58,z2,z1,z4,z3,z5]) [7,z0,z58,z1,z4,z3,z30,z5] E)))))
set_option maxRecDepth 100000 in
def S_88 : BT := (N (N (N (N (N (Q [7,z0,z169,z2,z1,z4,z3,z49,z5]) [7,z0,z169,z2,z1,z4,z3,z5] (Q [7,z0,z170,z2,z1,z4,z3,z53,z5])) [7,z0,z170,z2,z1,z4,z3,z5] (N (Q [7,z0,z19,z19,z2,z1,z4,z3,z5]) [7,z0,z19,z2,z2,z1,z4,z3,z5] (Q [7,z0,z19,z2,z183,z1,z4,z3,z5]))) [7,z0,z19,z2,z43,z1,z4,z3,z5] (N (N (Q [7,z0,z19,z2,z75,z1,z4,z3,z5]) [7,z0,z19,z2,z1,z1,z4,z3,z5] (Q [7,z0,z19,z2,z1,z56,z4,z3,z5])) [7,z0,z19,z2,z1,z47,z4,z3,z5] (N (Q [7,z0,z19,z2,z1,z46,z4,z3]) [7,z0,z19,z2,z1,z46,z4,z3,z5] E))) [7,z0,z19,z2,z1,z4,z4,z3,z5] (N (N (N (Q [7,z0,z19,z2,z1,z4,z44,z3,z5]) [7,z0,z19,z2,z1,z4,z29,z3,z5] (Q [7,z0,z19,z2,z1,z4,z3,z3,z5])) [7,z0,z19,z2,z1,z4,z3,z20,z5] (N (Q [7,z0,z19,z2,z1,z4,z3,z155,z5]) [7,z0,z19,z2,z1,z4,z3,z37,z5] (Q [7,z0,z19,z2,z1,z4,z3,z49,z5]))) [7,z0,z19,z2,z1,z4,z3,z86,z5] (N (N (Q [7,z0,z19,z2,z1,z4,z3,z16,z5]) [7,z0,z19,z2,z1,z4,z3,z8,z5] (Q [7,z0,z19,z2,z1,z4,z3,z30,z5])) [7,z0,z19,z2,z1,z4,z3,z61,z5] (N (Q [7,z0,z19,z2,z1,z4,z3,z38,z5]) [7,z0,z19,z2,z1,z4,z3,z53,z5] E)))) [7,z0,z19,z2,z1,z4,z3,z5] (N (N (N (N (Q [7,z0,z19,z2,z1,z4,z3,z5,z5]) [7,z0,z19,z2,z1,z4,z3,z5,z31] (Q [7,z0,z19,z2,z1,z4,z3,z5,z42])) [7,z0,z19,z2,z1,z4,z3,z5,z52] (N (Q [7,z0,z19,z2,z1,z4,z3,z5,z23]) [7,z0,z19,z2,z1,z4,z3,z5,z12] (Q [7,z0,z19,z2,z1,z4,z3,z42]))) [7,z0,z19,z2,z1,z4,z3,z52] (N (N (Q [7,z0,z19,z2,z1,z4,z3,z12]) [7,z0,z19,z2,z1,z3,z61,z5] (Q [7,z0,z19,z2,z4,z3,z86,z5])) [7,z0,z19,z1,z4,z3,z5,z42] (N (Q [7,z0,z19,z1,z4,z3,z42]) [7,z0,z145,z2,z1,z4,z3,z5] E))) [7,z0,z145,z2,z1,z4,z3,z5,z31] (N (N (N (Q [7,z0,z36,z2,z1,z4,z3,z5]) [7,z0,z36,z2,z1,z4,z3,z5,z52] (Q [7,z0,z36,z1,z4,z3,z5])) [7,z0,z36,z1,z4,z3,z5,z52] (N (Q [7,z0,z18,z2,z1,z4,z3,z5]) [7,z0,z18,z2,z1,z4,z3,z5,z23] (Q [7,z0,z18,z1,z4,z3,z5]))) [7,z0,z18,z1,z4,z3,z5,z23] (N (N (Q [7,z0,z258,z2,z1,z4,z3,z5]) [7,z0,z258,z2,z1,z4,z3,z5,z12] (Q [7,z0,z2,z2,z2,z1,z4,z3,z5])) [7,z0,z2,z2,z43,z1,z4,z3,z5] (N (Q [7,z0,z2,z2,z1,z1,z4,z3,z5]) [7,z0,z2,z2,z1,z56,z4,z3,z5] E)))))
set_option maxRecDepth 100000 in
def S_89 : BT := (N (N (N (N (N (Q [7,z0,z2,z2,z1,z46,z4,z3,z5]) [7,z0,z2,z2,z1,z4,z4,z3,z5] (Q [7,z0,z2,z2,z1,z4,z44,z3,z5])) [7,z0,z2,z2,z1,z4,z29,z3,z5] (N (Q [7,z0,z2,z2,z1,z4,z3,z3,z5]) [7,z0,z2,z2,z1,z4,z3,z20,z5] (Q [7,z0,z2,z2,z1,z4,z3,z37,z5]))) [7,z0,z2,z2,z1,z4,z3,z49,z5] (N (N (Q [7,z0,z2,z2,z1,z4,z3,z16,z5]) [7,z0,z2,z2,z1,z4,z3,z8,z5] (Q [7,z0,z2,z2,z1,z4,z3,z30,z5])) [7,z0,z2,z2,z1,z4,z3,z38,z5] (N (Q [7,z0,z2,z2,z1,z4,z3,z53,z5]) [7,z0,z2,z2,z1,z4,z3,z5] E))) [7,z0,z2,z2,z1,z4,z3,z5,z5] (N (N (N (Q [7,z0,z2,z2,z1,z4,z3,z5,z31]) [7,z0,z2,z2,z1,z4,z3,z5,z42] (Q [7,z0,z2,z2,z1,z4,z3,z5,z52])) [7,z0,z2,z2,z1,z4,z3,z5,z23] (N (Q [7,z0,z2,z2,z1,z4,z3,z5,z12]) [7,z0,z2,z55,z1,z4,z3,z5] (Q [7,z0,z2,z212,z1,z4,z3,z5]))) [7,z0,z2,z226,z1,z4,z3,z5] (N (N (Q [7,z0,z2,z214,z1,z4,z3,z5]) [7,z0,z2,z193,z1,z4,z3,z5] (Q [7,z0,z2,z154,z1,z4,z3,z5])) [7,z0,z2,z215,z1,z4,z3,z5] (N (Q [7,z0,z2,z45,z43,z1,z4,z3]) [7,z0,z2,z45,z43,z1,z4,z3,z5] E)))) [7,z0,z2,z45,z1,z4,z3] (N (N (N (N (Q [7,z0,z2,z45,z1,z4,z3,z5]) [7,z0,z2,z280,z1,z4,z3,z5] (Q [7,z0,z2,z183,z1,z4,z3,z5])) [7,z0,z2,z160,z1,z4,z3,z5] (N (Q [7,z0,z2,z216,z1,z4,z3,z5]) [7,z0,z2,z43,z43,z1,z4,z3,z5] (Q [7,z0,z2,z43,z1,z56,z4,z3,z5]))) [7,z0,z2,z43,z1,z47,z4,z3,z5] (N (N (Q [7,z0,z2,z43,z1,z46,z4,z3,z5]) [7,z0,z2,z43,z1,z4,z4,z3,z5] (Q [7,z0,z2,z43,z1,z4,z44,z3,z5])) [7,z0,z2,z43,z1,z4,z29,z3,z5] (N (Q [7,z0,z2,z43,z1,z4,z3,z3,z5]) [7,z0,z2,z43,z1,z4,z3,z20,z5] E))) [7,z0,z2,z43,z1,z4,z3,z37,z5] (N (N (N (Q [7,z0,z2,z43,z1,z4,z3,z49,z5]) [7,z0,z2,z43,z1,z4,z3,z16,z5] (Q [7,z0,z2,z43,z1,z4,z3,z8,z5])) [7,z0,z2,z43,z1,z4,z3,z30,z5] (N (Q [7,z0,z2,z43,z1,z4,z3,z38,z5]) [7,z0,z2,z43,z1,z4,z3,z53,z5] (Q [7,z0,z2,z43,z1,z4,z3,z5]))) [7,z0,z2,z43,z1,z4,z3,z5,z5] (N (N (Q [7,z0,z2,z43,z1,z4,z3,z5,z31]) [7,z0,z2,z43,z1,z4,z3,z5,z42] (Q [7,z0,z2,z43,z1,z4,z3,z5,z138])) [7,z0,z2,z43,z1,z4,z3,z5,z52] (N (Q [7,z0,z2,z43,z1,z4,z3,z5,z23]) [7,z0,z2,z43,z1,z4,z3,z5,z12] E)))))
set_option maxRecDepth 100000 in
def S_90 : BT := (N (N (N (N (N (Q [7,z0,z2,z1,z224,z47,z4,z3,z5]) [7,z0,z2,z1,z224,z46,z4,z3,z5] (Q [7,z0,z2,z1,z224,z4,z29,z3,z5])) [7,z0,z2,z1,z224,z4,z3,z5] (N (Q [7,z0,z2,z1,z176,z4,z3,z20,z5]) [7,z0,z2,z1,z176,z4,z3,z5] (Q [7,z0,z2,z1,z47,z47,z4,z3,z5]))) [7,z0,z2,z1,z47,z46,z4,z3,z5] (N (N (Q [7,z0,z2,z1,z47,z4,z4,z3,z5]) [7,z0,z2,z1,z47,z4,z255,z3,z5] (Q [7,z0,z2,z1,z47,z4,z44,z3,z5])) [7,z0,z2,z1,z47,z4,z29,z3,z5] (N (Q [7,z0,z2,z1,z47,z4,z29,z5]) [7,z0,z2,z1,z47,z4,z3,z3,z5] E))) [7,z0,z2,z1,z47,z4,z3,z20,z5] (N (N (N (Q [7,z0,z2,z1,z47,z4,z3,z279,z5]) [7,z0,z2,z1,z47,z4,z3,z37,z5] (Q [7,z0,z2,z1,z47,z4,z3,z16,z5])) [7,z0,z2,z1,z47,z4,z3,z8,z5] (N (Q [7,z0,z2,z1,z47,z4,z3,z30,z5]) [7,z0,z2,z1,z47,z4,z3,z38,z5] (Q [7,z0,z2,z1,z47,z4,z3,z5]))) [7,z0,z2,z1,z47,z4,z3,z5,z5] (N (N (Q [7,z0,z2,z1,z47,z4,z3,z5,z31]) [7,z0,z2,z1,z47,z4,z3,z5,z42] (Q [7,z0,z2,z1,z47,z4,z3,z5,z41])) [7,z0,z2,z1,z47,z4,z3,z5,z23] (N (Q [7,z0,z2,z1,z47,z4,z3,z5,z12]) [7,z0,z2,z1,z47,z4,z3,z41] E)))) [7,z0,z2,z1,z47,z4,z8,z5] (N (N (N (N (Q [7,z0,z2,z1,z47,z4,z30,z5]) [7,z0,z2,z1,z47,z3,z8,z5] (Q [7,z0,z2,z1,z172,z4,z3,z37,z5])) [7,z0,z2,z1,z172,z4,z3,z5] (N (Q [7,z0,z2,z1,z107,z4,z3,z16,z5]) [7,z0,z2,z1,z107,z4,z3,z5] (Q [7,z0,z2,z1,z102,z4,z44,z3,z5]))) [7,z0,z2,z1,z102,z4,z3,z5] (N (N (Q [7,z0,z2,z1,z46,z46,z4,z3,z5]) [7,z0,z2,z1,z46,z4,z4,z3,z5] (Q [7,z0,z2,z1,z46,z4,z120,z3,z5])) [7,z0,z2,z1,z46,z4,z44,z3,z5] (N (Q [7,z0,z2,z1,z46,z4,z29,z3,z5]) [7,z0,z2,z1,z46,z4,z3,z3,z5] E))) [7,z0,z2,z1,z46,z4,z3,z20,z5] (N (N (N (Q [7,z0,z2,z1,z46,z4,z3,z37,z5]) [7,z0,z2,z1,z46,z4,z3,z16,z5] (Q [7,z0,z2,z1,z46,z4,z3,z40,z5])) [7,z0,z2,z1,z46,z4,z3,z8,z5] (N (Q [7,z0,z2,z1,z46,z4,z3,z30,z5]) [7,z0,z2,z1,z46,z4,z3,z198,z5] (Q [7,z0,z2,z1,z46,z4,z3,z38,z5]))) [7,z0,z2,z1,z46,z4,z3,z5] (N (N (Q [7,z0,z2,z1,z46,z4,z3,z5,z5]) [7,z0,z2,z1,z46,z4,z3,z5,z31] (Q [7,z0,z2,z1,z46,z4,z3,z5,z42])) [7,z0,z2,z1,z46,z4,z3,z5,z23] (N (Q [7,z0,z2,z1,z46,z4,z3,z5,z12]) [7,z0,z2,z1,z46,z4,z3,z23] E)))))
set_option maxRecDepth 100000 in
def S_91 : BT := (N (N (N (N (N (Q [7,z0,z2,z1,z46,z3,z5,z23]) [7,z0,z2,z1,z278,z4,z3,z5] (Q [7,z0,z2,z1,z278,z4,z3,z5,z31])) [7,z0,z2,z1,z48,z4,z3,z5] (N (Q [7,z0,z2,z1,z48,z4,z3,z5,z42]) [7,z0,z2,z1,z48,z3,z5] (Q [7,z0,z2,z1,z48,z3,z5,z42]))) [7,z0,z2,z1,z195,z4,z3,z5] (N (N (Q [7,z0,z2,z1,z195,z4,z3,z5,z12]) [7,z0,z2,z1,z103,z4,z3,z30,z5] (Q [7,z0,z2,z1,z103,z4,z3,z5])) [7,z0,z2,z1,z103,z3,z30,z5] (N (Q [7,z0,z2,z1,z103,z3,z5]) [7,z0,z2,z1,z4,z4,z4,z3,z5] E))) [7,z0,z2,z1,z4,z4,z44,z3,z5] (N (N (N (Q [7,z0,z2,z1,z4,z4,z29,z3,z5]) [7,z0,z2,z1,z4,z4,z3,z3,z5] (Q [7,z0,z2,z1,z4,z4,z3,z20,z5])) [7,z0,z2,z1,z4,z4,z3,z37,z5] (N (Q [7,z0,z2,z1,z4,z4,z3,z16,z5]) [7,z0,z2,z1,z4,z4,z3,z8,z5] (Q [7,z0,z2,z1,z4,z4,z3,z30,z5]))) [7,z0,z2,z1,z4,z4,z3,z38,z5] (N (N (Q [7,z0,z2,z1,z4,z4,z3,z5]) [7,z0,z2,z1,z4,z4,z3,z5,z5] (Q [7,z0,z2,z1,z4,z4,z3,z5,z31])) [7,z0,z2,z1,z4,z4,z3,z5,z42] (N (Q [7,z0,z2,z1,z4,z4,z3,z5,z23]) [7,z0,z2,z1,z4,z4,z3,z5,z12] E)))) [7,z0,z2,z1,z4,z33,z3,z5] (N (N (N (N (Q [7,z0,z2,z1,z4,z114,z3,z5]) [7,z0,z2,z1,z4,z137,z3,z5] (Q [7,z0,z2,z1,z4,z242,z3,z5])) [7,z0,z2,z1,z4,z168,z3,z5] (N (Q [7,z0,z2,z1,z4,z94,z44,z3,z5]) [7,z0,z2,z1,z4,z94,z3,z5] (Q [7,z0,z2,z1,z4,z120,z3,z5]))) [7,z0,z2,z1,z4,z159,z3,z5] (N (N (Q [7,z0,z2,z1,z4,z255,z3,z5]) [7,z0,z2,z1,z4,z44,z44,z3,z5] (Q [7,z0,z2,z1,z4,z44,z29,z3,z5])) [7,z0,z2,z1,z4,z44,z3,z3,z5] (N (Q [7,z0,z2,z1,z4,z44,z3,z20,z5]) [7,z0,z2,z1,z4,z44,z3,z37,z5] E))) [7,z0,z2,z1,z4,z44,z3,z16,z5] (N (N (N (Q [7,z0,z2,z1,z4,z44,z3,z8,z5]) [7,z0,z2,z1,z4,z44,z3,z30,z5] (Q [7,z0,z2,z1,z4,z44,z3,z175,z5])) [7,z0,z2,z1,z4,z44,z3,z38,z5] (N (Q [7,z0,z2,z1,z4,z44,z3,z5]) [7,z0,z2,z1,z4,z44,z3,z5,z5] (Q [7,z0,z2,z1,z4,z44,z3,z5,z31]))) [7,z0,z2,z1,z4,z44,z3,z5,z42] (N (N (Q [7,z0,z2,z1,z4,z44,z3,z5,z23]) [7,z0,z2,z1,z4,z44,z3,z5,z88] (Q [7,z0,z2,z1,z4,z44,z3,z5,z12])) [7,z0,z2,z1,z4,z44,z3,z5,z66] (N (Q [7,z0,z2,z1,z4,z236,z3,z5]) [7,z0,z2,z1,z4,z29,z29,z3,z5] E)))))
set_option maxRecDepth 100000 in
def S_92 : BT := (N (N (N (N (N (Q [7,z0,z2,z1,z4,z29,z3,z20,z5]) [7,z0,z2,z1,z4,z29,z3,z261,z5] (Q [7,z0,z2,z1,z4,z29,z3,z37,z5])) [7,z0,z2,z1,z4,z29,z3,z16,z5] (N (Q [7,z0,z2,z1,z4,z29,z3,z27,z5]) [7,z0,z2,z1,z4,z29,z3,z8,z5] (Q [7,z0,z2,z1,z4,z29,z3,z62,z5]))) [7,z0,z2,z1,z4,z29,z3,z30,z5] (N (N (Q [7,z0,z2,z1,z4,z29,z3,z38,z5]) [7,z0,z2,z1,z4,z29,z3,z5] (Q [7,z0,z2,z1,z4,z29,z3,z5,z5])) [7,z0,z2,z1,z4,z29,z3,z5,z31] (N (Q [7,z0,z2,z1,z4,z29,z3,z5,z42]) [7,z0,z2,z1,z4,z29,z3,z5,z23] E))) [7,z0,z2,z1,z4,z29,z3,z5,z12] (N (N (N (Q [7,z0,z2,z1,z4,z29,z3,z12]) [7,z0,z2,z1,z4,z29,z5,z12] (Q [7,z0,z2,z1,z4,z24,z3,z5])) [7,z0,z2,z1,z4,z24,z3,z5,z31] (N (Q [7,z0,z2,z1,z4,z24,z5]) [7,z0,z2,z1,z4,z24,z5,z31] (Q [7,z0,z2,z1,z4,z274,z3,z5]))) [7,z0,z2,z1,z4,z274,z3,z5,z42] (N (N (Q [7,z0,z2,z1,z4,z234,z3,z20,z5]) [7,z0,z2,z1,z4,z234,z3,z5] (Q [7,z0,z2,z1,z4,z63,z3,z5])) [7,z0,z2,z1,z4,z63,z3,z5,z23] (N (Q [7,z0,z2,z1,z4,z63,z5]) [7,z0,z2,z1,z4,z63,z5,z23] E)))) [7,z0,z2,z1,z4,z79,z3,z16,z5] (N (N (N (N (Q [7,z0,z2,z1,z4,z79,z3,z38,z5]) [7,z0,z2,z1,z4,z79,z3,z5] (Q [7,z0,z2,z1,z4,z79,z16,z5])) [7,z0,z2,z1,z4,z79,z38,z5] (N (Q [7,z0,z2,z1,z4,z79,z5]) [7,z0,z2,z1,z4,z3,z3,z3,z5] (Q [7,z0,z2,z1,z4,z3,z3,z20,z5]))) [7,z0,z2,z1,z4,z3,z3,z37,z5] (N (N (Q [7,z0,z2,z1,z4,z3,z3,z16,z5]) [7,z0,z2,z1,z4,z3,z3,z8,z5] (Q [7,z0,z2,z1,z4,z3,z3,z30,z5])) [7,z0,z2,z1,z4,z3,z3,z38,z5] (N (Q [7,z0,z2,z1,z4,z3,z3,z5]) [7,z0,z2,z1,z4,z3,z3,z5,z5] E))) [7,z0,z2,z1,z4,z3,z3,z5,z31] (N (N (N (Q [7,z0,z2,z1,z4,z3,z3,z5,z42]) [7,z0,z2,z1,z4,z3,z3,z5,z23] (Q [7,z0,z2,z1,z4,z3,z3,z5,z12])) [7,z0,z2,z1,z4,z3,z187,z5] (N (Q [7,z0,z2,z1,z4,z3,z148,z5]) [7,z0,z2,z1,z4,z3,z184,z20,z5] (Q [7,z0,z2,z1,z4,z3,z184,z5]))) [7,z0,z2,z1,z4,z3,z20,z20,z5] (N (N (Q [7,z0,z2,z1,z4,z3,z20,z136,z5]) [7,z0,z2,z1,z4,z3,z20,z262,z5] (Q [7,z0,z2,z1,z4,z3,z20,z37,z5])) [7,z0,z2,z1,z4,z3,z20,z16,z5] (N (Q [7,z0,z2,z1,z4,z3,z20,z8,z5]) [7,z0,z2,z1,z4,z3,z20,z222,z5] E)))))
set_option maxRecDepth 100000 in
def S_93 : BT := (N (N (N (N (N (Q [7,z0,z2,z1,z4,z3,z20,z38,z5]) [7,z0,z2,z1,z4,z3,z20,z5] (Q [7,z0,z2,z1,z4,z3,z20,z5,z5])) [7,z0,z2,z1,z4,z3,z20,z5,z31] (N (Q [7,z0,z2,z1,z4,z3,z20,z5,z42]) [7,z0,z2,z1,z4,z3,z20,z5,z95] (Q [7,z0,z2,z1,z4,z3,z20,z5,z23]))) [7,z0,z2,z1,z4,z3,z20,z5,z12] (N (N (Q [7,z0,z2,z1,z4,z3,z20,z5,z66]) [7,z0,z2,z1,z4,z3,z136,z5] (Q [7,z0,z2,z1,z4,z3,z251,z5])) [7,z0,z2,z1,z4,z3,z167,z5] (N (Q [7,z0,z2,z1,z4,z3,z277,z5]) [7,z0,z2,z1,z4,z3,z243,z37,z5] E))) [7,z0,z2,z1,z4,z3,z243,z5] (N (N (N (Q [7,z0,z2,z1,z4,z3,z261,z5]) [7,z0,z2,z1,z4,z3,z262,z5] (Q [7,z0,z2,z1,z4,z3,z279,z5])) [7,z0,z2,z1,z4,z3,z509,z5] (N (Q [7,z0,z2,z1,z4,z3,z155,z5]) [7,z0,z2,z1,z4,z3,z37,z37,z5] (Q [7,z0,z2,z1,z4,z3,z37,z49,z5]))) [7,z0,z2,z1,z4,z3,z37,z16,z5] (N (N (Q [7,z0,z2,z1,z4,z3,z37,z129,z5]) [7,z0,z2,z1,z4,z3,z37,z8,z5] (Q [7,z0,z2,z1,z4,z3,z37,z30,z5])) [7,z0,z2,z1,z4,z3,z37,z38,z5] (N (Q [7,z0,z2,z1,z4,z3,z37,z199,z5]) [7,z0,z2,z1,z4,z3,z37,z53,z5] E)))) [7,z0,z2,z1,z4,z3,z37,z5] (N (N (N (N (Q [7,z0,z2,z1,z4,z3,z37,z5,z5]) [7,z0,z2,z1,z4,z3,z37,z5,z31] (Q [7,z0,z2,z1,z4,z3,z37,z5,z42])) [7,z0,z2,z1,z4,z3,z37,z5,z52] (N (Q [7,z0,z2,z1,z4,z3,z37,z5,z23]) [7,z0,z2,z1,z4,z3,z37,z5,z12] (Q [7,z0,z2,z1,z4,z3,z37,z5,z177]))) [7,z0,z2,z1,z4,z3,z37,z5,z66] (N (N (Q [7,z0,z2,z1,z4,z3,z64,z16,z5]) [7,z0,z2,z1,z4,z3,z64,z5] (Q [7,z0,z2,z1,z4,z3,z227,z5])) [7,z0,z2,z1,z4,z3,z16,z16,z5] (N (Q [7,z0,z2,z1,z4,z3,z16,z129,z5]) [7,z0,z2,z1,z4,z3,z16,z8,z5] E))) [7,z0,z2,z1,z4,z3,z16,z30,z5] (N (N (N (Q [7,z0,z2,z1,z4,z3,z16,z38,z5]) [7,z0,z2,z1,z4,z3,z16,z85,z5] (Q [7,z0,z2,z1,z4,z3,z16,z5])) [7,z0,z2,z1,z4,z3,z16,z5,z5] (N (Q [7,z0,z2,z1,z4,z3,z16,z5,z31]) [7,z0,z2,z1,z4,z3,z16,z5,z42] (Q [7,z0,z2,z1,z4,z3,z16,z5,z23]))) [7,z0,z2,z1,z4,z3,z16,z5,z218] (N (N (Q [7,z0,z2,z1,z4,z3,z16,z5,z12]) [7,z0,z2,z1,z4,z3,z16,z5,z66] (Q [7,z0,z2,z1,z4,z3,z129,z5])) [7,z0,z2,z1,z4,z3,z358,z5] (N (Q [7,z0,z2,z1,z4,z3,z192,z5]) [7,z0,z2,z1,z4,z3,z111,z8,z5] E)))))
set_option maxRecDepth 100000 in
def S_94 : BT := (N (N (N (N (N (Q [7,z0,z2,z1,z4,z3,z27,z5]) [7,z0,z2,z1,z4,z3,z118,z5] (Q [7,z0,z2,z1,z4,z3,z40,z5])) [7,z0,z2,z1,z4,z3,z204,z5] (N (Q [7,z0,z2,z1,z4,z3,z8,z8,z5]) [7,z0,z2,z1,z4,z3,z8,z30,z5] (Q [7,z0,z2,z1,z4,z3,z8,z175,z5]))) [7,z0,z2,z1,z4,z3,z8,z38,z5] (N (N (Q [7,z0,z2,z1,z4,z3,z8,z199,z5]) [7,z0,z2,z1,z4,z3,z8,z5] (Q [7,z0,z2,z1,z4,z3,z8,z5,z5])) [7,z0,z2,z1,z4,z3,z8,z5,z31] (N (Q [7,z0,z2,z1,z4,z3,z8,z5,z42]) [7,z0,z2,z1,z4,z3,z8,z5,z23] E))) [7,z0,z2,z1,z4,z3,z8,z5,z12] (N (N (N (Q [7,z0,z2,z1,z4,z3,z8,z5,z196]) [7,z0,z2,z1,z4,z3,z208,z5] (Q [7,z0,z2,z1,z4,z3,z222,z5])) [7,z0,z2,z1,z4,z3,z515,z5] (N (Q [7,z0,z2,z1,z4,z3,z34]) [7,z0,z2,z1,z4,z3,z34,z30] (Q [7,z0,z2,z1,z4,z3,z34,z30,z5]))) [7,z0,z2,z1,z4,z3,z34,z5] (N (N (Q [7,z0,z2,z1,z4,z3,z62,z5]) [7,z0,z2,z1,z4,z3,z51,z5] (Q [7,z0,z2,z1,z4,z3,z30,z30,z5])) [7,z0,z2,z1,z4,z3,z30,z175,z5] (N (Q [7,z0,z2,z1,z4,z3,z30,z38,z5]) [7,z0,z2,z1,z4,z3,z30,z5] E)))) [7,z0,z2,z1,z4,z3,z30,z5,z5] (N (N (N (N (Q [7,z0,z2,z1,z4,z3,z30,z5,z31]) [7,z0,z2,z1,z4,z3,z30,z5,z42] (Q [7,z0,z2,z1,z4,z3,z30,z5,z23])) [7,z0,z2,z1,z4,z3,z30,z5,z12] (N (Q [7,z0,z2,z1,z4,z3,z30,z5,z217]) [7,z0,z2,z1,z4,z3,z30,z5,z66] (Q [7,z0,z2,z1,z4,z3,z175,z5]))) [7,z0,z2,z1,z4,z3,z253,z5] (N (N (Q [7,z0,z2,z1,z4,z3,z77]) [7,z0,z2,z1,z4,z3,z77,z38] (Q [7,z0,z2,z1,z4,z3,z77,z38,z5])) [7,z0,z2,z1,z4,z3,z77,z5] (N (Q [7,z0,z2,z1,z4,z3,z198,z5]) [7,z0,z2,z1,z4,z3,z61,z5] E))) [7,z0,z2,z1,z4,z3,z38,z38,z5] (N (N (N (Q [7,z0,z2,z1,z4,z3,z38,z199,z5]) [7,z0,z2,z1,z4,z3,z38,z53,z5] (Q [7,z0,z2,z1,z4,z3,z38,z85,z5])) [7,z0,z2,z1,z4,z3,z38,z5] (N (Q [7,z0,z2,z1,z4,z3,z38,z5,z5]) [7,z0,z2,z1,z4,z3,z38,z5,z31] (Q [7,z0,z2,z1,z4,z3,z38,z5,z42]))) [7,z0,z2,z1,z4,z3,z38,z5,z52] (N (N (Q [7,z0,z2,z1,z4,z3,z38,z5,z23]) [7,z0,z2,z1,z4,z3,z38,z5,z223] (Q [7,z0,z2,z1,z4,z3,z38,z5,z12])) [7,z0,z2,z1,z4,z3,z38,z5,z66] (N (Q [7,z0,z2,z1,z4,z3,z199,z5]) [7,z0,z2,z1,z4,z3,z85,z5] E)))))
set_option maxRecDepth 100000 in
def S_95 : BT := (N (N (N (N (N (Q [7,z0,z2,z1,z4,z3,z5,z5]) [7,z0,z2,z1,z4,z3,z5,z5,z5] (Q [7,z0,z2,z1,z4,z3,z5,z5,z31])) [7,z0,z2,z1,z4,z3,z5,z5,z42] (N (Q [7,z0,z2,z1,z4,z3,z5,z5,z23]) [7,z0,z2,z1,z4,z3,z5,z5,z12] (Q [7,z0,z2,z1,z4,z3,z5,z185]))) [7,z0,z2,z1,z4,z3,z5,z220] (N (N (Q [7,z0,z2,z1,z4,z3,z5,z244]) [7,z0,z2,z1,z4,z3,z5,z128] (Q [7,z0,z2,z1,z4,z3,z5,z186])) [7,z0,z2,z1,z4,z3,z5,z21] (N (Q [7,z0,z2,z1,z4,z3,z5,z31]) [7,z0,z2,z1,z4,z3,z5,z31,z31] E))) [7,z0,z2,z1,z4,z3,z5,z31,z42] (N (N (N (Q [7,z0,z2,z1,z4,z3,z5,z31,z138]) [7,z0,z2,z1,z4,z3,z5,z31,z23] (Q [7,z0,z2,z1,z4,z3,z5,z31,z88])) [7,z0,z2,z1,z4,z3,z5,z31,z12] (N (Q [7,z0,z2,z1,z4,z3,z5,z31,z217]) [7,z0,z2,z1,z4,z3,z5,z126] (Q [7,z0,z2,z1,z4,z3,z5,z65]))) [7,z0,z2,z1,z4,z3,z5,z135] (N (N (Q [7,z0,z2,z1,z4,z3,z5,z42]) [7,z0,z2,z1,z4,z3,z5,z42,z42] (Q [7,z0,z2,z1,z4,z3,z5,z42,z138])) [7,z0,z2,z1,z4,z3,z5,z42,z52] (N (Q [7,z0,z2,z1,z4,z3,z5,z42,z23]) [7,z0,z2,z1,z4,z3,z5,z42,z218] E)))) [7,z0,z2,z1,z4,z3,z5,z42,z223] (N (N (N (N (Q [7,z0,z2,z1,z4,z3,z5,z42,z12]) [7,z0,z2,z1,z4,z3,z5,z42,z177] (Q [7,z0,z2,z1,z4,z3,z5,z95])) [7,z0,z2,z1,z4,z3,z5,z174] (N (Q [7,z0,z2,z1,z4,z3,z5,z138]) [7,z0,z2,z1,z4,z3,z5,z41] (Q [7,z0,z2,z1,z4,z3,z5,z23]))) [7,z0,z2,z1,z4,z3,z5,z23,z23] (N (N (Q [7,z0,z2,z1,z4,z3,z5,z23,z88]) [7,z0,z2,z1,z4,z3,z5,z23,z223] (Q [7,z0,z2,z1,z4,z3,z5,z23,z12])) [7,z0,z2,z1,z4,z3,z5,z23,z196] (N (Q [7,z0,z2,z1,z4,z3,z5,z88]) [7,z0,z2,z1,z4,z3,z5,z218] E))) [7,z0,z2,z1,z4,z3,z5,z223] (N (N (N (Q [7,z0,z2,z1,z4,z3,z5,z12]) [7,z0,z2,z1,z4,z3,z5,z12,z12] (Q [7,z0,z2,z1,z4,z3,z5,z12,z217])) [7,z0,z2,z1,z4,z3,z5,z12,z177] (N (Q [7,z0,z2,z1,z4,z3,z5,z12,z196]) [7,z0,z2,z1,z4,z3,z5,z217] (Q [7,z0,z2,z1,z4,z3,z5,z177]))) [7,z0,z2,z1,z4,z3,z5,z196] (N (N (Q [7,z0,z2,z1,z4,z3,z5,z66]) [7,z0,z2,z1,z4,z3,z21] (Q [7,z0,z2,z1,z4,z3,z31,z12])) [7,z0,z2,z1,z4,z3,z65] (N (Q [7,z0,z2,z1,z4,z3,z42,z23]) [7,z0,z2,z1,z4,z3,z41] E)))))
set_option maxRecDepth 100000 in
def S_96 : BT := (N (N (N (N (N (Q [7,z0,z2,z1,z4,z40,z5]) [7,z0,z2,z1,z4,z8,z5,z12] (Q [7,z0,z2,z1,z4,z51,z5])) [7,z0,z2,z1,z4,z30,z5,z12] (N (Q [7,z0,z2,z1,z33,z3,z5]) [7,z0,z2,z1,z44,z3,z8,z5] (Q [7,z0,z2,z1,z29,z3,z27,z5]))) [7,z0,z2,z1,z3,z27,z5] (N (N (Q [7,z0,z2,z1,z3,z8,z5,z23]) [7,z0,z2,z1,z3,z61,z5] (Q [7,z0,z2,z1,z3,z38,z5,z23])) [7,z0,z2,z25,z4,z3,z5] (N (Q [7,z0,z2,z56,z4,z3,z49,z5]) [7,z0,z2,z46,z4,z3,z70,z5] E))) [7,z0,z2,z4,z29,z3,z131,z5] (N (N (N (Q [7,z0,z2,z4,z3,z131,z5]) [7,z0,z2,z4,z3,z49,z5,z52] (Q [7,z0,z2,z4,z3,z86,z5])) [7,z0,z2,z4,z3,z16,z5,z52] (N (Q [7,z0,z2,z4,z3,z70,z5]) [7,z0,z2,z4,z3,z53,z5,z52] (Q [7,z17,z2,z1,z4,z3,z20,z5]))) [7,z17,z2,z1,z4,z20,z5] (N (N (Q [7,z6,z2,z1,z4,z3,z20,z5]) [7,z15,z2,z1,z4,z3,z20,z5] (Q [7,z15,z2,z1,z3,z20,z5])) [7,z14,z2,z1,z4,z3,z20,z5] (N (Q [7,z10,z2,z1,z4,z3,z20,z5]) [7,z10,z2,z4,z3,z20,z5] E)))) [7,z28,z2,z1,z4,z3,z20,z5] (N (N (N (N (Q [7,z213,z2,z1,z4,z3,z20,z5]) [7,z19,z2,z1,z4,z3,z20,z5] (Q [7,z2,z2,z1,z4,z3,z20,z5])) [7,z2,z43,z1,z4,z3,z20,z5] (N (Q [7,z2,z1,z176,z4,z3,z20,z5]) [7,z2,z1,z47,z4,z3,z20,z5] (Q [7,z2,z1,z46,z4,z120,z3,z5]))) [7,z2,z1,z46,z4,z3,z20,z5] (N (N (Q [7,z2,z1,z4,z4,z3,z20,z5]) [7,z2,z1,z4,z120,z3,z5] (Q [7,z2,z1,z4,z44,z3,z20,z5])) [7,z2,z1,z4,z44,z3,z5,z31] (N (Q [7,z2,z1,z4,z29,z3,z20,z5]) [7,z2,z1,z4,z29,z3,z62,z5] E))) [7,z2,z1,z4,z234,z3,z20,z5] (N (N (N (Q [7,z2,z1,z4,z3,z3,z20,z5]) [7,z2,z1,z4,z3,z184,z20,z5] (Q [7,z2,z1,z4,z3,z20,z20,z5])) [7,z2,z1,z4,z3,z20,z136,z5] (N (Q [7,z2,z1,z4,z3,z20,z262,z5]) [7,z2,z1,z4,z3,z20,z37,z5] (Q [7,z2,z1,z4,z3,z20,z16,z5]))) [7,z2,z1,z4,z3,z20,z8,z5] (N (N (Q [7,z2,z1,z4,z3,z20,z222,z5]) [7,z2,z1,z4,z3,z20,z30,z5] (Q [7,z2,z1,z4,z3,z20,z38,z5])) [7,z2,z1,z4,z3,z20,z5] (N (Q [7,z2,z1,z4,z3,z20,z5,z5]) [7,z2,z1,z4,z3,z20,z5,z31] E)))))
set_option maxRecDepth 100000 in
def S_97 : BT := (N (N (N (N (N (Q [7,z2,z1,z4,z3,z20,z5,z95]) [7,z2,z1,z4,z3,z20,z5,z23] E) [7,z2,z1,z4,z3,z20,z5,z12] (N (Q [7,z2,z1,z4,z3,z20,z5,z66]) [7,z2,z1,z4,z3,z62,z5] E)) [7,z2,z1,z4,z3,z30,z5,z31] (N (N (Q [8,z9,z0,z2,z1,z4,z3,z5]) [8,z13,z0,z2,z1,z4,z3] E) [8,z13,z0,z2,z1,z4,z3,z5] (N (Q [8,z22,z0,z2,z1,z4,z3,z5]) [8,z39,z0,z2,z1,z4,z3,z5] E))) [8,z11,z0,z2,z1,z4,z3,z5] (N (N (N (Q [8,z0,z0,z2,z1,z4,z3,z5]) [8,z0,z17,z2,z1,z4,z3,z5] E) [8,z0,z17,z2,z1,z4,z5] (N (Q [8,z0,z6,z2,z1,z4,z3,z5]) [8,z0,z15,z2,z1,z4,z3,z5] E)) [8,z0,z15,z2,z1,z3,z5] (N (N (Q [8,z0,z14,z2,z1,z4,z3,z5]) [8,z0,z10,z2,z1,z4,z3,z5] E) [8,z0,z10,z2,z4,z3,z5] (Q [8,z0,z28,z2,z1,z4,z3,z5])))) [8,z0,z19,z2,z1,z4,z3,z5] (N (N (N (N (Q [8,z0,z2,z2,z1,z4,z3,z5]) [8,z0,z2,z43,z1,z4,z3,z5] E) [8,z0,z2,z1,z47,z4,z3,z5] (N (Q [8,z0,z2,z1,z46,z4,z3,z5]) [8,z0,z2,z1,z4,z4,z3,z5] E)) [8,z0,z2,z1,z4,z44,z3,z5] (N (N (Q [8,z0,z2,z1,z4,z29,z3,z5]) [8,z0,z2,z1,z4,z3,z3,z5] E) [8,z0,z2,z1,z4,z3,z20,z5] (N (Q [8,z0,z2,z1,z4,z3,z37,z5]) [8,z0,z2,z1,z4,z3,z16,z5] E))) [8,z0,z2,z1,z4,z3,z8,z5] (N (N (N (Q [8,z0,z2,z1,z4,z3,z30,z5]) [8,z0,z2,z1,z4,z3,z38,z5] E) [8,z0,z2,z1,z4,z3,z5] (N (Q [8,z0,z2,z1,z4,z3,z5,z5]) [8,z0,z2,z1,z4,z3,z5,z31] E)) [8,z0,z2,z1,z4,z3,z5,z42] (N (N (Q [8,z0,z2,z1,z4,z3,z5,z23]) [8,z0,z2,z1,z4,z3,z5,z12] E) [8,z2,z1,z4,z3,z20,z5] (Q [9,z0,z2,z1,z4,z3,z5])))))
set_option maxRecDepth 100000 in
def T_cert : BT := (N (N (N (N (N (N (N S_0 [4,z7,z2,z1,z8,z23] S_1) [5,z9,z11,z2,z1,z4,z29] (N S_2 [5,z13,z0,z2,z1,z4,z51] S_3)) [5,z11,z0,z69,z1,z4,z3] (N (N S_4 [5,z7,z2,z45,z1,z4,z3] S_5) [5,z7,z2,z1,z3,z27,z5] S_6)) [5,z0,z6,z19,z4,z3,z104] (N (N (N S_7 [5,z0,z399,z4,z3,z16,z5] S_8) [5,z0,z26,z4,z3,z292,z5] S_9) [5,z0,z35,z36,z1,z3,z5] (N (N S_10 [5,z0,z32,z2,z1,z4,z41] S_11) [5,z0,z36,z1,z4,z3,z73] S_12))) [5,z0,z18,z1,z4,z40] (N (N (N (N S_13 [5,z0,z2,z1,z48,z24,z5] S_14) [5,z0,z2,z1,z4,z3,z84] S_15) [5,z0,z2,z1,z4,3940290,z5] (N (N S_16 [5,z0,z2,z1,z3,z8,z89] S_17) [5,z0,z2,z25,z4,z40,z5] S_18)) [5,z422,z2,z1,z4,z3,z5] (N (N (N S_19 [6,1,z0,z2,z1,z4,z3,z5] S_20) [6,z110,z2,z1,z4,z30,z5] S_21) [6,z9,z0,z2,z1,z4,z79,z5] (N (N S_22 [6,z9,z2,z1,z4,z30,z21] S_23) [6,z142,z0,z2,z1,z114,z3] S_24)))) [6,z13,z0,z248,z2,z1,z4,z5] (N (N (N (N (N S_25 [6,z427,z0,z2,z1,z4,z3,z5] S_26) [6,z22,z0,z32,z2,z1,z4,z5] S_27) [6,z67,z0,z28,z1,z4,z5] (N (N S_28 [6,z441,z0,z2,z1,z4,z3,z5] S_29) [6,z39,z0,z2,z1,z4,z40,z5] S_30)) [6,z447,z2,z1,z4,z3,z5] (N (N (N S_31 [6,z11,z0,z2,z1,z4,z3,z184] S_32) [6,451142,z0,z2,z1,z4,z3,z5] S_33) [6,z7,z2,z1,z4,z3,z16,z5] (N (N S_34 [6,z0,458735,z2,z1,z4,z3,z5] S_35) [6,z0,z17,z2,z1,z33,z3,z5] S_36))) [6,z0,z455,z2,z1,z4,z3,z5] (N (N (N (N S_37 [6,z0,z6,z2,z157,z4,z3,z5] S_38) [6,z0,z6,z4,z3,z16,z5,z66] S_39) [6,z0,z26,z1,z157,z4,z3,z5] (N (N S_40 [6,z0,z15,z19,z1,z3,z42] S_41) [6,z0,z99,z105,z2,z1,z4,z3] S_42)) [6,z0,z14,z19,z1,z3,z61,z5] (N (N (N S_43 [6,z0,z14,z2,z25,z4,z3,z5] S_44) [6,z0,z349,z2,z1,z4,z3,z5] S_45) [6,z0,z35,z2,z1,z3,z5,z5] (N (N S_46 [6,z0,z10,z2,z1,z3,z27,z5] S_47) [6,z0,1467239,z2,z1,z4,z3,z5] S_48))))) [6,z0,z28,z2,z1,z4,z136,z5] (N (N (N (N (N (N S_49 [6,z0,z32,z2,z1,z4,z5,z23] S_50) [6,z0,z19,z36,z1,z4,z3,z5] (N S_51 [6,z0,z69,z2,z1,z4,z3,z5] S_52)) [6,z0,z483,z2,z1,z4,z3,z5] (N (N S_53 [6,z0,z83,z1,z4,z3,z5,z88] S_54) [6,z0,z2,z214,z1,z4,z3,z5] S_55)) [6,z0,z2,z45,z1,z4,z3,z12] (N (N (N S_56 [6,z0,z2,z1,z47,z4,z3,z34] S_57) [6,z0,z2,z1,z495,z4,z3,z5] S_58) [6,z0,z2,z1,z103,z3,z5] (N (N S_59 [6,z0,z2,z1,z4,3604287,z3,z5] S_60) [6,z0,z2,z1,z4,z24,z5,z42] S_61))) [6,z0,z2,z1,z4,z3,z504,z5] (N (N (N (N S_62 [6,z0,z2,z1,z4,z3,z64,z5] S_63) [6,z0,z2,z1,z4,z3,4005886,z5] S_64) [6,z0,z2,z1,z4,z3,4152255,z5] (N (N S_65 [6,z0,z2,z1,z4,z3,z5,z186] S_66) [6,z0,z2,z1,z4,z3,z5,4194238] S_67)) [6,z0,z2,z1,z4,z3,z41,z12] (N (N (N S_68 [6,z0,z2,z1,z4,z51,z23] S_69) [6,z0,z2,z1,z3,z27,z62,z5] S_70) [6,z0,z2,z25,z4,z3,z5,z5] (N (N S_71 [6,z0,z2,z4,z3,z53,z73] S_72) [6,z58,z1,z4,z3,z20,z5] S_73)))) [6,z2,z4,z3,z20,z86,z5] (N (N (N (N (N S_74 [7,z9,z0,z2,z1,z4,z4,z3,z5] S_75) [7,z13,z0,z17,z2,z1,z4,z3,z5] S_76) [7,z13,z0,z2,z1,z4,z3,z31] (N (N S_77 [7,z22,z0,z2,z1,z4,z3,4046298,z5] S_78) [7,z39,z0,z2,z1,z47,z3,z5] S_79)) [7,z11,z0,z2,z1,z4,z29,z3] (N (N (N S_80 [7,z0,z0,z2,z1,z4,z3,z38,z5] S_81) [7,z0,z17,z2,z1,z4,z3,z5,z42] S_82) [7,z0,z6,z2,z1,z4,z3,z5,z5] (N (N S_83 [7,z0,z15,z2,z1,z4,z3,z5,z23] S_84) [7,z0,z14,z2,z1,z4,z44,z3,z5] S_85))) [7,z0,z10,z2,z82,z1,z4,z3,z5] (N (N (N (N S_86 [7,z0,z182,z2,z75,z1,z4,z3,z5] S_87) [7,z0,z58,z1,z4,z3,z5] S_88) [7,z0,z2,z2,z1,z47,z4,z3,z5] (N (N S_89 [7,z0,z2,z43,z1,z4,z3,z5,z66] S_90) [7,z0,z2,z1,z46,z4,z40,z5] S_91)) [7,z0,z2,z1,z4,z29,z3,z3,z5] (N (N (N S_92 [7,z0,z2,z1,z4,z3,z20,z30,z5] S_93) [7,z0,z2,z1,z4,z3,z111,z5] S_94) [7,z0,z2,z1,z4,z3,z5] (N (N S_95 [7,z0,z2,z1,z4,z3,z23,z12] S_96) [7,z2,z1,z4,z3,z20,z5,z42] S_97))))))

set_option maxRecDepth 100000 in
def K_0 : List (List ℕ × List (ℕ × ℕ)) := (S_0.toList ++ [[4,z7,z2,z1,z8,z23]]).zip [[],[],[],[],[],[],[],[],[],[],[],[],[],[(72,0)],[(72,0)],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[(148,0)],[(148,0)]]
set_option maxRecDepth 100000 in
def K_1 : List (List ℕ × List (ℕ × ℕ)) := (S_1.toList ++ [[5,z9,z11,z2,z1,z4,z29]]).zip [[(148,0)],[(148,0)],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]]
set_option maxRecDepth 100000 in
def K_2 : List (List ℕ × List (ℕ × ℕ)) := (S_2.toList ++ [[5,z13,z0,z2,z1,z4,z51]]).zip [[],[],[],[],[],[],[],[],[(74,0)],[],[(196,0)],[],[(72,0)],[(72,0)],[],[],[],[],[(72,0)],[],[],[(72,0)],[(72,0)],[],[(72,0)],[],[],[],[],[],[],[],[],[],[],[(56,0)],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]]
set_option maxRecDepth 100000 in
def K_3 : List (List ℕ × List (ℕ × ℕ)) := (S_3.toList ++ [[5,z11,z0,z69,z1,z4,z3]]).zip [[],[],[],[(96,0),(128,0)],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]]
set_option maxRecDepth 100000 in
def K_4 : List (List ℕ × List (ℕ × ℕ)) := (S_4.toList ++ [[5,z7,z2,z45,z1,z4,z3]]).zip [[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[(196,0)],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[(116,0)],[],[],[],[],[],[],[],[],[],[],[]]
set_option maxRecDepth 100000 in
def K_5 : List (List ℕ × List (ℕ × ℕ)) := (S_5.toList ++ [[5,z7,z2,z1,z3,z27,z5]]).zip [[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[(188,0)],[],[(188,0)],[],[(188,0)],[(188,0)],[],[],[],[],[],[],[],[],[],[],[(188,0)],[],[],[],[],[],[],[],[(114,0)],[]]
set_option maxRecDepth 100000 in
def K_6 : List (List ℕ × List (ℕ × ℕ)) := (S_6.toList ++ [[5,z0,z6,z19,z4,z3,z104]]).zip [[],[(188,0)],[],[(188,0)],[(148,0),(149,0),(150,0)],[(148,0)],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]]
set_option maxRecDepth 100000 in
def K_7 : List (List ℕ × List (ℕ × ℕ)) := (S_7.toList ++ [[5,z0,z399,z4,z3,z16,z5]]).zip [[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]]
set_option maxRecDepth 100000 in
def K_8 : List (List ℕ × List (ℕ × ℕ)) := (S_8.toList ++ [[5,z0,z26,z4,z3,z292,z5]]).zip [[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]]
set_option maxRecDepth 100000 in
def K_9 : List (List ℕ × List (ℕ × ℕ)) := (S_9.toList ++ [[5,z0,z35,z36,z1,z3,z5]]).zip [[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]]
set_option maxRecDepth 100000 in
def K_10 : List (List ℕ × List (ℕ × ℕ)) := (S_10.toList ++ [[5,z0,z32,z2,z1,z4,z41]]).zip [[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]]
set_option maxRecDepth 100000 in
def K_11 : List (List ℕ × List (ℕ × ℕ)) := (S_11.toList ++ [[5,z0,z36,z1,z4,z3,z73]]).zip [[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[(172,0)],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]]
set_option maxRecDepth 100000 in
def K_12 : List (List ℕ × List (ℕ × ℕ)) := (S_12.toList ++ [[5,z0,z18,z1,z4,z40]]).zip [[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]]
set_option maxRecDepth 100000 in
def K_13 : List (List ℕ × List (ℕ × ℕ)) := (S_13.toList ++ [[5,z0,z2,z1,z48,z24,z5]]).zip [[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]]
set_option maxRecDepth 100000 in
def K_14 : List (List ℕ × List (ℕ × ℕ)) := (S_14.toList ++ [[5,z0,z2,z1,z4,z3,z84]]).zip [[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]]
set_option maxRecDepth 100000 in
def K_15 : List (List ℕ × List (ℕ × ℕ)) := (S_15.toList ++ [[5,z0,z2,z1,z4,3940290,z5]]).zip [[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]]
set_option maxRecDepth 100000 in
def K_16 : List (List ℕ × List (ℕ × ℕ)) := (S_16.toList ++ [[5,z0,z2,z1,z3,z8,z89]]).zip [[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]]
set_option maxRecDepth 100000 in
def K_17 : List (List ℕ × List (ℕ × ℕ)) := (S_17.toList ++ [[5,z0,z2,z25,z4,z40,z5]]).zip [[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[(188,0)],[],[(188,0)],[(188,0)],[(148,0)],[],[(148,0)],[(148,0)],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]]
set_option maxRecDepth 100000 in
def K_18 : List (List ℕ × List (ℕ × ℕ)) := (S_18.toList ++ [[5,z422,z2,z1,z4,z3,z5]]).zip [[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]]
set_option maxRecDepth 100000 in
def K_19 : List (List ℕ × List (ℕ × ℕ)) := (S_19.toList ++ [[6,1,z0,z2,z1,z4,z3,z5]]).zip [[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[(96,0)],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]]
set_option maxRecDepth 100000 in
def K_20 : List (List ℕ × List (ℕ × ℕ)) := (S_20.toList ++ [[6,z110,z2,z1,z4,z30,z5]]).zip [[(72,0)],[],[],[],[],[],[],[],[],[],[(72,0)],[(72,0)],[(72,0)],[],[],[(72,0)],[],[],[(72,0)],[(72,0)],[],[],[],[(72,0)],[],[],[],[],[],[],[],[],[],[],[(56,0),(72,0),(96,0),(128,0),(168,0),(216,0)],[],[],[],[(72,0)],[(72,0)],[],[(72,0)],[(72,0)],[(72,0)],[],[(72,0)],[(72,0)],[(72,0)],[(72,0),(128,0)],[],[(2,0)],[(72,0)],[(72,0)],[(72,0)],[(72,0)],[(72,0)],[(72,0)],[],[],[]]
set_option maxRecDepth 100000 in
def K_21 : List (List ℕ × List (ℕ × ℕ)) := (S_21.toList ++ [[6,z9,z0,z2,z1,z4,z79,z5]]).zip [[(72,0)],[],[],[],[],[],[],[],[],[(74,0),(198,0)],[],[],[],[],[],[(244,0)],[],[],[],[],[],[],[],[],[(72,0)],[(72,0)],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[(72,0)],[(72,0)],[(72,0)],[],[(72,0)],[(72,0)],[(72,0)],[],[(72,0)],[(72,0)],[(72,0)],[(72,0)],[],[],[],[]]
set_option maxRecDepth 100000 in
def K_22 : List (List ℕ × List (ℕ × ℕ)) := (S_22.toList ++ [[6,z9,z2,z1,z4,z30,z21]]).zip [[(72,0)],[(72,0)],[(72,0)],[(72,0)],[(72,0)],[(72,0)],[],[],[],[],[],[],[(72,0)],[],[],[(72,0)],[],[(74,0)],[],[],[],[(72,0)],[],[(72,0)],[(196,0)],[],[(72,0)],[(72,0)],[],[],[],[],[(72,0)],[(74,0)],[(244,0)],[(72,0)],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[(6,0),(58,0)],[],[],[],[],[],[(56,0)]]
set_option maxRecDepth 100000 in
def K_23 : List (List ℕ × List (ℕ × ℕ)) := (S_23.toList ++ [[6,z142,z0,z2,z1,z114,z3]]).zip [[],[],[],[],[(72,0)],[],[],[],[],[],[],[],[(104,0)],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[(56,0),(72,0),(96,0)],[],[],[],[],[],[],[],[(2,0)],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[(2,0)],[],[],[],[],[],[]]
set_option maxRecDepth 100000 in
def K_24 : List (List ℕ × List (ℕ × ℕ)) := (S_24.toList ++ [[6,z13,z0,z248,z2,z1,z4,z5]]).zip [[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[(101,0),(198,0)],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]]
set_option maxRecDepth 100000 in
def K_25 : List (List ℕ × List (ℕ × ℕ)) := (S_25.toList ++ [[6,z427,z0,z2,z1,z4,z3,z5]]).zip [[],[],[],[],[],[],[],[],[(72,0)],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]]
set_option maxRecDepth 100000 in
def K_26 : List (List ℕ × List (ℕ × ℕ)) := (S_26.toList ++ [[6,z22,z0,z32,z2,z1,z4,z5]]).zip [[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[(72,0)],[],[],[(96,0),(128,0),(168,0)],[],[],[],[],[(96,0),(128,0),(168,0)],[],[],[],[],[],[],[],[],[],[],[],[],[(96,0)],[(96,0)],[(56,0),(96,0)],[],[],[],[],[(56,0),(96,0)],[],[],[(129,0)],[],[],[],[],[]]
set_option maxRecDepth 100000 in
def K_27 : List (List ℕ × List (ℕ × ℕ)) := (S_27.toList ++ [[6,z67,z0,z28,z1,z4,z5]]).zip [[],[],[],[],[],[],[],[],[(56,0),(72,0)],[(56,0),(72,0)],[(56,0),(72,0)],[(56,0),(72,0),(128,0)],[(56,0),(72,0)],[],[(56,0),(72,0)],[],[],[],[],[],[(56,0),(72,0)],[],[],[],[],[],[],[],[],[],[(56,0),(72,0)],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[(72,0)],[],[],[],[(72,0)],[],[],[],[(96,0)],[]]
set_option maxRecDepth 100000 in
def K_28 : List (List ℕ × List (ℕ × ℕ)) := (S_28.toList ++ [[6,z441,z0,z2,z1,z4,z3,z5]]).zip [[(72,0)],[(56,0),(72,0)],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[(72,0)],[(72,0)],[],[],[],[],[],[],[],[],[],[],[(176,0)],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[(96,0)],[],[],[],[],[],[]]
set_option maxRecDepth 100000 in
def K_29 : List (List ℕ × List (ℕ × ℕ)) := (S_29.toList ++ [[6,z39,z0,z2,z1,z4,z40,z5]]).zip [[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[(72,0)],[(72,0)],[(72,0)],[],[(72,0)],[(72,0)],[],[],[],[],[],[],[],[],[],[(244,0)],[],[(72,0)],[(72,0)],[(72,0)],[(72,0)],[(72,0)],[],[],[],[],[],[],[],[],[],[],[],[],[],[(72,0)],[],[(72,0)],[],[],[],[],[],[],[]]
set_option maxRecDepth 100000 in
def K_30 : List (List ℕ × List (ℕ × ℕ)) := (S_30.toList ++ [[6,z447,z2,z1,z4,z3,z5]]).zip [[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[(72,0)],[(72,0)],[],[],[],[],[],[],[(148,0)],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]]
set_option maxRecDepth 100000 in
def K_31 : List (List ℕ × List (ℕ × ℕ)) := (S_31.toList ++ [[6,z11,z0,z2,z1,z4,z3,z184]]).zip [[(72,0)],[(72,0)],[],[],[],[(96,0)],[],[(128,0)],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[(100,0)],[],[],[],[],[],[],[],[],[],[(156,0)],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]]
set_option maxRecDepth 100000 in
def K_32 : List (List ℕ × List (ℕ × ℕ)) := (S_32.toList ++ [[6,451142,z0,z2,z1,z4,z3,z5]]).zip [[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[(244,0)],[],[(244,0)],[(244,0)],[(72,0)],[],[],[(72,0)],[],[],[],[(244,0)],[],[(72,0)],[],[],[],[],[],[],[],[],[(6,0),(137,0)],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[(56,0)],[],[],[],[]]
set_option maxRecDepth 100000 in
def K_33 : List (List ℕ × List (ℕ × ℕ)) := (S_33.toList ++ [[6,z7,z2,z1,z4,z3,z16,z5]]).zip [[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[(244,0)],[],[],[],[(244,0)],[],[],[],[],[],[],[],[(6,0)],[],[],[],[],[(116,0)],[(116,0)],[],[],[],[],[],[],[(150,0),(186,0)],[],[],[],[],[],[],[],[]]
set_option maxRecDepth 100000 in
def K_34 : List (List ℕ × List (ℕ × ℕ)) := (S_34.toList ++ [[6,z0,458735,z2,z1,z4,z3,z5]]).zip [[],[],[],[],[(190,0)],[],[],[],[(236,0)],[(236,0)],[],[],[(236,0)],[(236,0)],[(190,0)],[],[(190,0)],[],[(188,0),(189,0),(190,0)],[(188,0)],[(118,0),(190,0)],[],[],[],[],[],[],[],[],[],[],[],[],[(236,0)],[],[(236,0)],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]]
set_option maxRecDepth 100000 in
def K_35 : List (List ℕ × List (ℕ × ℕ)) := (S_35.toList ++ [[6,z0,z17,z2,z1,z33,z3,z5]]).zip [[],[],[],[],[],[],[],[],[],[],[(244,0)],[],[],[],[],[],[],[],[],[],[(108,0)],[],[(108,0)],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]]
set_option maxRecDepth 100000 in
def K_36 : List (List ℕ × List (ℕ × ℕ)) := (S_36.toList ++ [[6,z0,z455,z2,z1,z4,z3,z5]]).zip [[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[(80,0)],[],[],[],[],[],[],[],[],[(80,0)],[(82,0)],[],[],[],[],[(56,0),(80,0),(104,0),(136,0)],[],[],[(148,0)],[(80,0)],[(82,0)],[(148,0)],[],[],[],[],[],[],[],[],[(80,0)],[],[]]
set_option maxRecDepth 100000 in
def K_37 : List (List ℕ × List (ℕ × ℕ)) := (S_37.toList ++ [[6,z0,z6,z2,z157,z4,z3,z5]]).zip [[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[(112,0)],[(112,0)],[],[],[],[],[],[],[],[(144,0)],[],[],[],[],[],[],[],[(112,0)],[],[(184,0)],[(184,0),(232,0)],[],[],[(112,0)],[(112,0)],[],[(112,0)],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[(84,0)]]
set_option maxRecDepth 100000 in
def K_38 : List (List ℕ × List (ℕ × ℕ)) := (S_38.toList ++ [[6,z0,z6,z4,z3,z16,z5,z66]]).zip [[],[],[],[],[],[],[],[],[],[],[],[],[(84,0)],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]]
set_option maxRecDepth 100000 in
def K_39 : List (List ℕ × List (ℕ × ℕ)) := (S_39.toList ++ [[6,z0,z26,z1,z157,z4,z3,z5]]).zip [[],[],[],[],[],[],[],[],[(80,0)],[],[],[(80,0),(136,0)],[],[],[],[],[],[(104,0)],[],[],[(80,0)],[],[],[(116,0)],[],[],[],[],[(78,0)],[],[],[],[],[],[],[],[],[],[],[],[],[],[(80,0)],[(80,0)],[(80,0)],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[(84,0)]]
set_option maxRecDepth 100000 in
def K_40 : List (List ℕ × List (ℕ × ℕ)) := (S_40.toList ++ [[6,z0,z15,z19,z1,z3,z42]]).zip [[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[(80,0)],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]]
set_option maxRecDepth 100000 in
def K_41 : List (List ℕ × List (ℕ × ℕ)) := (S_41.toList ++ [[6,z0,z99,z105,z2,z1,z4,z3]]).zip [[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[(80,0)],[],[],[],[],[],[],[],[],[(228,0)],[],[(6,0)],[],[],[(108,0)],[],[(108,0)],[(108,0)],[(180,0)],[],[],[],[],[]]
set_option maxRecDepth 100000 in
def K_42 : List (List ℕ × List (ℕ × ℕ)) := (S_42.toList ++ [[6,z0,z14,z19,z1,z3,z61,z5]]).zip [[(148,0)],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[(108,0)],[(108,0)],[(108,0)],[(180,0)],[(108,0)],[],[],[(80,0),(176,0),(224,0)],[(80,0),(176,0),(224,0)],[(80,0),(176,0),(224,0)],[],[],[],[],[],[],[(80,0)],[(80,0)],[],[(80,0)],[],[(80,0),(136,0),(176,0),(224,0)],[(80,0)],[(80,0)],[],[(80,0),(136,0),(176,0),(224,0)],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]]
set_option maxRecDepth 100000 in
def K_43 : List (List ℕ × List (ℕ × ℕ)) := (S_43.toList ++ [[6,z0,z14,z2,z25,z4,z3,z5]]).zip [[],[],[],[],[],[],[],[],[],[(80,0)],[(80,0),(176,0)],[(80,0),(136,0)],[(80,0),(136,0)],[(80,0),(136,0)],[],[(80,0),(176,0)],[],[],[],[],[(80,0)],[],[],[],[],[],[],[],[],[(80,0),(136,0)],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]]
set_option maxRecDepth 100000 in
def K_44 : List (List ℕ × List (ℕ × ℕ)) := (S_44.toList ++ [[6,z0,z349,z2,z1,z4,z3,z5]]).zip [[],[(80,0),(136,0)],[],[],[],[(109,0)],[(116,0)],[(176,0)],[],[],[],[],[],[],[(80,0)],[(80,0)],[(80,0),(136,0)],[],[(80,0)],[(80,0)],[],[],[],[(6,0)],[],[],[],[],[(136,0)],[(80,0)],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[(116,0)],[],[],[],[],[],[],[],[(80,0)],[(80,0)]]
set_option maxRecDepth 100000 in
def K_45 : List (List ℕ × List (ℕ × ℕ)) := (S_45.toList ++ [[6,z0,z35,z2,z1,z3,z5,z5]]).zip [[(80,0)],[(80,0)],[],[(80,0),(136,0)],[],[(80,0)],[],[],[(156,0)],[(80,0)],[],[],[],[],[(80,0)],[],[(156,0)],[],[],[],[],[],[],[],[],[],[(204,0)],[],[],[],[],[],[],[(204,0)],[],[],[],[(156,0)],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]]
set_option maxRecDepth 100000 in
def K_46 : List (List ℕ × List (ℕ × ℕ)) := (S_46.toList ++ [[6,z0,z10,z2,z1,z3,z27,z5]]).zip [[],[],[],[],[],[],[],[],[(116,0)],[],[],[],[],[],[],[(80,0)],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[(6,0)],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[(80,0)],[]]
set_option maxRecDepth 100000 in
def K_47 : List (List ℕ × List (ℕ × ℕ)) := (S_47.toList ++ [[6,z0,1467239,z2,z1,z4,z3,z5]]).zip [[],[],[],[],[(6,0)],[],[(6,0)],[],[],[],[],[],[],[],[],[],[],[],[],[(6,0)],[],[],[],[],[],[],[],[],[],[],[(6,0)],[],[(6,0)],[(136,0)],[(6,0)],[],[],[],[],[],[],[],[(6,0)],[],[(6,0)],[],[],[],[(6,0)],[],[],[],[],[],[],[],[],[],[],[]]
set_option maxRecDepth 100000 in
def K_48 : List (List ℕ × List (ℕ × ℕ)) := (S_48.toList ++ [[6,z0,z28,z2,z1,z4,z136,z5]]).zip [[],[],[],[],[],[],[],[],[],[],[(140,0)],[],[(6,0)],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[(80,0)],[],[],[(80,0)],[],[],[],[],[],[],[],[],[],[],[],[],[],[(80,0)],[(80,0),(176,0)],[(80,0),(136,0),(176,0),(224,0)],[(80,0),(224,0)],[],[],[(80,0),(176,0)],[],[],[],[],[],[],[],[]]
set_option maxRecDepth 100000 in
def K_49 : List (List ℕ × List (ℕ × ℕ)) := (S_49.toList ++ [[6,z0,z32,z2,z1,z4,z5,z23]]).zip [[],[],[],[],[],[],[],[],[(80,0),(176,0)],[],[],[],[],[],[],[],[],[],[],[],[],[],[(80,0)],[(80,0)],[],[],[],[],[],[],[(204,0)],[],[(80,0)],[],[(156,0)],[],[],[(204,0)],[],[],[],[],[],[(80,0)],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]]
set_option maxRecDepth 100000 in
def K_50 : List (List ℕ × List (ℕ × ℕ)) := (S_50.toList ++ [[6,z0,z19,z36,z1,z4,z3,z5]]).zip [[],[],[(156,0)],[(80,0),(176,0)],[],[(116,0)],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[(116,0)],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]]
set_option maxRecDepth 100000 in
def K_51 : List (List ℕ × List (ℕ × ℕ)) := (S_51.toList ++ [[6,z0,z69,z2,z1,z4,z3,z5]]).zip [[],[],[(80,0),(224,0)],[(80,0),(224,0)],[(80,0)],[],[],[(80,0),(224,0)],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[(80,0),(224,0)],[(116,0)],[],[],[(116,0)],[],[],[(104,0),(136,0)],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[(116,0)],[],[],[(80,0)],[]]
set_option maxRecDepth 100000 in
def K_52 : List (List ℕ × List (ℕ × ℕ)) := (S_52.toList ++ [[6,z0,z483,z2,z1,z4,z3,z5]]).zip [[],[],[(174,0)],[],[],[(80,0)],[],[(116,0)],[(116,0)],[],[(156,0),(196,0)],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[(84,0)],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[(220,0)],[],[],[],[],[],[],[],[],[],[],[],[(156,0),(196,0)],[],[],[],[],[]]
set_option maxRecDepth 100000 in
def K_53 : List (List ℕ × List (ℕ × ℕ)) := (S_53.toList ++ [[6,z0,z83,z1,z4,z3,z5,z88]]).zip [[],[],[(80,0)],[],[],[],[(116,0)],[(116,0)],[(186,0)],[],[],[(156,0),(196,0)],[],[(104,0)],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[(236,0)],[(236,0)],[],[],[],[],[],[],[],[],[],[(236,0)],[],[],[],[],[],[],[(132,0)],[],[],[],[],[(236,0)],[]]
set_option maxRecDepth 100000 in
def K_54 : List (List ℕ × List (ℕ × ℕ)) := (S_54.toList ++ [[6,z0,z2,z214,z1,z4,z3,z5]]).zip [[],[],[],[],[],[],[],[],[],[(220,0)],[],[],[],[(236,0)],[],[],[],[(64,0),(68,0)],[],[(64,0),(68,0)],[],[],[],[],[],[],[],[],[],[],[(80,0)],[(80,0)],[],[(80,0)],[],[(80,0)],[(80,0)],[(80,0)],[],[],[],[],[],[],[],[(116,0)],[(80,0)],[],[(80,0),(116,0)],[(116,0)],[(116,0)],[(116,0)],[],[],[(10,0)],[],[(10,0)],[(116,0)],[],[(116,0)]]
set_option maxRecDepth 100000 in
def K_55 : List (List ℕ × List (ℕ × ℕ)) := (S_55.toList ++ [[6,z0,z2,z45,z1,z4,z3,z12]]).zip [[(116,0)],[],[],[],[],[],[],[],[],[],[],[],[(116,0)],[],[(80,0)],[],[(80,0)],[(80,0)],[],[],[],[],[],[],[],[],[],[],[],[(116,0)],[(116,0)],[],[],[],[(156,0)],[(156,0)],[(156,0)],[(204,0),(252,0)],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[(244,0)],[(244,0)],[],[(244,0)],[]]
set_option maxRecDepth 100000 in
def K_56 : List (List ℕ × List (ℕ × ℕ)) := (S_56.toList ++ [[6,z0,z2,z1,z47,z4,z3,z34]]).zip [[],[],[],[],[],[],[],[],[],[(116,0)],[],[(116,0)],[(116,0)],[(116,0)],[(116,0)],[(116,0)],[(116,0)],[(116,0)],[(116,0)],[(116,0)],[],[],[(116,0)],[(116,0)],[(116,0)],[(76,0),(84,0),(116,0)],[(116,0)],[(116,0)],[(116,0)],[(116,0)],[(76,0),(84,0),(116,0)],[(116,0)],[(116,0)],[(116,0)],[(116,0)],[(116,0)],[(116,0)],[(116,0)],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]]
set_option maxRecDepth 100000 in
def K_57 : List (List ℕ × List (ℕ × ℕ)) := (S_57.toList ++ [[6,z0,z2,z1,z495,z4,z3,z5]]).zip [[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[(188,0)],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]]
set_option maxRecDepth 100000 in
def K_58 : List (List ℕ × List (ℕ × ℕ)) := (S_58.toList ++ [[6,z0,z2,z1,z103,z3,z5]]).zip [[],[],[],[],[],[],[],[(236,0)],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[(236,0)],[(236,0)],[(236,0)],[],[(236,0)],[],[],[],[(236,0)],[(188,0)],[],[],[],[(236,0)],[],[],[],[],[(236,0)],[(236,0)],[],[],[],[],[],[],[],[],[],[]]
set_option maxRecDepth 100000 in
def K_59 : List (List ℕ × List (ℕ × ℕ)) := (S_59.toList ++ [[6,z0,z2,z1,z4,3604287,z3,z5]]).zip [[],[],[],[(236,0)],[],[(236,0)],[],[],[],[(236,0)],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[(236,0)],[(236,0)],[],[],[],[],[],[],[],[]]
set_option maxRecDepth 100000 in
def K_60 : List (List ℕ × List (ℕ × ℕ)) := (S_60.toList ++ [[6,z0,z2,z1,z4,z24,z5,z42]]).zip [[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[(236,0)]]
set_option maxRecDepth 100000 in
def K_61 : List (List ℕ × List (ℕ × ℕ)) := (S_61.toList ++ [[6,z0,z2,z1,z4,z3,z504,z5]]).zip [[(236,0)],[(236,0)],[(236,0)],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[(236,0)],[(236,0)],[],[],[],[],[],[],[],[],[(236,0)],[(236,0)],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]]
set_option maxRecDepth 100000 in
def K_62 : List (List ℕ × List (ℕ × ℕ)) := (S_62.toList ++ [[6,z0,z2,z1,z4,z3,z64,z5]]).zip [[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[(256,0)],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]]
set_option maxRecDepth 100000 in
def K_63 : List (List ℕ × List (ℕ × ℕ)) := (S_63.toList ++ [[6,z0,z2,z1,z4,z3,4005886,z5]]).zip [[],[],[],[(188,0)],[(188,0)],[(188,0)],[],[(188,0)],[],[],[],[],[],[],[(188,0)],[],[],[],[],[],[],[(188,0)],[],[],[],[(188,0)],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]]
set_option maxRecDepth 100000 in
def K_64 : List (List ℕ × List (ℕ × ℕ)) := (S_64.toList ++ [[6,z0,z2,z1,z4,z3,4152255,z5]]).zip [[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[(236,0)],[],[],[(236,0)],[],[],[],[(236,0)],[(236,0)],[],[],[],[],[],[],[],[],[(188,0)],[],[(188,0)],[],[],[(236,0)],[],[],[],[],[],[],[(188,0)],[(188,0)],[],[],[],[],[],[],[],[],[(236,0)],[],[],[],[]]
set_option maxRecDepth 100000 in
def K_65 : List (List ℕ × List (ℕ × ℕ)) := (S_65.toList ++ [[6,z0,z2,z1,z4,z3,z5,z186]]).zip [[(196,0)],[],[],[],[],[],[],[],[(188,0)],[],[],[],[],[],[],[],[],[],[],[],[(85,0),(118,0)],[],[],[(188,0)],[(188,0)],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]]
set_option maxRecDepth 100000 in
def K_66 : List (List ℕ × List (ℕ × ℕ)) := (S_66.toList ++ [[6,z0,z2,z1,z4,z3,z5,4194238]]).zip [[],[],[],[],[],[],[],[],[],[],[(236,0)],[],[(236,0)],[],[(236,0)],[],[(236,0)],[(236,0)],[],[],[(236,0)],[(236,0)],[(236,0)],[(236,0)],[(236,0)],[(236,0)],[],[],[],[(236,0)],[],[(236,0)],[(236,0)],[(236,0)],[],[],[(236,0)],[(236,0)],[(236,0)],[(236,0)],[(236,0)],[(236,0)],[],[],[(236,0)],[(236,0)],[],[],[(236,0)],[(236,0)],[(236,0)],[(236,0)],[],[],[(236,0)],[(236,0)],[],[(236,0)],[],[(236,0)]]
set_option maxRecDepth 100000 in
def K_67 : List (List ℕ × List (ℕ × ℕ)) := (S_67.toList ++ [[6,z0,z2,z1,z4,z3,z41,z12]]).zip [[],[],[],[],[],[],[],[],[],[(236,0)],[(236,0)],[(236,0)],[],[(236,0)],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[(236,0)],[(236,0)],[(236,0)],[(236,0)],[(236,0)],[],[],[],[],[],[(189,0)],[],[],[],[],[(188,0)],[(236,0)],[(188,0)],[],[],[(236,0)],[],[],[(236,0)],[],[(236,0)],[]]
set_option maxRecDepth 100000 in
def K_68 : List (List ℕ × List (ℕ × ℕ)) := (S_68.toList ++ [[6,z0,z2,z1,z4,z51,z23]]).zip [[],[],[(188,0)],[],[],[(188,0)],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[(85,0)],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[(118,0)],[],[],[(236,0)],[(236,0)],[],[(188,0)],[],[],[],[],[(118,0)],[],[],[(188,0)],[],[],[],[],[],[]]
set_option maxRecDepth 100000 in
def K_69 : List (List ℕ × List (ℕ × ℕ)) := (S_69.toList ++ [[6,z0,z2,z1,z3,z27,z62,z5]]).zip [[(148,0)],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[(236,0)],[(236,0)],[(236,0)],[(236,0)],[],[(150,0)],[(236,0)],[(85,0)],[],[],[],[],[(85,0)],[],[(236,0)],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]]
set_option maxRecDepth 100000 in
def K_70 : List (List ℕ × List (ℕ × ℕ)) := (S_70.toList ++ [[6,z0,z2,z25,z4,z3,z5,z5]]).zip [[(188,0)],[],[],[],[],[],[(236,0)],[(236,0)],[],[(114,0)],[],[],[(236,0)],[],[],[(236,0)],[],[(236,0)],[(236,0)],[],[],[],[(188,0)],[],[],[],[],[],[],[],[(188,0)],[(188,0)],[(148,0),(149,0),(150,0)],[],[(236,0)],[],[(236,0)],[],[],[(188,0)],[(156,0),(196,0)],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[(150,0)],[]]
set_option maxRecDepth 100000 in
def K_71 : List (List ℕ × List (ℕ × ℕ)) := (S_71.toList ++ [[6,z0,z2,z4,z3,z53,z73]]).zip [[],[],[],[(236,0)],[],[(220,0)],[],[],[(150,0)],[(150,0)],[],[],[],[],[],[],[],[],[(118,0)],[(118,0)],[],[],[],[],[],[(156,0)],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[(14,0)],[(14,0)],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]]
set_option maxRecDepth 100000 in
def K_72 : List (List ℕ × List (ℕ × ℕ)) := (S_72.toList ++ [[6,z58,z1,z4,z3,z20,z5]]).zip [[],[],[(150,0)],[],[],[(180,0)],[],[],[],[],[],[],[],[(236,0)],[],[],[],[],[],[],[],[],[],[],[],[],[],[(72,0)],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]]
set_option maxRecDepth 100000 in
def K_73 : List (List ℕ × List (ℕ × ℕ)) := (S_73.toList ++ [[6,z2,z4,z3,z20,z86,z5]]).zip [[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]]
set_option maxRecDepth 100000 in
def K_74 : List (List ℕ × List (ℕ × ℕ)) := (S_74.toList ++ [[7,z9,z0,z2,z1,z4,z4,z3,z5]]).zip [[],[],[(104,0)],[],[],[],[],[],[],[],[],[],[],[],[(97,0)],[],[(97,0),(101,0)],[],[(72,0),(74,0),(97,0)],[(72,0),(300,0)],[],[],[],[(2,0),(97,0)],[],[],[],[(2,0),(97,0)],[(2,0),(72,0),(97,0)],[(72,0),(128,0)],[(96,0),(104,0)],[(96,0)],[(72,0)],[(72,0),(74,0),(97,0),(101,0)],[(96,0)],[(96,0)],[(96,0)],[],[],[(96,0)],[(96,0)],[(74,0),(198,0),(246,0)],[(96,0)],[(96,0)],[(96,0)],[(96,0)],[(96,0)],[(96,0)],[],[],[],[],[],[],[],[(72,0),(112,0)],[(72,0),(156,0)],[(72,0)],[(72,0)],[(72,0)]]
set_option maxRecDepth 100000 in
def K_75 : List (List ℕ × List (ℕ × ℕ)) := (S_75.toList ++ [[7,z13,z0,z17,z2,z1,z4,z3,z5]]).zip [[(72,0)],[(72,0)],[(72,0)],[(74,0),(198,0)],[(72,0)],[(72,0)],[(72,0)],[(72,0)],[(72,0)],[(72,0)],[(72,0)],[(72,0),(74,0),(97,0),(101,0),(198,0)],[(72,0)],[(72,0)],[(72,0)],[(72,0),(300,0)],[(72,0),(300,0)],[(72,0),(300,0)],[(72,0)],[(72,0),(74,0),(97,0),(101,0),(198,0)],[(74,0),(158,0),(198,0)],[(74,0),(198,0)],[(72,0),(74,0),(97,0),(101,0),(198,0)],[(198,0)],[],[(56,0)],[],[(6,0),(58,0),(149,0),(150,0)],[],[],[(97,0),(101,0)],[(192,0)],[],[(97,0),(154,0),(245,0)],[(2,0)],[],[(2,0),(97,0)],[(97,0),(101,0)],[],[],[],[(97,0),(101,0),(154,0)],[],[],[(97,0),(101,0),(198,0)],[],[],[],[],[],[],[(133,0)],[],[],[],[(148,0)],[],[(14,0)],[],[]]
set_option maxRecDepth 100000 in
def K_76 : List (List ℕ × List (ℕ × ℕ)) := (S_76.toList ++ [[7,z13,z0,z2,z1,z4,z3,z31]]).zip [[],[],[(96,0)],[],[],[(14,0)],[],[],[],[],[],[],[],[],[],[(14,0)],[],[],[],[],[],[(156,0)],[(156,0)],[],[],[(144,0)],[],[],[],[],[],[(196,0)],[],[(184,0)],[],[(10,0)],[],[],[],[],[],[],[],[],[],[],[],[],[(244,0)],[],[],[],[(97,0),(101,0)],[],[],[(72,0),(300,0)],[(300,0)],[],[],[]]
set_option maxRecDepth 100000 in
def K_77 : List (List ℕ × List (ℕ × ℕ)) := (S_77.toList ++ [[7,z22,z0,z2,z1,z4,z3,4046298,z5]]).zip [[(244,0)],[(244,0)],[(101,0),(198,0)],[],[(6,0)],[],[(56,0),(272,0)],[(2,0),(97,0)],[(244,0)],[(97,0)],[],[],[(97,0)],[],[],[],[(2,0),(97,0)],[],[(72,0),(96,0)],[],[],[],[],[],[],[],[],[(96,0),(97,0),(129,0),(169,0)],[],[],[],[],[],[],[],[],[],[],[],[(56,0),(72,0),(96,0),(128,0),(168,0)],[(56,0),(72,0),(96,0)],[(56,0),(72,0),(96,0)],[(56,0),(72,0),(96,0)],[(56,0),(72,0),(96,0)],[(56,0),(72,0),(128,0)],[(56,0),(72,0),(128,0)],[],[],[],[],[],[],[],[],[],[],[(56,0),(72,0)],[],[],[(56,0),(72,0)]]
set_option maxRecDepth 100000 in
def K_78 : List (List ℕ × List (ℕ × ℕ)) := (S_78.toList ++ [[7,z39,z0,z2,z1,z47,z3,z5]]).zip [[],[],[(56,0),(72,0)],[(2,0),(97,0)],[],[],[],[],[(56,0),(72,0),(272,0)],[],[],[(169,0)],[(56,0)],[],[],[],[],[(72,0)],[(2,0),(72,0),(97,0),(101,0)],[],[(2,0)],[],[(97,0),(101,0),(117,0)],[],[(6,0),(85,0),(117,0),(177,0)],[],[],[(97,0),(101,0)],[],[],[(2,0),(97,0)],[],[(97,0),(101,0)],[(96,0)],[(96,0)],[(72,0)],[(72,0),(74,0),(97,0),(158,0)],[],[],[(97,0),(101,0),(158,0)],[],[],[],[],[],[],[(96,0)],[],[],[],[],[],[],[],[],[],[],[(156,0)],[],[]]
set_option maxRecDepth 100000 in
def K_79 : List (List ℕ × List (ℕ × ℕ)) := (S_79.toList ++ [[7,z11,z0,z2,z1,z4,z29,z3]]).zip [[],[],[],[],[],[],[(72,0)],[],[],[],[],[],[],[(97,0),(101,0),(158,0)],[],[],[],[(72,0),(300,0)],[(300,0)],[],[],[(244,0)],[],[],[],[],[(97,0),(101,0),(158,0)],[(72,0)],[(97,0)],[(56,0),(168,0),(228,0)],[(2,0),(97,0)],[],[],[(2,0),(97,0),(109,0)],[],[(2,0),(97,0),(101,0)],[(22,0)],[(2,0)],[],[],[],[],[(132,0),(308,0)],[],[],[],[],[],[],[(10,0)],[],[],[(156,0)],[(156,0)],[],[],[],[],[],[(198,0)]]
set_option maxRecDepth 100000 in
def K_80 : List (List ℕ × List (ℕ × ℕ)) := (S_80.toList ++ [[7,z0,z0,z2,z1,z4,z3,z38,z5]]).zip [[],[],[],[],[(72,0)],[(72,0)],[],[],[],[(72,0)],[(97,0),(101,0),(246,0)],[],[],[(300,0)],[(300,0)],[],[(246,0)],[(97,0),(244,0),(245,0),(246,0)],[],[],[],[(6,0)],[],[],[(97,0),(101,0)],[(2,0),(97,0),(101,0)],[],[(97,0),(101,0)],[(300,0)],[(6,0)],[(236,0)],[(97,0),(101,0),(105,0),(109,0),(246,0)],[],[(6,0),(7,0),(9,0),(75,0),(79,0),(115,0),(119,0),(147,0),(150,0),(151,0),(187,0),(190,0),(191,0)],[(190,0),(234,0),(238,0)],[],[],[],[(132,0)],[],[],[],[],[],[],[],[],[(156,0)],[],[],[],[],[],[],[],[(72,0)],[],[],[],[]]
set_option maxRecDepth 100000 in
def K_81 : List (List ℕ × List (ℕ × ℕ)) := (S_81.toList ++ [[7,z0,z17,z2,z1,z4,z3,z5,z42]]).zip [[(97,0),(101,0)],[],[],[(300,0)],[(300,0)],[],[(105,0),(108,0),(109,0)],[],[],[(105,0),(109,0),(246,0)],[],[],[],[],[(140,0)],[],[],[],[],[(14,0)],[],[],[],[],[],[],[],[],[],[],[],[],[(156,0)],[(156,0)],[(156,0)],[(156,0)],[],[],[],[(144,0)],[],[],[],[(196,0)],[],[(196,0)],[],[(184,0)],[],[],[(80,0)],[],[],[],[],[(105,0),(109,0)],[],[],[],[(300,0)]]
set_option maxRecDepth 100000 in
def K_82 : List (List ℕ × List (ℕ × ℕ)) := (S_82.toList ++ [[7,z0,z6,z2,z1,z4,z3,z5,z5]]).zip [[(300,0)],[],[],[],[],[],[],[(196,0)],[],[(10,0)],[],[],[],[(244,0)],[(244,0)],[],[],[(105,0),(109,0)],[],[(105,0),(108,0),(109,0)],[(104,0)],[(104,0)],[(80,0),(82,0),(105,0)],[],[],[(105,0)],[(196,0)],[(105,0)],[],[],[(105,0)],[],[(148,0)],[],[(148,0)],[],[],[],[],[],[(102,0),(112,0),(113,0),(144,0),(145,0),(185,0)],[],[(156,0)],[(144,0)],[(144,0)],[(144,0)],[(196,0)],[(196,0)],[(184,0)],[(184,0)],[(232,0)],[(232,0)],[(84,0),(232,0)],[(84,0),(232,0)],[(232,0)],[(244,0)],[(232,0)],[(84,0),(232,0)],[(102,0),(105,0),(113,0),(145,0),(185,0),(245,0)],[(244,0)]]
set_option maxRecDepth 100000 in
def K_83 : List (List ℕ × List (ℕ × ℕ)) := (S_83.toList ++ [[7,z0,z15,z2,z1,z4,z3,z5,z23]]).zip [[(300,0)],[(300,0)],[(300,0)],[(300,0)],[(244,0),(300,0)],[(113,0),(172,0),(174,0),(185,0)],[(10,0)],[(172,0),(174,0),(185,0)],[],[],[],[(6,0),(105,0)],[(80,0),(136,0)],[(6,0),(105,0)],[],[(6,0),(77,0),(78,0),(79,0)],[],[],[(105,0),(109,0),(242,0)],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[(156,0)],[(156,0)],[(156,0)],[(156,0)],[],[],[],[(144,0)],[],[(196,0)],[],[],[],[(80,0)],[(80,0)],[],[],[],[(80,0)],[(105,0),(109,0)],[],[],[],[(300,0)],[(300,0)]]
set_option maxRecDepth 100000 in
def K_84 : List (List ℕ × List (ℕ × ℕ)) := (S_84.toList ++ [[7,z0,z14,z2,z1,z4,z44,z3,z5]]).zip [[],[],[(156,0)],[(144,0)],[],[],[],[],[],[(109,0)],[(196,0)],[],[(10,0)],[],[],[],[(244,0)],[(244,0)],[],[],[(108,0),(144,0)],[(105,0),(108,0),(109,0),(110,0)],[],[(105,0),(109,0)],[(105,0),(109,0)],[(105,0),(108,0),(109,0),(110,0),(185,0)],[],[],[],[(6,0),(105,0)],[(80,0),(176,0),(224,0),(280,0)],[(6,0),(105,0)],[],[],[(6,0),(80,0),(105,0)],[],[],[],[(6,0),(105,0)],[],[],[],[],[],[],[],[],[(156,0)],[(80,0),(176,0)],[(80,0),(104,0),(176,0)],[(80,0),(176,0)],[(80,0),(104,0),(140,0),(176,0)],[(80,0),(104,0),(176,0)],[(80,0),(176,0),(280,0)],[(80,0),(176,0)],[],[],[],[],[]]
set_option maxRecDepth 100000 in
def K_85 : List (List ℕ × List (ℕ × ℕ)) := (S_85.toList ++ [[7,z0,z10,z2,z82,z1,z4,z3,z5]]).zip [[],[],[],[],[],[(80,0),(136,0),(224,0)],[(80,0),(136,0),(224,0)],[],[],[],[],[(80,0),(136,0),(224,0)],[(6,0),(105,0)],[],[],[],[],[(80,0),(136,0)],[],[],[(6,0)],[(6,0)],[],[(109,0),(172,0),(174,0)],[(136,0),(224,0)],[(224,0)],[(224,0)],[(224,0)],[],[],[(6,0)],[],[(6,0)],[],[(6,0)],[],[],[(6,0),(80,0),(105,0),(158,0)],[(156,0)],[(14,0),(156,0),(157,0),(158,0)],[(6,0),(105,0),(109,0),(158,0)],[(6,0),(103,0),(111,0)],[],[],[(6,0),(105,0)],[],[],[],[],[],[],[],[],[],[],[],[],[(156,0)],[],[]]
set_option maxRecDepth 100000 in
def K_86 : List (List ℕ × List (ℕ × ℕ)) := (S_86.toList ++ [[7,z0,z182,z2,z75,z1,z4,z3,z5]]).zip [[(6,0)],[],[(6,0)],[],[(6,0)],[],[(204,0)],[],[],[],[],[],[],[],[],[(80,0)],[(176,0)],[(80,0)],[],[],[],[(80,0)],[],[(6,0)],[],[],[],[],[],[],[],[],[(6,0),(156,0)],[],[],[],[],[],[],[],[],[],[(6,0),(172,0)],[],[],[],[],[],[(6,0),(172,0)],[],[],[],[],[],[(6,0)],[],[],[],[(6,0)],[(140,0)]]
set_option maxRecDepth 100000 in
def K_87 : List (List ℕ × List (ℕ × ℕ)) := (S_87.toList ++ [[7,z0,z58,z1,z4,z3,z5]]).zip [[(6,0),(109,0)],[(6,0),(109,0)],[(6,0),(108,0),(109,0)],[(140,0)],[(6,0),(109,0)],[],[],[],[(6,0),(105,0)],[],[],[],[],[(156,0)],[(80,0),(224,0)],[],[(80,0),(104,0),(224,0),(280,0)],[(80,0),(104,0),(224,0)],[(80,0),(204,0),(224,0)],[],[],[],[],[],[],[],[],[],[(80,0),(176,0),(224,0)],[(80,0),(176,0),(224,0)],[],[],[],[],[],[(80,0),(176,0),(224,0)],[(6,0),(105,0)],[],[],[],[],[(80,0),(176,0),(280,0)],[],[],[],[],[],[(6,0),(18,0)],[],[(6,0),(105,0)],[(80,0),(156,0)],[(14,0),(156,0),(157,0),(158,0)],[(6,0),(80,0),(105,0),(109,0),(198,0)],[(6,0),(7,0),(10,0),(11,0),(103,0),(111,0),(159,0)],[],[(6,0),(105,0)],[],[(6,0)],[],[(6,0)]]
set_option maxRecDepth 100000 in
def K_88 : List (List ℕ × List (ℕ × ℕ)) := (S_88.toList ++ [[7,z0,z2,z2,z1,z47,z4,z3,z5]]).zip [[(80,0),(224,0)],[(6,0),(105,0)],[(80,0),(224,0)],[(6,0),(105,0)],[],[],[],[(156,0)],[(80,0),(280,0)],[(80,0),(104,0),(280,0)],[(80,0),(136,0),(204,0),(252,0),(280,0)],[],[],[],[],[],[],[],[],[],[],[(80,0),(224,0),(280,0)],[(80,0),(224,0),(280,0)],[],[],[],[],[],[(80,0),(280,0)],[(6,0),(105,0)],[],[],[],[(80,0),(224,0),(280,0)],[],[],[],[],[(6,0)],[(6,0)],[],[(80,0)],[(6,0),(22,0),(105,0)],[(6,0),(105,0)],[],[(6,0),(10,0),(105,0)],[(80,0),(280,0)],[(6,0),(7,0),(78,0),(79,0),(119,0),(151,0),(189,0),(191,0)],[(222,0)],[(6,0),(10,0)],[],[(6,0),(7,0),(79,0),(119,0),(151,0),(191,0)],[(238,0)],[(6,0),(105,0)],[],[],[(156,0)],[(64,0),(68,0)],[(64,0),(68,0),(204,0),(252,0)],[]]
set_option maxRecDepth 100000 in
def K_89 : List (List ℕ × List (ℕ × ℕ)) := (S_89.toList ++ [[7,z0,z2,z43,z1,z4,z3,z5,z66]]).zip [[],[],[],[],[],[],[],[(64,0),(68,0)],[],[],[],[],[(64,0),(68,0)],[(6,0)],[],[],[(300,0)],[(64,0),(68,0)],[(300,0)],[],[(6,0),(10,0),(58,0),(80,0),(81,0),(105,0),(109,0),(117,0),(137,0),(177,0),(225,0)],[(6,0),(10,0),(109,0),(117,0),(225,0)],[(6,0),(10,0),(109,0),(116,0),(117,0),(118,0),(177,0),(225,0)],[(10,0),(105,0),(116,0),(117,0),(118,0),(137,0),(177,0)],[(10,0),(116,0),(117,0)],[(6,0),(10,0),(109,0),(117,0),(158,0),(177,0),(225,0)],[(10,0),(105,0),(137,0),(177,0)],[(14,0),(156,0),(157,0),(158,0),(225,0)],[(156,0)],[(6,0),(7,0),(10,0),(11,0),(13,0),(103,0),(119,0),(159,0),(199,0)],[(10,0),(113,0),(117,0),(246,0)],[(10,0),(117,0)],[(10,0),(113,0),(117,0)],[(10,0),(105,0),(116,0),(117,0),(118,0),(137,0),(177,0)],[(10,0),(116,0),(117,0),(118,0),(177,0)],[(148,0)],[(76,0),(84,0),(116,0),(204,0),(252,0),(308,0)],[(116,0),(136,0)],[(116,0),(136,0)],[(116,0)],[(116,0)],[(116,0),(176,0)],[(116,0),(176,0)],[(116,0),(224,0)],[(80,0),(116,0),(224,0)],[(76,0),(84,0),(116,0)],[(116,0)],[(116,0)],[(116,0)],[(116,0)],[(76,0),(84,0),(116,0)],[(10,0),(116,0),(117,0),(118,0),(177,0)],[(116,0)],[(116,0)],[(116,0),(300,0)],[(116,0),(300,0)],[(76,0),(84,0),(116,0)],[(116,0),(300,0)],[(116,0)],[(116,0)]]
set_option maxRecDepth 100000 in
def K_90 : List (List ℕ × List (ℕ × ℕ)) := (S_90.toList ++ [[7,z0,z2,z1,z46,z4,z40,z5]]).zip [[],[],[],[(104,0),(114,0),(118,0)],[],[(114,0),(118,0)],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[(114,0),(118,0)],[],[],[(292,0)],[],[(292,0)],[],[(114,0),(118,0)],[],[(188,0)],[(118,0)],[],[(14,0),(114,0),(118,0)],[],[(114,0),(118,0),(146,0)],[],[(114,0),(118,0),(190,0)],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[(104,0),(114,0),(118,0),(150,0)],[],[],[(292,0)],[(292,0)],[],[(104,0),(236,0)],[(104,0),(114,0),(118,0),(150,0)]]
set_option maxRecDepth 100000 in
def K_91 : List (List ℕ × List (ℕ × ℕ)) := (S_91.toList ++ [[7,z0,z2,z1,z4,z29,z3,z3,z5]]).zip [[(236,0)],[(114,0),(118,0),(150,0)],[],[(14,0),(104,0),(114,0),(118,0),(136,0),(150,0)],[(292,0)],[(6,0),(7,0),(9,0),(14,0),(15,0),(75,0),(79,0),(81,0),(105,0),(119,0),(137,0),(151,0),(190,0),(191,0)],[(26,0),(236,0),(237,0),(238,0)],[(114,0),(118,0),(150,0)],[],[],[(114,0),(118,0),(150,0)],[(188,0)],[(6,0)],[],[],[],[],[],[],[],[],[],[],[(114,0),(118,0)],[],[],[(292,0)],[(292,0)],[],[(114,0),(118,0),(146,0),(150,0)],[(118,0),(146,0),(150,0)],[(18,0),(150,0)],[(150,0)],[(18,0),(85,0),(118,0),(150,0)],[],[(146,0),(150,0),(238,0)],[(146,0),(150,0)],[(114,0),(148,0),(150,0)],[(148,0),(150,0)],[],[],[],[],[],[],[],[],[(236,0)],[],[(148,0),(150,0)],[],[],[(292,0)],[(292,0)],[(292,0)],[],[],[(148,0),(150,0)],[],[]]
set_option maxRecDepth 100000 in
def K_92 : List (List ℕ × List (ℕ × ℕ)) := (S_92.toList ++ [[7,z0,z2,z1,z4,z3,z20,z30,z5]]).zip [[],[],[],[],[],[],[],[],[],[(136,0),(146,0),(150,0)],[],[],[(292,0)],[(292,0)],[],[(150,0),(186,0)],[],[(136,0),(146,0),(150,0),(186,0),(190,0)],[],[(6,0),(7,0),(9,0),(75,0),(77,0),(79,0),(115,0),(119,0),(137,0),(147,0),(151,0),(187,0),(191,0)],[(234,0),(238,0)],[(18,0),(136,0),(146,0),(150,0),(176,0)],[(292,0)],[],[(146,0),(150,0)],[(146,0),(150,0)],[(292,0)],[(6,0)],[(236,0)],[],[],[(146,0),(150,0)],[],[],[(6,0)],[],[],[],[],[],[],[],[(146,0),(150,0)],[],[],[(292,0)],[(292,0)],[],[(22,0),(186,0),(190,0)],[(186,0),(190,0)],[],[(176,0),(186,0),(190,0)],[],[],[],[],[],[],[],[]]
set_option maxRecDepth 100000 in
def K_93 : List (List ℕ × List (ℕ × ℕ)) := (S_93.toList ++ [[7,z0,z2,z1,z4,z3,z111,z5]]).zip [[],[(186,0),(190,0)],[],[],[(292,0)],[],[(292,0)],[],[],[(150,0),(186,0),(190,0)],[(186,0),(190,0)],[(22,0),(58,0),(85,0),(190,0)],[(186,0),(190,0)],[],[(22,0),(85,0),(176,0),(186,0),(190,0),(224,0)],[(22,0),(58,0),(85,0),(176,0),(190,0)],[(22,0),(58,0),(85,0),(190,0)],[(22,0),(58,0),(85,0),(190,0)],[(22,0),(85,0),(190,0)],[(22,0),(85,0),(150,0),(186,0),(190,0)],[],[(180,0),(188,0),(204,0)],[(188,0)],[(188,0)],[],[],[],[],[(180,0),(188,0),(204,0)],[(22,0),(58,0),(85,0),(190,0)],[],[],[(292,0)],[(180,0),(204,0),(300,0)],[(292,0)],[],[(292,0)],[],[],[(85,0),(176,0),(186,0),(190,0),(224,0),(234,0)],[(22,0),(58,0),(85,0),(176,0),(188,0),(189,0),(190,0)],[],[],[(236,0)],[],[(236,0)],[],[(85,0),(190,0)],[],[],[(292,0)],[(292,0)],[],[],[],[(85,0),(190,0)],[(186,0),(190,0)],[(186,0),(190,0)],[],[(118,0),(176,0),(186,0),(190,0)]]
set_option maxRecDepth 100000 in
def K_94 : List (List ℕ × List (ℕ × ℕ)) := (S_94.toList ++ [[7,z0,z2,z1,z4,z3,z5]]).zip [[(114,0),(118,0),(186,0),(190,0)],[(118,0),(186,0),(190,0)],[(118,0),(146,0),(150,0),(186,0),(190,0)],[(118,0),(186,0),(190,0)],[],[],[(236,0)],[],[],[(118,0),(186,0),(190,0)],[],[],[(292,0)],[(292,0)],[],[(292,0)],[(22,0),(146,0),(190,0)],[(118,0),(186,0),(190,0)],[(22,0),(190,0)],[(6,0),(7,0),(9,0),(75,0),(79,0),(115,0),(119,0),(147,0),(151,0),(187,0),(191,0)],[(236,0),(238,0)],[],[(186,0),(190,0),(234,0),(238,0)],[(186,0),(190,0)],[(146,0),(186,0),(190,0),(238,0)],[],[(236,0)],[],[(188,0),(190,0)],[],[],[(292,0)],[(292,0)],[],[],[],[(188,0),(189,0),(190,0)],[(118,0),(186,0),(190,0)],[(6,0),(7,0),(22,0),(85,0),(118,0),(177,0)],[(26,0)],[],[(22,0),(85,0),(118,0),(176,0),(186,0),(190,0),(224,0),(238,0)],[(22,0),(58,0),(85,0),(118,0),(176,0),(190,0)],[(22,0),(85,0),(118,0),(190,0),(224,0)],[],[],[(180,0),(188,0),(196,0)],[(188,0)],[(22,0),(85,0),(118,0),(190,0)],[],[],[(292,0)],[(180,0),(196,0),(300,0)],[(292,0)],[],[],[],[(22,0),(85,0),(118,0),(190,0)],[(85,0),(118,0),(190,0)],[(6,0),(7,0),(9,0),(75,0),(79,0),(115,0),(119,0),(147,0),(151,0),(187,0),(191,0)]]
set_option maxRecDepth 100000 in
def K_95 : List (List ℕ × List (ℕ × ℕ)) := (S_95.toList ++ [[7,z0,z2,z1,z4,z3,z23,z12]]).zip [[(186,0),(190,0)],[],[],[(292,0)],[(292,0)],[],[(234,0),(238,0)],[(234,0),(238,0)],[(26,0),(234,0),(238,0)],[(26,0),(238,0)],[(186,0),(234,0),(238,0)],[(186,0),(190,0),(234,0),(238,0)],[(234,0),(238,0)],[],[(292,0)],[(292,0)],[(292,0)],[(292,0)],[],[],[(234,0),(236,0),(237,0),(238,0)],[(26,0),(236,0),(237,0),(238,0)],[(26,0),(190,0),(234,0),(238,0)],[(26,0),(236,0),(237,0),(238,0)],[(236,0)],[(236,0),(292,0)],[(228,0),(236,0),(260,0),(300,0)],[(236,0),(292,0)],[(236,0)],[(236,0)],[(236,0)],[(236,0),(292,0)],[(190,0),(234,0),(238,0)],[(234,0),(236,0),(237,0),(238,0)],[(26,0),(236,0),(237,0),(238,0)],[(186,0),(190,0),(234,0),(238,0)],[(186,0),(236,0),(237,0),(238,0)],[(236,0)],[(236,0),(292,0)],[(236,0)],[(236,0)],[(236,0),(292,0)],[(236,0),(237,0),(238,0)],[(238,0)],[(238,0)],[(190,0),(234,0),(238,0)],[],[],[(292,0)],[(292,0)],[(236,0),(238,0)],[(26,0),(236,0),(237,0),(238,0)],[(236,0),(237,0),(238,0)],[(238,0)],[(6,0),(7,0),(9,0),(75,0),(77,0),(79,0),(115,0),(119,0),(147,0),(151,0),(187,0),(191,0)],[(190,0)],[(6,0),(22,0),(81,0),(105,0),(137,0),(189,0)],[(236,0)],[(6,0),(7,0),(9,0),(75,0),(79,0),(115,0),(119,0),(147,0),(150,0),(151,0),(187,0),(191,0)],[(188,0),(189,0),(190,0),(234,0)]]
set_option maxRecDepth 100000 in
def K_96 : List (List ℕ × List (ℕ × ℕ)) := (S_96.toList ++ [[7,z2,z1,z4,z3,z20,z5,z42]]).zip [[(6,0),(7,0),(9,0),(75,0),(79,0),(115,0),(118,0),(119,0),(147,0),(151,0),(187,0),(190,0),(191,0)],[(118,0),(190,0)],[(6,0)],[(148,0)],[(6,0),(7,0),(9,0),(75,0),(79,0),(115,0),(119,0),(147,0),(151,0),(187,0),(191,0)],[(118,0)],[(114,0),(118,0)],[(6,0),(7,0),(9,0),(75,0),(79,0),(115,0),(119,0),(147,0),(151,0),(187,0),(191,0)],[(186,0),(236,0),(237,0),(238,0)],[(6,0),(18,0),(85,0)],[(236,0)],[(6,0),(7,0),(77,0),(79,0),(119,0),(150,0),(151,0),(191,0)],[(118,0),(150,0)],[],[],[(6,0)],[],[(6,0),(177,0)],[],[(6,0)],[],[],[(6,0)],[],[],[(6,0)],[],[],[],[],[],[],[],[(84,0)],[],[],[(72,0)],[(72,0)],[],[(2,0)],[(108,0)],[],[(96,0)],[(96,0)],[],[],[(128,0)],[],[],[],[],[],[],[],[(180,0)],[],[(2,0)],[],[],[(228,0)]]
set_option maxRecDepth 100000 in
def K_97 : List (List ℕ × List (ℕ × ℕ)) := (S_97.toList).zip [[],[(228,0)],[],[],[(2,0)],[],[(10,0),(11,0),(13,0),(72,0),(74,0),(97,0),(99,0),(101,0),(103,0),(107,0),(109,0),(111,0),(155,0),(159,0),(195,0),(198,0),(199,0),(243,0),(247,0)],[(10,0),(11,0),(13,0),(99,0),(103,0),(107,0),(111,0),(155,0),(159,0),(195,0),(199,0)],[(10,0),(11,0),(13,0),(97,0),(99,0),(101,0),(103,0),(107,0),(111,0),(155,0),(159,0),(195,0),(199,0),(242,0),(243,0),(246,0),(247,0)],[(2,0),(97,0)],[(10,0),(11,0),(13,0),(97,0),(99,0),(101,0),(103,0),(107,0),(109,0),(111,0),(155,0),(158,0),(159,0),(195,0),(199,0),(243,0),(247,0)],[(10,0),(11,0),(13,0),(97,0),(99,0),(101,0),(103,0),(107,0),(111,0),(155,0),(159,0),(195,0),(199,0),(243,0),(246,0),(247,0)],[(10,0),(11,0),(13,0),(97,0),(99,0),(101,0),(103,0),(155,0),(159,0),(195,0),(199,0),(243,0),(247,0)],[(10,0),(11,0),(13,0),(99,0),(103,0),(105,0),(107,0),(109,0),(111,0),(155,0),(159,0),(194,0),(195,0),(198,0),(199,0),(243,0),(247,0)],[(10,0),(11,0),(13,0),(99,0),(103,0),(107,0),(111,0),(155,0),(159,0),(195,0),(199,0)],[(10,0),(11,0),(13,0),(99,0),(102,0),(103,0),(105,0),(107,0),(113,0),(145,0),(155,0),(159,0),(185,0),(195,0),(199,0),(243,0),(245,0),(247,0)],[(10,0),(11,0),(13,0),(99,0),(103,0),(105,0),(107,0),(109,0),(111,0),(154,0),(155,0),(158,0),(159,0),(195,0),(199,0),(243,0),(247,0)],[(10,0),(11,0),(13,0),(99,0),(103,0),(107,0),(111,0),(155,0),(159,0),(195,0),(199,0)],[(6,0),(103,0),(105,0)],[(6,0),(10,0),(102,0),(103,0),(157,0),(159,0)],[],[(6,0),(7,0),(10,0),(11,0),(103,0),(105,0),(159,0)],[(6,0),(7,0),(10,0),(11,0),(103,0),(105,0),(159,0),(199,0)],[(6,0),(7,0),(103,0),(159,0),(199,0),(247,0)],[(6,0),(7,0),(10,0),(11,0),(13,0),(103,0),(116,0),(117,0),(118,0),(119,0),(159,0),(177,0),(199,0),(247,0)],[(6,0),(7,0),(9,0),(75,0),(79,0),(114,0),(115,0),(118,0),(119,0),(147,0),(151,0),(187,0),(190,0),(191,0),(235,0),(239,0)],[(6,0),(7,0),(9,0),(75,0),(79,0),(104,0),(105,0),(114,0),(115,0),(118,0),(119,0),(147,0),(150,0),(151,0),(187,0),(191,0),(235,0),(238,0),(239,0)],[(6,0),(7,0),(9,0),(75,0),(79,0),(114,0),(115,0),(118,0),(119,0),(187,0),(191,0),(235,0),(239,0)],[(6,0),(7,0),(9,0),(75,0),(79,0),(115,0),(119,0),(148,0),(149,0),(150,0),(151,0),(187,0),(191,0),(235,0),(239,0)],[(6,0),(7,0),(9,0),(75,0),(79,0),(115,0),(119,0),(136,0),(137,0),(146,0),(147,0),(150,0),(151,0),(187,0),(191,0),(235,0),(239,0)],[(6,0),(7,0),(9,0),(75,0),(79,0),(115,0),(119,0),(146,0),(147,0),(150,0),(151,0),(235,0),(239,0)],[(6,0),(7,0),(9,0),(73,0),(75,0),(77,0),(79,0),(115,0),(119,0),(147,0),(151,0),(186,0),(187,0),(190,0),(191,0),(235,0),(239,0)],[(6,0),(7,0),(9,0),(22,0),(23,0),(58,0),(75,0),(79,0),(85,0),(119,0),(151,0),(190,0),(191,0),(225,0),(239,0)],[(6,0),(7,0),(9,0),(75,0),(79,0),(85,0),(115,0),(117,0),(119,0),(147,0),(151,0),(190,0),(191,0),(225,0),(235,0),(239,0)],[(6,0),(7,0),(9,0),(75,0),(79,0),(115,0),(118,0),(119,0),(147,0),(151,0),(186,0),(187,0),(190,0),(191,0),(235,0),(239,0)],[(6,0),(7,0),(9,0),(75,0),(79,0),(115,0),(119,0),(147,0),(151,0),(188,0),(189,0),(190,0),(191,0),(235,0),(239,0)],[(6,0),(7,0),(9,0),(22,0),(23,0),(75,0),(79,0),(85,0),(118,0),(119,0),(147,0),(151,0),(190,0),(191,0),(225,0),(239,0)],[(6,0),(7,0),(9,0),(75,0),(79,0),(115,0),(119,0),(147,0),(151,0),(187,0),(191,0)],[(6,0),(7,0),(9,0),(75,0),(79,0),(115,0),(119,0),(147,0),(151,0),(186,0),(187,0),(190,0),(191,0)],[(6,0),(7,0),(9,0),(75,0),(77,0),(79,0),(115,0),(119,0),(147,0),(151,0),(187,0),(191,0),(234,0),(235,0),(238,0),(239,0)],[(6,0),(7,0),(9,0),(26,0),(27,0),(75,0),(79,0),(81,0),(105,0),(115,0),(119,0),(137,0),(147,0),(151,0),(190,0),(191,0),(236,0),(237,0),(238,0),(239,0)],[(6,0),(7,0),(9,0),(75,0),(79,0),(114,0),(115,0),(119,0),(147,0),(151,0),(186,0),(187,0),(191,0),(236,0),(237,0),(238,0),(239,0)],[(6,0),(7,0),(9,0),(75,0),(79,0),(115,0),(119,0),(147,0),(150,0),(151,0),(187,0),(190,0),(191,0),(234,0),(235,0),(238,0),(239,0)],[(2,0),(3,0),(5,0),(83,0),(87,0),(107,0),(111,0),(139,0),(143,0),(179,0),(183,0)],[(6,0),(7,0),(9,0),(75,0),(79,0),(115,0),(119,0),(147,0),(151,0),(187,0),(191,0)]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c_0 : K_0.all (fun kh => stepOK M_ Y_ PD_ PM_ G_ T_cert kh.1 kh.2) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c_1 : K_1.all (fun kh => stepOK M_ Y_ PD_ PM_ G_ T_cert kh.1 kh.2) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c_2 : K_2.all (fun kh => stepOK M_ Y_ PD_ PM_ G_ T_cert kh.1 kh.2) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c_3 : K_3.all (fun kh => stepOK M_ Y_ PD_ PM_ G_ T_cert kh.1 kh.2) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c_4 : K_4.all (fun kh => stepOK M_ Y_ PD_ PM_ G_ T_cert kh.1 kh.2) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c_5 : K_5.all (fun kh => stepOK M_ Y_ PD_ PM_ G_ T_cert kh.1 kh.2) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c_6 : K_6.all (fun kh => stepOK M_ Y_ PD_ PM_ G_ T_cert kh.1 kh.2) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c_7 : K_7.all (fun kh => stepOK M_ Y_ PD_ PM_ G_ T_cert kh.1 kh.2) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c_8 : K_8.all (fun kh => stepOK M_ Y_ PD_ PM_ G_ T_cert kh.1 kh.2) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c_9 : K_9.all (fun kh => stepOK M_ Y_ PD_ PM_ G_ T_cert kh.1 kh.2) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c_10 : K_10.all (fun kh => stepOK M_ Y_ PD_ PM_ G_ T_cert kh.1 kh.2) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c_11 : K_11.all (fun kh => stepOK M_ Y_ PD_ PM_ G_ T_cert kh.1 kh.2) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c_12 : K_12.all (fun kh => stepOK M_ Y_ PD_ PM_ G_ T_cert kh.1 kh.2) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c_13 : K_13.all (fun kh => stepOK M_ Y_ PD_ PM_ G_ T_cert kh.1 kh.2) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c_14 : K_14.all (fun kh => stepOK M_ Y_ PD_ PM_ G_ T_cert kh.1 kh.2) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c_15 : K_15.all (fun kh => stepOK M_ Y_ PD_ PM_ G_ T_cert kh.1 kh.2) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c_16 : K_16.all (fun kh => stepOK M_ Y_ PD_ PM_ G_ T_cert kh.1 kh.2) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c_17 : K_17.all (fun kh => stepOK M_ Y_ PD_ PM_ G_ T_cert kh.1 kh.2) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c_18 : K_18.all (fun kh => stepOK M_ Y_ PD_ PM_ G_ T_cert kh.1 kh.2) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c_19 : K_19.all (fun kh => stepOK M_ Y_ PD_ PM_ G_ T_cert kh.1 kh.2) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c_20 : K_20.all (fun kh => stepOK M_ Y_ PD_ PM_ G_ T_cert kh.1 kh.2) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c_21 : K_21.all (fun kh => stepOK M_ Y_ PD_ PM_ G_ T_cert kh.1 kh.2) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c_22 : K_22.all (fun kh => stepOK M_ Y_ PD_ PM_ G_ T_cert kh.1 kh.2) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c_23 : K_23.all (fun kh => stepOK M_ Y_ PD_ PM_ G_ T_cert kh.1 kh.2) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c_24 : K_24.all (fun kh => stepOK M_ Y_ PD_ PM_ G_ T_cert kh.1 kh.2) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c_25 : K_25.all (fun kh => stepOK M_ Y_ PD_ PM_ G_ T_cert kh.1 kh.2) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c_26 : K_26.all (fun kh => stepOK M_ Y_ PD_ PM_ G_ T_cert kh.1 kh.2) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c_27 : K_27.all (fun kh => stepOK M_ Y_ PD_ PM_ G_ T_cert kh.1 kh.2) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c_28 : K_28.all (fun kh => stepOK M_ Y_ PD_ PM_ G_ T_cert kh.1 kh.2) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c_29 : K_29.all (fun kh => stepOK M_ Y_ PD_ PM_ G_ T_cert kh.1 kh.2) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c_30 : K_30.all (fun kh => stepOK M_ Y_ PD_ PM_ G_ T_cert kh.1 kh.2) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c_31 : K_31.all (fun kh => stepOK M_ Y_ PD_ PM_ G_ T_cert kh.1 kh.2) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c_32 : K_32.all (fun kh => stepOK M_ Y_ PD_ PM_ G_ T_cert kh.1 kh.2) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c_33 : K_33.all (fun kh => stepOK M_ Y_ PD_ PM_ G_ T_cert kh.1 kh.2) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c_34 : K_34.all (fun kh => stepOK M_ Y_ PD_ PM_ G_ T_cert kh.1 kh.2) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c_35 : K_35.all (fun kh => stepOK M_ Y_ PD_ PM_ G_ T_cert kh.1 kh.2) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c_36 : K_36.all (fun kh => stepOK M_ Y_ PD_ PM_ G_ T_cert kh.1 kh.2) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c_37 : K_37.all (fun kh => stepOK M_ Y_ PD_ PM_ G_ T_cert kh.1 kh.2) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c_38 : K_38.all (fun kh => stepOK M_ Y_ PD_ PM_ G_ T_cert kh.1 kh.2) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c_39 : K_39.all (fun kh => stepOK M_ Y_ PD_ PM_ G_ T_cert kh.1 kh.2) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c_40 : K_40.all (fun kh => stepOK M_ Y_ PD_ PM_ G_ T_cert kh.1 kh.2) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c_41 : K_41.all (fun kh => stepOK M_ Y_ PD_ PM_ G_ T_cert kh.1 kh.2) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c_42 : K_42.all (fun kh => stepOK M_ Y_ PD_ PM_ G_ T_cert kh.1 kh.2) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c_43 : K_43.all (fun kh => stepOK M_ Y_ PD_ PM_ G_ T_cert kh.1 kh.2) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c_44 : K_44.all (fun kh => stepOK M_ Y_ PD_ PM_ G_ T_cert kh.1 kh.2) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c_45 : K_45.all (fun kh => stepOK M_ Y_ PD_ PM_ G_ T_cert kh.1 kh.2) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c_46 : K_46.all (fun kh => stepOK M_ Y_ PD_ PM_ G_ T_cert kh.1 kh.2) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c_47 : K_47.all (fun kh => stepOK M_ Y_ PD_ PM_ G_ T_cert kh.1 kh.2) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c_48 : K_48.all (fun kh => stepOK M_ Y_ PD_ PM_ G_ T_cert kh.1 kh.2) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c_49 : K_49.all (fun kh => stepOK M_ Y_ PD_ PM_ G_ T_cert kh.1 kh.2) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c_50 : K_50.all (fun kh => stepOK M_ Y_ PD_ PM_ G_ T_cert kh.1 kh.2) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c_51 : K_51.all (fun kh => stepOK M_ Y_ PD_ PM_ G_ T_cert kh.1 kh.2) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c_52 : K_52.all (fun kh => stepOK M_ Y_ PD_ PM_ G_ T_cert kh.1 kh.2) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c_53 : K_53.all (fun kh => stepOK M_ Y_ PD_ PM_ G_ T_cert kh.1 kh.2) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c_54 : K_54.all (fun kh => stepOK M_ Y_ PD_ PM_ G_ T_cert kh.1 kh.2) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c_55 : K_55.all (fun kh => stepOK M_ Y_ PD_ PM_ G_ T_cert kh.1 kh.2) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c_56 : K_56.all (fun kh => stepOK M_ Y_ PD_ PM_ G_ T_cert kh.1 kh.2) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c_57 : K_57.all (fun kh => stepOK M_ Y_ PD_ PM_ G_ T_cert kh.1 kh.2) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c_58 : K_58.all (fun kh => stepOK M_ Y_ PD_ PM_ G_ T_cert kh.1 kh.2) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c_59 : K_59.all (fun kh => stepOK M_ Y_ PD_ PM_ G_ T_cert kh.1 kh.2) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c_60 : K_60.all (fun kh => stepOK M_ Y_ PD_ PM_ G_ T_cert kh.1 kh.2) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c_61 : K_61.all (fun kh => stepOK M_ Y_ PD_ PM_ G_ T_cert kh.1 kh.2) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c_62 : K_62.all (fun kh => stepOK M_ Y_ PD_ PM_ G_ T_cert kh.1 kh.2) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c_63 : K_63.all (fun kh => stepOK M_ Y_ PD_ PM_ G_ T_cert kh.1 kh.2) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c_64 : K_64.all (fun kh => stepOK M_ Y_ PD_ PM_ G_ T_cert kh.1 kh.2) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c_65 : K_65.all (fun kh => stepOK M_ Y_ PD_ PM_ G_ T_cert kh.1 kh.2) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c_66 : K_66.all (fun kh => stepOK M_ Y_ PD_ PM_ G_ T_cert kh.1 kh.2) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c_67 : K_67.all (fun kh => stepOK M_ Y_ PD_ PM_ G_ T_cert kh.1 kh.2) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c_68 : K_68.all (fun kh => stepOK M_ Y_ PD_ PM_ G_ T_cert kh.1 kh.2) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c_69 : K_69.all (fun kh => stepOK M_ Y_ PD_ PM_ G_ T_cert kh.1 kh.2) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c_70 : K_70.all (fun kh => stepOK M_ Y_ PD_ PM_ G_ T_cert kh.1 kh.2) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c_71 : K_71.all (fun kh => stepOK M_ Y_ PD_ PM_ G_ T_cert kh.1 kh.2) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c_72 : K_72.all (fun kh => stepOK M_ Y_ PD_ PM_ G_ T_cert kh.1 kh.2) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c_73 : K_73.all (fun kh => stepOK M_ Y_ PD_ PM_ G_ T_cert kh.1 kh.2) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c_74 : K_74.all (fun kh => stepOK M_ Y_ PD_ PM_ G_ T_cert kh.1 kh.2) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c_75 : K_75.all (fun kh => stepOK M_ Y_ PD_ PM_ G_ T_cert kh.1 kh.2) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c_76 : K_76.all (fun kh => stepOK M_ Y_ PD_ PM_ G_ T_cert kh.1 kh.2) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c_77 : K_77.all (fun kh => stepOK M_ Y_ PD_ PM_ G_ T_cert kh.1 kh.2) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c_78 : K_78.all (fun kh => stepOK M_ Y_ PD_ PM_ G_ T_cert kh.1 kh.2) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c_79 : K_79.all (fun kh => stepOK M_ Y_ PD_ PM_ G_ T_cert kh.1 kh.2) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c_80 : K_80.all (fun kh => stepOK M_ Y_ PD_ PM_ G_ T_cert kh.1 kh.2) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c_81 : K_81.all (fun kh => stepOK M_ Y_ PD_ PM_ G_ T_cert kh.1 kh.2) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c_82 : K_82.all (fun kh => stepOK M_ Y_ PD_ PM_ G_ T_cert kh.1 kh.2) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c_83 : K_83.all (fun kh => stepOK M_ Y_ PD_ PM_ G_ T_cert kh.1 kh.2) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c_84 : K_84.all (fun kh => stepOK M_ Y_ PD_ PM_ G_ T_cert kh.1 kh.2) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c_85 : K_85.all (fun kh => stepOK M_ Y_ PD_ PM_ G_ T_cert kh.1 kh.2) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c_86 : K_86.all (fun kh => stepOK M_ Y_ PD_ PM_ G_ T_cert kh.1 kh.2) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c_87 : K_87.all (fun kh => stepOK M_ Y_ PD_ PM_ G_ T_cert kh.1 kh.2) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c_88 : K_88.all (fun kh => stepOK M_ Y_ PD_ PM_ G_ T_cert kh.1 kh.2) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c_89 : K_89.all (fun kh => stepOK M_ Y_ PD_ PM_ G_ T_cert kh.1 kh.2) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c_90 : K_90.all (fun kh => stepOK M_ Y_ PD_ PM_ G_ T_cert kh.1 kh.2) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c_91 : K_91.all (fun kh => stepOK M_ Y_ PD_ PM_ G_ T_cert kh.1 kh.2) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c_92 : K_92.all (fun kh => stepOK M_ Y_ PD_ PM_ G_ T_cert kh.1 kh.2) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c_93 : K_93.all (fun kh => stepOK M_ Y_ PD_ PM_ G_ T_cert kh.1 kh.2) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c_94 : K_94.all (fun kh => stepOK M_ Y_ PD_ PM_ G_ T_cert kh.1 kh.2) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c_95 : K_95.all (fun kh => stepOK M_ Y_ PD_ PM_ G_ T_cert kh.1 kh.2) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c_96 : K_96.all (fun kh => stepOK M_ Y_ PD_ PM_ G_ T_cert kh.1 kh.2) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c_97 : K_97.all (fun kh => stepOK M_ Y_ PD_ PM_ G_ T_cert kh.1 kh.2) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hK_cert : T_cert.toList = (((((((K_0 ++ (K_1 ++ K_2)) ++ (K_3 ++ (K_4 ++ K_5))) ++ ((K_6 ++ (K_7 ++ K_8)) ++ (K_9 ++ (K_10 ++ K_11)))) ++ (((K_12 ++ (K_13 ++ K_14)) ++ (K_15 ++ (K_16 ++ K_17))) ++ ((K_18 ++ (K_19 ++ K_20)) ++ (K_21 ++ (K_22 ++ K_23))))) ++ ((((K_24 ++ (K_25 ++ K_26)) ++ (K_27 ++ (K_28 ++ K_29))) ++ ((K_30 ++ (K_31 ++ K_32)) ++ (K_33 ++ (K_34 ++ K_35)))) ++ (((K_36 ++ (K_37 ++ K_38)) ++ (K_39 ++ (K_40 ++ K_41))) ++ ((K_42 ++ (K_43 ++ K_44)) ++ ((K_45 ++ K_46) ++ (K_47 ++ K_48)))))) ++ (((((K_49 ++ (K_50 ++ K_51)) ++ (K_52 ++ (K_53 ++ K_54))) ++ ((K_55 ++ (K_56 ++ K_57)) ++ (K_58 ++ (K_59 ++ K_60)))) ++ (((K_61 ++ (K_62 ++ K_63)) ++ (K_64 ++ (K_65 ++ K_66))) ++ ((K_67 ++ (K_68 ++ K_69)) ++ (K_70 ++ (K_71 ++ K_72))))) ++ ((((K_73 ++ (K_74 ++ K_75)) ++ (K_76 ++ (K_77 ++ K_78))) ++ ((K_79 ++ (K_80 ++ K_81)) ++ (K_82 ++ (K_83 ++ K_84)))) ++ (((K_85 ++ (K_86 ++ K_87)) ++ (K_88 ++ (K_89 ++ K_90))) ++ ((K_91 ++ (K_92 ++ K_93)) ++ ((K_94 ++ K_95) ++ (K_96 ++ K_97)))))))).map Prod.fst := by decide +kernel

set_option maxRecDepth 100000 in
theorem hT_cert : ∀ x, T_cert.mem x = true → ∃ h, (stepOK M_ Y_ PD_ PM_ G_ T_cert) x h = true :=
  cover (p := stepOK M_ Y_ PD_ PM_ G_ T_cert) T_cert _ hK_cert ((all_app (all_app (all_app (all_app (all_app (all_app c_0 (all_app c_1 c_2)) (all_app c_3 (all_app c_4 c_5))) (all_app (all_app c_6 (all_app c_7 c_8)) (all_app c_9 (all_app c_10 c_11)))) (all_app (all_app (all_app c_12 (all_app c_13 c_14)) (all_app c_15 (all_app c_16 c_17))) (all_app (all_app c_18 (all_app c_19 c_20)) (all_app c_21 (all_app c_22 c_23))))) (all_app (all_app (all_app (all_app c_24 (all_app c_25 c_26)) (all_app c_27 (all_app c_28 c_29))) (all_app (all_app c_30 (all_app c_31 c_32)) (all_app c_33 (all_app c_34 c_35)))) (all_app (all_app (all_app c_36 (all_app c_37 c_38)) (all_app c_39 (all_app c_40 c_41))) (all_app (all_app c_42 (all_app c_43 c_44)) (all_app (all_app c_45 c_46) (all_app c_47 c_48)))))) (all_app (all_app (all_app (all_app (all_app c_49 (all_app c_50 c_51)) (all_app c_52 (all_app c_53 c_54))) (all_app (all_app c_55 (all_app c_56 c_57)) (all_app c_58 (all_app c_59 c_60)))) (all_app (all_app (all_app c_61 (all_app c_62 c_63)) (all_app c_64 (all_app c_65 c_66))) (all_app (all_app c_67 (all_app c_68 c_69)) (all_app c_70 (all_app c_71 c_72))))) (all_app (all_app (all_app (all_app c_73 (all_app c_74 c_75)) (all_app c_76 (all_app c_77 c_78))) (all_app (all_app c_79 (all_app c_80 c_81)) (all_app c_82 (all_app c_83 c_84)))) (all_app (all_app (all_app c_85 (all_app c_86 c_87)) (all_app c_88 (all_app c_89 c_90))) (all_app (all_app c_91 (all_app c_92 c_93)) (all_app (all_app c_94 c_95) (all_app c_96 c_97))))))))

theorem base : ∀ s : ℕ, HasCircuitSize 6 (fun x : Fin 6 → Bool => Nat.testBit (3941264040 * 2 ^ 32 + 3937058816) (idx6 x)) s → 10 ≤ s :=
  lb_cert _ L_ M_ Y_ XS_ PD_ PM_ G_ T_cert 9 10 rfl (by decide +kernel) (by decide +kernel) (by decide +kernel) ⟨fun _ => false, fun _ => true, by decide +kernel⟩ (by decide +kernel) (by decide +kernel) hT_cert (by decide +kernel)

end B0

end R0

end Cofactor

namespace Upper

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def witness : Circuit :=
  ⟨[⟨.and, [1, 2]⟩, ⟨.or, [1, 3]⟩, ⟨.and, [4, 5]⟩, ⟨.or, [2, 7]⟩, ⟨.and, [5, 9]⟩, ⟨.or, [4, 10]⟩, ⟨.or, [3, 8]⟩, ⟨.and, [6, 12]⟩, ⟨.and, [0, 11]⟩, ⟨.or, [13, 14]⟩], 15⟩

theorem witnessMono : Monotone2 witness := by
  simp [witness, Monotone2]

theorem witnessSize : witness.size = 10 := rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem witnessEval : ∀ x : Fin 6 → Bool,
    witness.eval (List.ofFn x) = Nat.testBit (3941264040 * 2 ^ 32 + 3937058816) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0) := by
  decide +kernel

end Upper

end PEqualNP.Outside.L_meta_123197_aux

open PEqualNP.Outside.L_meta_123197_aux in
theorem PEqualNP.Outside.L_meta_123197 : (∀ s : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => Nat.testBit (3941264040 * 2 ^ 32 + 3937058816) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0)) s → ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.Monotone2 C ∧ C.size ≤ s ∧ ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = Nat.testBit (3941264040 * 2 ^ 32 + 3937058816) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0)) := by
  intro s h
  refine ⟨Upper.witness, Upper.witnessMono, ?_, Upper.witnessEval⟩
  rw [Upper.witnessSize]
  simp only [Cofactor.sum_eq] at h
  exact Cofactor.R0.B0.base s h
