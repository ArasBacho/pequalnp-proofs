import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_2238
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.MetaComplexity.NestedCover

section Bank
variable {σ : Type} {n : ℕ}
abbrev Col (σ : Type) := σ → Bool
def raw (x : σ → Fin n → Bool) (i : σ) := List.ofFn (x i)
def val (x : σ → Fin n → Bool) (gs : List Gate) (p : ℕ) : Col σ :=
  fun i => ((Circuit.mk gs 0).wires (raw x i)).getD p false
def conj (f g : Col σ) : Col σ := fun i => f i && g i
def disj (f g : Col σ) : Col σ := fun i => f i || g i
theorem wirelen (gs : List Gate) (w : List Bool) :
    ((Circuit.mk gs 0).wires w).length = w.length + gs.length := by
  induction gs using List.reverseRecOn with
  | nil => simp [Circuit.wires]
  | append_singleton gs g ih =>
    simpa [Circuit.wires, List.foldl_append, Nat.add_assoc] using congrArg Nat.succ ih

theorem old (x : σ → Fin n → Bool) (gs : List Gate) (g : Gate) {p} (hp : p < n + gs.length) :
    val x (gs ++ [g]) p = val x gs p := by
  funext i
  have len := wirelen gs (raw x i)
  rw [show (raw x i).length = n by simp [raw]] at len
  simp only [val, Circuit.wires, List.foldl_append, List.foldl_cons, List.foldl_nil]
  change (((Circuit.mk gs 0).wires (raw x i)) ++ [_]).getD p false = _
  exact List.getD_append _ _ _ _ (by omega)

theorem fresh (x : σ → Fin n → Bool) (gs : List Gate) (g : Gate) (i : σ) :
    val x (gs ++ [g]) (n + gs.length) i = g.op.eval (g.inputs.map fun p => val x gs p i) := by
  have len := wirelen gs (raw x i)
  rw [show (raw x i).length = n by simp [raw]] at len
  simp only [val, Circuit.wires, List.foldl_append, List.foldl_cons, List.foldl_nil]
  change (((Circuit.mk gs 0).wires (raw x i)) ++ [_]).getD _ false = _
  rw [← len, List.getD_append_right _ _ _ _ (by omega)]
  simp

theorem extendBack (gs : List Gate) (g : Gate) (h : ReadsBack n ⟨gs, 0⟩)
    (ok : ∀ p ∈ g.inputs, p < n + gs.length) : ReadsBack n ⟨gs ++ [g], 0⟩ := by
  intro j hj p hp
  simp only [List.length_append, List.length_singleton] at hj
  by_cases hj' : j < gs.length
  · apply h j hj' p
    simpa only [gateAt, List.getD_append _ _ _ _ hj'] using hp
  · obtain rfl : j = gs.length := by omega
    apply ok
    simpa [gateAt, List.getD_append_right _ _ _ _ (le_refl _)] using hp

def Built (x : σ → Fin n → Bool) (k : ℕ) (S : Set (Col σ)) :=
  ∃ gs : List Gate, Monotone2 ⟨gs, 0⟩ ∧ ReadsBack n ⟨gs, 0⟩ ∧ gs.length ≤ k ∧
    ∀ f ∈ S, ∃ p < n + gs.length, val x gs p = f
variable {x : σ → Fin n → Bool} {k : ℕ} {S : Set (Col σ)}

theorem start : Built x 0 (Set.range (fun j : Fin n => fun i => x i j)) := by
  refine ⟨[], by simp [Monotone2], by simp [ReadsBack], by simp, ?_⟩
  rintro f ⟨j, rfl⟩
  exact ⟨j, by simp, by funext i; simp [val, Circuit.wires, raw]⟩

theorem Built.relax {K : ℕ} {T : Set (Col σ)} (ih : Built x k S) (sz : k ≤ K) (sub : T ⊆ S) :
    Built x K T := by
  obtain ⟨gs, fan, back, le, signal⟩ := ih
  exact ⟨gs, fan, back, le.trans sz, fun f hf => signal f (sub hf)⟩

theorem Built.gate (op : GateOp) (hop : op = .and ∨ op = .or) {f z : Col σ} (ih : Built x k S)
    (hf : f ∈ S) (hg : z ∈ S) :
    Built x (k+1) (insert (fun i => op.eval [f i, z i]) S) := by
  obtain ⟨gs, fan, back, sz, sig⟩ := ih
  obtain ⟨a, ha, ea⟩ := sig _ hf
  obtain ⟨b, hb, eb⟩ := sig _ hg
  let g : Gate := ⟨op, [a, b]⟩
  refine ⟨gs ++ [g], ?_, ?_, by simpa using sz, ?_⟩
  · intro j hj
    rcases List.mem_append.mp hj with oj | nj
    · exact fan j oj
    · obtain rfl : j = g := List.mem_singleton.mp nj
      rcases hop with rfl | rfl <;> simp [g]
  · apply extendBack _ _ back
    simp_all [g]
  · intro f mem
    rcases mem with rfl | mem
    · refine ⟨n + gs.length, by simp, ?_⟩
      funext i; rw [fresh]; simp [g, ea, eb]
    · obtain ⟨p, hp, eq⟩ := sig _ mem
      exact ⟨p, by simp; omega, (old _ _ _ hp).trans eq⟩

theorem Built.andGate {f z : Col σ} (ih : Built x k S) (hf : f ∈ S) (hg : z ∈ S) :
    Built x (k+1) (insert (conj f z) S) := by
  have := Built.gate .and (Or.inl rfl) ih hf hg
  convert this using 2
  funext i; simp [conj, GateOp.eval]

theorem Built.orGate {f z : Col σ} (ih : Built x k S) (hf : f ∈ S) (hg : z ∈ S) :
    Built x (k+1) (insert (disj f z) S) := by
  have := Built.gate .or (Or.inr rfl) ih hf hg
  convert this using 2
  funext i; simp [disj, GateOp.eval]

def Grow (x : σ → Fin n → Bool) (k : ℕ) (S : Set (Col σ)) (b : ℕ) (f : Col σ) :=
  ∃ T, Built x (k+b) T ∧ S ⊆ T ∧ f ∈ T

theorem batch {ι : Type} (s : Finset ι) (F : ι → Col σ) (b : ℕ) (H : Built x k S)
    (make : ∀ {K T}, Built x K T → S ⊆ T → ∀ a ∈ s, Grow x K T b (F a)) :
    ∃ T, Built x (k + s.card*b) T ∧ S ⊆ T ∧ ∀ a ∈ s, F a ∈ T := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨S, by simpa using H, Set.Subset.rfl, by simp⟩
  | @insert a s fr ih =>
    obtain ⟨U, hU, sub, allU⟩ := ih (fun h st i hi => make h st i (Finset.mem_insert_of_mem hi))
    obtain ⟨T, hT, ut, hit⟩ := make hU sub a (Finset.mem_insert_self _ _)
    refine ⟨T, by simpa [Finset.card_insert_of_notMem fr, Nat.add_mul, Nat.add_assoc] using hT,
      sub.trans ut, ?_⟩
    intro i hi
    rcases Finset.mem_insert.mp hi with rfl | hh
    · exact hit
    · exact ut (allU _ hh)

theorem allFold {ι : Type} (s : Finset ι) (F : ι → Col σ) (H : Built x k S)
    (unit : (fun _ => true) ∈ S) (get : ∀ a ∈ s, F a ∈ S) :
    Grow x k S s.card (fun j => decide (∀ a ∈ s, F a j = true)) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨S, by simpa using H, Set.Subset.rfl, by simpa using unit⟩
  | @insert a s fr ih =>
    obtain ⟨T, h, st, ft⟩ := ih (fun a ha => get a (Finset.mem_insert_of_mem ha))
    have g := Built.andGate h (st (get a (Finset.mem_insert_self _ _))) ft
    refine ⟨_, by simpa [Finset.card_insert_of_notMem fr, Nat.add_assoc] using g,
      st.trans (Set.subset_insert _ _), ?_⟩
    apply Set.mem_insert_iff.mpr; left
    funext j
    simp [conj, Bool.decide_and]

theorem anyFold {ι : Type} (s : Finset ι) (F : ι → Col σ) (H : Built x k S)
    (unit : (fun _ => false) ∈ S) (get : ∀ a ∈ s, F a ∈ S) :
    Grow x k S s.card (fun j => decide (∃ a ∈ s, F a j = true)) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨S, by simpa using H, Set.Subset.rfl, by simpa using unit⟩
  | @insert a s fr ih =>
    obtain ⟨T, h, st, ft⟩ := ih (fun a ha => get a (Finset.mem_insert_of_mem ha))
    have g := Built.orGate h (st (get a (Finset.mem_insert_self _ _))) ft
    refine ⟨_, by simpa [Finset.card_insert_of_notMem fr, Nat.add_assoc] using g,
      st.trans (Set.subset_insert _ _), ?_⟩
    apply Set.mem_insert_iff.mpr; left
    funext j
    simp [disj, Bool.decide_or]

end Bank

theorem flat_length {k w : ℕ} (L : Fin k → List Bool) (hL : ∀ i, (L i).length = w) :
    (List.ofFn L).flatten.length = k * w := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [List.ofFn_succ, List.flatten_cons, List.length_append, ih _ (fun i => hL _), hL]
    ring

theorem flat_getD {k w : ℕ} (L : Fin k → List Bool) (hL : ∀ i, (L i).length = w) (i : Fin k)
    (j : ℕ) (hj : j < w) : (List.ofFn L).flatten.getD (w*i+j) false = (L i).getD j false := by
  induction k with
  | zero => exact i.elim0
  | succ k ih =>
    rw [List.ofFn_succ, List.flatten_cons]
    refine Fin.cases ?_ (fun i => ?_) i
    · simp only [Fin.val_zero, mul_zero, zero_add]
      exact List.getD_append _ _ _ _ (by rw [hL]; exact hj)
    · rw [List.getD_append_right _ _ _ _ (by rw [hL]; simp; nlinarith), hL]
      have : w * ↑i.succ + j - w = w * i + j := by simp [Fin.val_succ]; rw [Nat.mul_succ]; omega
      rw [this, ih _ (fun i => hL _)]

abbrev Dom (K : ℕ) := Fin 3 × Fin K
def ind (c d : Fin 3) : ℤ := if c = 0 ∧ d = 2 then 1 else 0
def zI (z : Bool) : ℤ := if z then 1 else 0
def rel {K : ℕ} (z : Bool) (α β : Dom K) : Prop :=
  α.1 ≠ β.1 ∧ (α.2 : ℤ) - β.2 = ind α.1 β.1 - zI z
instance {K : ℕ} (z : Bool) (α β : Dom K) : Decidable (rel z α β) := by
  unfold rel; infer_instance

def hL {K : ℕ} (α : Dom K) : ℤ := 6 * (α.2 : ℤ) + ![0, 4, 2] α.1
def hR {K : ℕ} (β : Dom K) : ℤ := 6 * (β.2 : ℤ) + ![3, 1, 5] β.1

theorem rel_height {K : ℕ} {z : Bool} {α β : Dom K} (h : rel z α β) :
    hR β - hL α - 6 * zI z = 1 ∨ hR β - hL α - 6 * zI z = -1 := by
  obtain ⟨c, k⟩ := α
  obtain ⟨d, l⟩ := β
  obtain ⟨h1, h2⟩ := h
  simp only at h1 h2
  unfold hL hR
  simp only
  fin_cases c <;> fin_cases d <;> cases z <;> simp_all [ind, zI] <;> omega

theorem hL_even {K : ℕ} (α : Dom K) : hL α % 2 = 0 := by
  obtain ⟨c, k⟩ := α; unfold hL; fin_cases c <;> simp <;> omega
theorem hR_odd {K : ℕ} (β : Dom K) : hR β % 2 = 1 := by
  obtain ⟨c, k⟩ := β; unfold hR; fin_cases c <;> simp <;> omega
theorem hL_inj {K : ℕ} {α α' : Dom K} (h : hL α = hL α') : α = α' := by
  obtain ⟨c, k⟩ := α; obtain ⟨c', k'⟩ := α'
  unfold hL at h; simp only at h
  have : k = k' ∧ c = c' := by
    fin_cases c <;> fin_cases c' <;> simp at h ⊢ <;> omega
  rw [this.1, this.2]
theorem hR_inj {K : ℕ} {α α' : Dom K} (h : hR α = hR α') : α = α' := by
  obtain ⟨c, k⟩ := α; obtain ⟨c', k'⟩ := α'
  unfold hR at h; simp only at h
  have : k = k' ∧ c = c' := by
    fin_cases c <;> fin_cases c' <;> simp at h ⊢ <;> omega
  rw [this.1, this.2]

theorem no_cross {K : ℕ} {z : Bool} {a1 a2 b1 b2 : Dom K} (r1 : rel z a1 b1) (r2 : rel z a2 b2)
    (ha : hL a1 < hL a2) (hb : hR b2 < hR b1) : False := by
  have e1 := rel_height r1
  have e2 := rel_height r2
  have p1 := hL_even a1; have p2 := hL_even a2; have q1 := hR_odd b1; have q2 := hR_odd b2
  omega

section Csp
variable {a b m K : ℕ} (u : Fin m → Fin a) (v : Fin m → Fin b)

abbrev V (a b : ℕ) := Fin a ⊕ Fin b

def perm (E : Fin m → Fin 3 → Fin 3 → Bool) (z : Fin m → Bool) (e : Fin m) (α β : Dom K) : Bool :=
  E e α.1 β.1 && decide (rel (z e) α β)

def init (A : Fin a → Fin 3 → Bool) (B : Fin b → Fin 3 → Bool) : V a b → Dom K → Bool
  | .inl x, α => A x α.1
  | .inr y, β => B y β.1

def step (E : Fin m → Fin 3 → Fin 3 → Bool) (z : Fin m → Bool) (P : V a b → Dom K → Bool) :
    V a b → Dom K → Bool
  | .inl x, α => P (.inl x) α && decide (∀ e ∈ Finset.univ.filter (fun e => u e = x),
      ∃ β ∈ (Finset.univ : Finset (Dom K)), (perm E z e α β && P (.inr (v e)) β) = true)
  | .inr y, β => P (.inr y) β && decide (∀ e ∈ Finset.univ.filter (fun e => v e = y),
      ∃ α ∈ (Finset.univ : Finset (Dom K)), (perm E z e α β && P (.inl (u e)) α) = true)

def Sol (A : Fin a → Fin 3 → Bool) (B : Fin b → Fin 3 → Bool) (E : Fin m → Fin 3 → Fin 3 → Bool)
    (z : Fin m → Bool) (sol : V a b → Dom K) : Prop :=
  (∀ w, init A B w (sol w) = true) ∧ ∀ e, perm E z e (sol (.inl (u e))) (sol (.inr (v e))) = true

variable {u v}
variable {E : Fin m → Fin 3 → Fin 3 → Bool} {z : Fin m → Bool}

theorem step_le {P : V a b → Dom K → Bool} {w α} (h : step u v E z P w α = true) : P w α = true := by
  cases w <;> simp_all [step]

theorem step_mono {P Q : V a b → Dom K → Bool} (hPQ : ∀ w α, P w α = true → Q w α = true) {w α}
    (h : step u v E z P w α = true) : step u v E z Q w α = true := by
  cases w with
  | inl x =>
    simp only [step, Bool.and_eq_true, decide_eq_true_eq] at h ⊢
    refine ⟨hPQ _ _ h.1, fun e he => ?_⟩
    obtain ⟨β, hβ, h21, h22⟩ := h.2 e he
    exact ⟨β, hβ, h21, hPQ _ _ h22⟩
  | inr y =>
    simp only [step, Bool.and_eq_true, decide_eq_true_eq] at h ⊢
    refine ⟨hPQ _ _ h.1, fun e he => ?_⟩
    obtain ⟨β, hβ, h21, h22⟩ := h.2 e he
    exact ⟨β, hβ, h21, hPQ _ _ h22⟩

theorem step_keeps {A B} {sol : V a b → Dom K} (hs : Sol u v A B E z sol)
    {P : V a b → Dom K → Bool} (hP : ∀ w, P w (sol w) = true) (w) :
    step u v E z P w (sol w) = true := by
  cases w with
  | inl x =>
    simp only [step, Bool.and_eq_true, decide_eq_true_eq]
    refine ⟨hP _, fun e he => ⟨sol (.inr (v e)), Finset.mem_univ _, ?_⟩⟩
    simp only [Finset.mem_filter] at he
    have := hs.2 e; rw [he.2] at this
    simp [this, hP]
  | inr y =>
    simp only [step, Bool.and_eq_true, decide_eq_true_eq]
    refine ⟨hP _, fun e he => ⟨sol (.inl (u e)), Finset.mem_univ _, ?_⟩⟩
    simp only [Finset.mem_filter] at he
    have := hs.2 e; rw [he.2] at this
    simp [this, hP]

def cnt (P : V a b → Dom K → Bool) : ℕ :=
  (Finset.univ.filter (fun p : V a b × Dom K => P p.1 p.2 = true)).card

theorem cnt_lt {P : V a b → Dom K → Bool} (hne : step u v E z P ≠ P) :
    cnt (step u v E z P) < cnt P := by
  apply Finset.card_lt_card
  rw [Finset.ssubset_iff_subset_ne]
  constructor
  · intro p; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact step_le
  · intro heq
    apply hne
    funext w α
    have := congrArg (fun s => (w, α) ∈ s) heq
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, eq_iff_iff] at this
    cases h : P w α
    · cases h' : step u v E z P w α
      · rfl
      · rw [step_le h'] at h; cases h
    · exact this.mpr h

theorem stabilize (P0 : V a b → Dom K → Bool) :
    let M := Fintype.card (V a b × Dom K)
    step u v E z ((step u v E z)^[M+1] P0) = (step u v E z)^[M+1] P0 := by
  intro M
  have key : ∀ t, step u v E z ((step u v E z)^[t] P0) = (step u v E z)^[t] P0 ∨
      cnt ((step u v E z)^[t] P0) + t ≤ M := by
    intro t
    induction t with
    | zero =>
      right; simp only [Function.iterate_zero, id, add_zero]
      exact (Finset.card_le_univ _)
    | succ t ih =>
      rw [Function.iterate_succ_apply']
      by_cases hf : step u v E z ((step u v E z)^[t] P0) = (step u v E z)^[t] P0
      · left; rw [hf, hf]
      · right
        have := cnt_lt hf
        rcases ih with h | h
        · exact absurd h hf
        · omega
  rcases key (M+1) with h | h
  · exact h
  · omega

theorem iter_le {P0 : V a b → Dom K → Bool} (t : ℕ) {w α}
    (h : (step u v E z)^[t] P0 w α = true) : P0 w α = true := by
  induction t generalizing w α with
  | zero => simpa using h
  | succ t ih =>
    rw [Function.iterate_succ_apply'] at h
    exact ih (step_le h)

theorem iter_keeps {A B} {sol : V a b → Dom K} (hs : Sol u v A B E z sol) (t : ℕ) (w) :
    (step u v E z)^[t] (init A B) w (sol w) = true := by
  induction t generalizing w with
  | zero => exact hs.1 w
  | succ t ih =>
    rw [Function.iterate_succ_apply']
    exact step_keeps hs ih w

def ht : V a b → Dom K → ℤ
  | .inl _ => hL
  | .inr _ => hR

theorem perm_rel {e} {α β : Dom K} (h : perm E z e α β = true) : rel (z e) α β := by
  simp only [perm, Bool.and_eq_true, decide_eq_true_eq] at h; exact h.2

theorem sound {A B} {P : V a b → Dom K → Bool} (fix : step u v E z P = P)
    (sub : ∀ w α, P w α = true → init A B w α = true) (ne : ∀ w, ∃ α, P w α = true) :
    ∃ sol : V a b → Dom K, Sol u v A B E z sol := by
  have hne : ∀ w, (Finset.univ.filter (fun α => P w α = true)).Nonempty := by
    intro w; obtain ⟨α, h⟩ := ne w; exact ⟨α, by simp [h]⟩
  choose sol hsol hmin using fun w => Finset.exists_min_image _ (ht w) (hne w)
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hsol hmin
  refine ⟨sol, fun w => sub _ _ (hsol w), fun e => ?_⟩
  have hx := hsol (.inl (u e))
  have hy := hsol (.inr (v e))
  rw [← fix] at hx hy
  simp only [step, Bool.and_eq_true, decide_eq_true_eq] at hx hy
  obtain ⟨β1, -, hb1⟩ := hx.2 e (by simp)
  obtain ⟨α1, -, ha1⟩ := hy.2 e (by simp)
  have m1 : hL (sol (.inl (u e))) ≤ hL α1 := hmin (.inl (u e)) α1 ha1.2
  have m2 : hR (sol (.inr (v e))) ≤ hR β1 := hmin (.inr (v e)) β1 hb1.2
  by_cases e1 : hL (sol (.inl (u e))) = hL α1
  · rw [hL_inj e1]; exact ha1.1
  by_cases e2 : hR (sol (.inr (v e))) = hR β1
  · rw [hR_inj e2]; exact hb1.1
  exact (no_cross (perm_rel hb1.1) (perm_rel ha1.1) (lt_of_le_of_ne m1 e1)
    (lt_of_le_of_ne m2 e2)).elim

theorem decides {A B} :
    let M := Fintype.card (V a b × Dom K)
    (∀ w, ∃ α : Dom K, (step u v E z)^[M+1] (init A B) w α = true) ↔ ∃ sol : V a b → Dom K, Sol u v A B E z sol := by
  intro M
  constructor
  · intro h
    exact sound (stabilize _) (fun w α hw => iter_le _ hw) h
  · rintro ⟨sol, hs⟩ w
    exact ⟨sol w, iter_keeps hs _ w⟩

end Csp
section Rank
def rank (Vs : Finset ℤ) (t : ℤ) : ℕ := (Vs.filter (fun s => t < s)).card

theorem rank_lt {Vs : Finset ℤ} {t : ℤ} (h : t ∈ Vs) : rank Vs t < Vs.card := by
  apply Finset.card_lt_card
  refine ⟨Finset.filter_subset _ _, fun hs => ?_⟩
  have := hs h
  simp at this

theorem rank_pred {Vs : Finset ℤ} {t : ℤ} (h : t ∈ Vs) : rank Vs (t - 1) = rank Vs t + 1 := by
  unfold rank
  have : Vs.filter (fun s => t - 1 < s) = insert t (Vs.filter (fun s => t < s)) := by
    ext s; simp only [Finset.mem_filter, Finset.mem_insert]
    constructor
    · rintro ⟨hs, hl⟩
      by_cases e : s = t
      · left; exact e
      · right; exact ⟨hs, by omega⟩
    · rintro (rfl | ⟨hs, hl⟩)
      · exact ⟨h, by omega⟩
      · exact ⟨hs, by omega⟩
  rw [this, Finset.card_insert_of_notMem (by simp)]

theorem rank_diff {Vs : Finset ℤ} {P Q : ℤ} (hP : P ∈ Vs) (hQ : Q ∈ Vs)
    (h : Q - P = 1 ∨ Q - P = 0 ∨ Q - P = -1) :
    (rank Vs P : ℤ) - rank Vs Q = Q - P := by
  rcases h with h | h | h
  · have : P = Q - 1 := by omega
    subst this; rw [rank_pred hQ]; push_cast; ring
  · have : P = Q := by omega
    subst this; simp
  · have : Q = P - 1 := by omega
    subst this; rw [rank_pred hP]; push_cast; ring
end Rank

section Equiv
variable {a b m : ℕ} {u : Fin m → Fin a} {v : Fin m → Fin b}
variable {A : Fin a → Fin 3 → Bool} {B : Fin b → Fin 3 → Bool}
  {E : Fin m → Fin 3 → Fin 3 → Bool} {z : Fin m → Bool}

def Good (u : Fin m → Fin a) (v : Fin m → Fin b) (A : Fin a → Fin 3 → Bool) (B : Fin b → Fin 3 → Bool)
    (E : Fin m → Fin 3 → Fin 3 → Bool) (z : Fin m → Bool) : Prop :=
  ∃ (f : Fin a → Fin 3) (g : Fin b → Fin 3),
    (∀ x, A x (f x) = true) ∧ (∀ y, B y (g y) = true) ∧
    (∀ e, f (u e) ≠ g (v e) ∧ E e (f (u e)) (g (v e)) = true) ∧
    ∃ (p : Fin a → ℤ) (q : Fin b → ℤ), ∀ e, ind (f (u e)) (g (v e)) - zI (z e) = q (v e) - p (u e)

theorem sol_iff :
    (∃ sol : V a b → Dom (a+b+1), Sol u v A B E z sol) ↔ Good u v A B E z := by
  constructor
  · rintro ⟨sol, hi, hp⟩
    refine ⟨fun x => (sol (.inl x)).1, fun y => (sol (.inr y)).1, fun x => hi (.inl x),
      fun y => hi (.inr y), fun e => ?_, fun x => -((sol (.inl x)).2 : ℤ),
      fun y => -((sol (.inr y)).2 : ℤ), fun e => ?_⟩
    · have h := hp e
      simp only [perm, Bool.and_eq_true, decide_eq_true_eq] at h
      exact ⟨h.2.1, h.1⟩
    · have h := perm_rel (hp e)
      have := h.2
      simp only at this ⊢
      omega
  · rintro ⟨f, g, hA, hB, hE, p, q, hpq⟩
    let Vs : Finset ℤ := Finset.univ.image p ∪ Finset.univ.image q
    have pin : ∀ x, p x ∈ Vs := fun x => Finset.mem_union_left _ (Finset.mem_image_of_mem _ (by simp))
    have qin : ∀ y, q y ∈ Vs := fun y => Finset.mem_union_right _ (Finset.mem_image_of_mem _ (by simp))
    have card : Vs.card ≤ a + b := by
      refine (Finset.card_union_le _ _).trans (Nat.add_le_add ?_ ?_)
      · exact Finset.card_image_le.trans (by simp)
      · exact Finset.card_image_le.trans (by simp)
    let sol : V a b → Dom (a+b+1)
      | .inl x => (f x, ⟨rank Vs (p x), by have := rank_lt (pin x); omega⟩)
      | .inr y => (g y, ⟨rank Vs (q y), by have := rank_lt (qin y); omega⟩)
    refine ⟨sol, fun w => ?_, fun e => ?_⟩
    · cases w with
      | inl x => exact hA x
      | inr y => exact hB y
    · simp only [perm, sol, Bool.and_eq_true, decide_eq_true_eq]
      refine ⟨(hE e).2, (hE e).1, ?_⟩
      simp only
      have hd := hpq e
      have h3 : q (v e) - p (u e) = 1 ∨ q (v e) - p (u e) = 0 ∨ q (v e) - p (u e) = -1 := by
        unfold ind zI at hd; split_ifs at hd <;> omega
      rw [rank_diff (pin _) (qin _) h3, hd]
end Equiv

section Layout
variable {a b m : ℕ}
abbrev Sam (a b m : ℕ) :=
  (Fin a → Fin 3 → Bool) × (Fin b → Fin 3 → Bool) × (Fin m → Fin 3 → Fin 3 → Bool) × (Fin m → Bool)

def lst (s : Sam a b m) : List Bool :=
  let A := s.1
  let B := s.2.1
  let E := s.2.2.1
  let z := s.2.2.2
  let left := (List.ofFn (fun x => List.ofFn (A x))).flatten
  let right := (List.ofFn (fun y => List.ofFn (B y))).flatten
  let edges := (List.ofFn (fun e => (List.ofFn (fun c => List.ofFn (E e c))).flatten)).flatten
  let marks := (List.ofFn (fun e => [!(z e), z e])).flatten
  left ++ right ++ edges ++ marks ++ [false,true]

theorem len_left (A : Fin a → Fin 3 → Bool) :
    ((List.ofFn (fun x => List.ofFn (A x))).flatten).length = a * 3 :=
  flat_length _ (fun _ => by simp)
theorem len_edges (E : Fin m → Fin 3 → Fin 3 → Bool) :
    ((List.ofFn (fun e => (List.ofFn (fun c => List.ofFn (E e c))).flatten)).flatten).length = m * 9 :=
  flat_length _ (fun _ => by rw [flat_length (w := 3) _ (fun _ => by simp)])
theorem len_marks (z : Fin m → Bool) :
    ((List.ofFn (fun e => [!(z e), z e])).flatten).length = m * 2 :=
  flat_length _ (fun _ => by simp)

theorem lst_len (s : Sam a b m) : (lst s).length = 3*(a+b) + 11*m + 2 := by
  simp only [lst, List.length_append, len_left, len_edges, len_marks]
  simp; ring

theorem post (l l' : List Bool) (i : ℕ) : (l ++ l').getD (l.length + i) false = l'.getD i false := by
  rw [List.getD_append_right _ _ _ _ (by omega)]; congr 1; omega

theorem lst_A (s : Sam a b m) (x : Fin a) (c : Fin 3) : (lst s).getD (3*x+c) false = s.1 x c := by
  have h1 : 3*(x:ℕ)+c < a*3 := by omega
  simp only [lst]
  rw [List.getD_append _ _ _ _ (by simp only [List.length_append, len_left, len_edges, len_marks]; omega),
    List.getD_append _ _ _ _ (by simp only [List.length_append, len_left, len_edges]; omega),
    List.getD_append _ _ _ _ (by simp only [List.length_append, len_left]; omega),
    List.getD_append _ _ _ _ (by simp only [len_left]; omega),
    flat_getD _ (fun _ => by simp) _ _ c.isLt]
  fin_cases c <;> simp

theorem lst_B (s : Sam a b m) (y : Fin b) (c : Fin 3) :
    (lst s).getD (a*3 + (3*y+c)) false = s.2.1 y c := by
  have h1 : 3*(y:ℕ)+c < b*3 := by omega
  simp only [lst]
  rw [List.getD_append _ _ _ _ (by simp only [List.length_append, len_left, len_edges, len_marks]; omega),
    List.getD_append _ _ _ _ (by simp only [List.length_append, len_left, len_edges]; omega),
    List.getD_append _ _ _ _ (by simp only [List.length_append, len_left]; omega),
    ← len_left s.1, post, flat_getD _ (fun _ => by simp) _ _ c.isLt]
  fin_cases c <;> simp

theorem lst_E (s : Sam a b m) (e : Fin m) (c d : Fin 3) :
    (lst s).getD (a*3 + b*3 + (9*e + (3*c+d))) false = s.2.2.1 e c d := by
  have h1 : 9*(e:ℕ)+(3*c+d) < m*9 := by omega
  simp only [lst]
  rw [List.getD_append _ _ _ _ (by simp only [List.length_append, len_left, len_edges, len_marks]; omega),
    List.getD_append _ _ _ _ (by simp only [List.length_append, len_left, len_edges]; omega),
    show a*3 + b*3 = ((List.ofFn (fun x => List.ofFn (s.1 x))).flatten ++
      (List.ofFn (fun y => List.ofFn (s.2.1 y))).flatten).length by
        simp only [List.length_append, len_left],
    post, flat_getD _ (fun _ => by rw [flat_length (w := 3) _ (fun _ => by simp)]) _ _ (by omega),
    flat_getD _ (fun _ => by simp) _ _ d.isLt]
  fin_cases d <;> simp

theorem lst_M (s : Sam a b m) (e : Fin m) (j : ℕ) (hj : j < 2) :
    (lst s).getD (a*3 + b*3 + m*9 + (2*e + j)) false = [!(s.2.2.2 e), s.2.2.2 e].getD j false := by
  have h1 : 2*(e:ℕ)+j < m*2 := by omega
  simp only [lst]
  rw [List.getD_append _ _ _ _ (by simp only [List.length_append, len_left, len_edges, len_marks]; omega),
    show a*3 + b*3 + m*9 = ((List.ofFn (fun x => List.ofFn (s.1 x))).flatten ++
      (List.ofFn (fun y => List.ofFn (s.2.1 y))).flatten ++
      (List.ofFn (fun e => (List.ofFn (fun c => List.ofFn (s.2.2.1 e c))).flatten)).flatten).length by
        simp only [List.length_append, len_left, len_edges],
    post, flat_getD _ (fun _ => by simp) _ _ hj]

theorem lst_C (s : Sam a b m) (j : ℕ) :
    (lst s).getD (a*3 + b*3 + m*9 + m*2 + j) false = [false, true].getD j false := by
  simp only [lst]
  rw [show a*3 + b*3 + m*9 + m*2 = ((List.ofFn (fun x => List.ofFn (s.1 x))).flatten ++
      (List.ofFn (fun y => List.ofFn (s.2.1 y))).flatten ++
      (List.ofFn (fun e => (List.ofFn (fun c => List.ofFn (s.2.2.1 e c))).flatten)).flatten ++
      (List.ofFn (fun e => [!(s.2.2.2 e), s.2.2.2 e])).flatten).length by
        simp only [List.length_append, len_left, len_edges, len_marks],
    post]

def xin (s : Sam a b m) : Fin (3*(a+b) + 11*m + 2) → Bool := fun i => (lst s).getD i false

theorem ofFn_xin (s : Sam a b m) : List.ofFn (xin s) = lst s := by
  apply List.ext_getElem
  · simp [lst_len]
  · intro i h1 h2
    rw [List.getElem_ofFn]
    simp only [xin]
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h2]
    rfl

theorem wireOf {f : Col (Sam a b m)} (i : ℕ) (hi : i < 3*(a+b) + 11*m + 2)
    (hf : ∀ s, (lst s).getD i false = f s) :
    f ∈ Set.range (fun j : Fin (3*(a+b) + 11*m + 2) => fun s => xin s j) :=
  ⟨⟨i, hi⟩, funext fun s => hf s⟩
end Layout

section Build
theorem Grow.relax {σ : Type} {n : ℕ} {x : σ → Fin n → Bool} {k : ℕ} {T : Set (Col σ)} {b b' : ℕ}
    {f : Col σ} (g : Grow x k T b f) (h : b ≤ b') : Grow x k T b' f := by
  obtain ⟨U, hU, sU, fU⟩ := g
  exact ⟨U, hU.relax (by omega) le_rfl, sU, fU⟩

theorem roundGate {σ : Type} {n : ℕ} {x : σ → Fin n → Bool} {k : ℕ} {T : Set (Col σ)}
    {ι κ : Type} [Fintype κ] (s : Finset ι) (P Q : ι → κ → Col σ) (H : Col σ)
    (hb : Built x k T) (h1 : (fun _ => true) ∈ T) (h0 : (fun _ => false) ∈ T)
    (hP : ∀ e β, P e β ∈ T) (hQ : ∀ e β, Q e β ∈ T) (hH : H ∈ T) :
    Grow x k T (s.card * (2 * Fintype.card κ) + s.card + 1)
      (fun j => H j && decide (∀ e ∈ s, ∃ β ∈ (Finset.univ : Finset κ), (P e β j && Q e β j) = true)) := by
  classical
  obtain ⟨T1, b1, s1, m1⟩ := batch s
    (fun e => fun j => decide (∃ β ∈ (Finset.univ : Finset κ), conj (P e β) (Q e β) j = true))
    (2 * Fintype.card κ) hb (by
      intro K T' hT' sub e _
      obtain ⟨T2, b2, s2, m2⟩ := batch Finset.univ (fun β => conj (P e β) (Q e β)) 1 hT' (by
        intro K2 T3 hT3 sub3 β _
        exact ⟨_, hT3.andGate (sub3 (sub (hP e β))) (sub3 (sub (hQ e β))),
          Set.subset_insert _ _, Set.mem_insert _ _⟩)
      obtain ⟨T4, b4, s4, m4⟩ := anyFold Finset.univ (fun β => conj (P e β) (Q e β)) b2
        (s2 (sub h0)) m2
      refine ⟨T4, b4.relax (by simp; omega) le_rfl, s2.trans s4, m4⟩)
  obtain ⟨T5, b5, s5, m5⟩ := allFold s _ b1 (s1 h1) m1
  have g := b5.andGate (s5 (s1 hH)) m5
  refine ⟨_, g.relax (by omega) le_rfl, s1.trans (s5.trans (Set.subset_insert _ _)), ?_⟩
  apply Set.mem_insert_iff.mpr; left
  funext j
  simp only [conj]
  congr 1
  apply Bool.eq_iff_iff.mpr
  simp

variable {a b m : ℕ} (u : Fin m → Fin a) (v : Fin m → Fin b)

def permW (e : Fin m) (α β : Dom (a+b+1)) : Col (Sam a b m) := fun s => perm s.2.2.1 s.2.2.2 e α β
def Sfun (t : ℕ) (w : V a b) (α : Dom (a+b+1)) : Col (Sam a b m) :=
  fun s => (step u v s.2.2.1 s.2.2.2)^[t] (init s.1 s.2.1) w α

abbrev S0 (a b m : ℕ) : Set (Col (Sam a b m)) :=
  Set.range (fun j : Fin (3*(a+b) + 11*m + 2) => fun s => xin s j)

theorem one_in : (fun _ => true) ∈ S0 a b m :=
  wireOf (a*3+b*3+m*9+m*2+1) (by omega) (fun s => by rw [lst_C s 1]; rfl)
theorem zero_in : (fun _ => false) ∈ S0 a b m :=
  wireOf (a*3+b*3+m*9+m*2+0) (by omega) (fun s => by rw [lst_C s 0]; rfl)
theorem E_in (e : Fin m) (c d : Fin 3) : (fun s : Sam a b m => s.2.2.1 e c d) ∈ S0 a b m :=
  wireOf (a*3 + b*3 + (9*e + (3*c+d))) (by omega) (fun s => lst_E s e c d)
theorem z_in (e : Fin m) : (fun s : Sam a b m => s.2.2.2 e) ∈ S0 a b m :=
  wireOf (a*3 + b*3 + m*9 + (2*e + 1)) (by omega) (fun s => by rw [lst_M s e 1 (by omega)]; rfl)
theorem nz_in (e : Fin m) : (fun s : Sam a b m => !s.2.2.2 e) ∈ S0 a b m :=
  wireOf (a*3 + b*3 + m*9 + (2*e + 0)) (by omega) (fun s => by rw [lst_M s e 0 (by omega)]; rfl)
theorem init_in (w : V a b) (α : Dom (a+b+1)) : Sfun u v 0 w α ∈ S0 a b m := by
  cases w with
  | inl x => exact wireOf (3*x + α.1) (by omega) (fun s => by rw [lst_A]; rfl)
  | inr y => exact wireOf (a*3 + (3*y + α.1)) (by omega) (fun s => by rw [lst_B]; rfl)

theorem rel_excl {K : ℕ} {α β : Dom K} (h : rel false α β) : ¬ rel true α β := by
  intro h'; have := h.2; have := h'.2; simp [zI] at *; omega

theorem perms_built :
    ∃ T, Built (xin (a:=a) (b:=b) (m:=m)) (0 + (Finset.univ : Finset (Fin m × Dom (a+b+1) × Dom (a+b+1))).card * 1) T ∧
      S0 a b m ⊆ T ∧ ∀ p ∈ (Finset.univ : Finset (Fin m × Dom (a+b+1) × Dom (a+b+1))),
        permW p.1 p.2.1 p.2.2 ∈ T := by
  refine batch _ _ 1 start ?_
  rintro K T hT sub ⟨e, α, β⟩ -
  by_cases r0 : rel false α β
  · refine ⟨_, hT.andGate (sub (E_in e α.1 β.1)) (sub (nz_in e)), Set.subset_insert _ _, ?_⟩
    apply Set.mem_insert_iff.mpr; left
    funext s
    simp only [permW, perm, conj]
    cases s.2.2.2 e <;> simp [r0, rel_excl r0]
  by_cases r1 : rel true α β
  · refine ⟨_, hT.andGate (sub (E_in e α.1 β.1)) (sub (z_in e)), Set.subset_insert _ _, ?_⟩
    apply Set.mem_insert_iff.mpr; left
    funext s
    simp only [permW, perm, conj]
    cases s.2.2.2 e <;> simp [r0, r1]
  · refine ⟨T, hT.relax (by omega) le_rfl, le_rfl, ?_⟩
    have : permW (a:=a) (b:=b) e α β = fun _ => false := by
      funext s; simp only [permW, perm]; cases s.2.2.2 e <;> simp [r0, r1]
    rw [this]; exact sub zero_in

def R (a b m : ℕ) : ℕ := m * (2 * (3*(a+b+1))) + m + 1

theorem round (t : ℕ) {k : ℕ} {T : Set (Col (Sam a b m))} (H : Built xin k T)
    (h1 : (fun _ => true) ∈ T) (h0 : (fun _ => false) ∈ T)
    (hp : ∀ e α β, permW e α β ∈ T) (hs : ∀ w α, Sfun u v t w α ∈ T) :
    ∃ T', Built xin (k + (Finset.univ : Finset (V a b × Dom (a+b+1))).card * R a b m) T' ∧ T ⊆ T' ∧
      ∀ p ∈ (Finset.univ : Finset (V a b × Dom (a+b+1))), Sfun u v (t+1) p.1 p.2 ∈ T' := by
  refine batch _ _ _ H ?_
  rintro K T' hT' sub ⟨w, α⟩ -
  have cardD : Fintype.card (Dom (a+b+1)) = 3*(a+b+1) := by simp
  cases w with
  | inl x =>
    have g := roundGate (Finset.univ.filter (fun e => u e = x)) (fun e β => permW e α β)
      (fun e β => Sfun u v t (.inr (v e)) β) (Sfun u v t (.inl x) α) hT' (sub h1) (sub h0)
      (fun _ _ => sub (hp _ _ _)) (fun _ _ => sub (hs _ _)) (sub (hs _ _))
    have cf : (Finset.univ.filter (fun e => u e = x)).card ≤ m := by
      simpa using Finset.card_filter_le (Finset.univ : Finset (Fin m)) _
    have g' := g.relax (b' := R a b m) (by rw [cardD]; unfold R; gcongr)
    convert g' using 1
    funext s
    simp only [Sfun, Function.iterate_succ_apply', step, permW]
    congr 1
    exact Bool.eq_iff_iff.mpr (by simp)
  | inr y =>
    have g := roundGate (Finset.univ.filter (fun e => v e = y)) (fun e β => permW e β α)
      (fun e β => Sfun u v t (.inl (u e)) β) (Sfun u v t (.inr y) α) hT' (sub h1) (sub h0)
      (fun _ _ => sub (hp _ _ _)) (fun _ _ => sub (hs _ _)) (sub (hs _ _))
    have cf : (Finset.univ.filter (fun e => v e = y)).card ≤ m := by
      simpa using Finset.card_filter_le (Finset.univ : Finset (Fin m)) _
    have g' := g.relax (b' := R a b m) (by rw [cardD]; unfold R; gcongr)
    convert g' using 1
    funext s
    simp only [Sfun, Function.iterate_succ_apply', step, permW]
    congr 1
    exact Bool.eq_iff_iff.mpr (by simp)

end Build

section Final
variable {a b m : ℕ} (u : Fin m → Fin a) (v : Fin m → Fin b)

theorem rounds (t : ℕ) {k : ℕ} {T : Set (Col (Sam a b m))} (H : Built xin k T)
    (h1 : (fun _ => true) ∈ T) (h0 : (fun _ => false) ∈ T)
    (hp : ∀ e α β, permW e α β ∈ T) (hs : ∀ w α, Sfun u v 0 w α ∈ T) :
    ∃ T', Built xin (k + t * ((Finset.univ : Finset (V a b × Dom (a+b+1))).card * R a b m)) T' ∧
      T ⊆ T' ∧ ∀ w α, Sfun u v t w α ∈ T' := by
  induction t with
  | zero => exact ⟨T, by simpa using H, le_rfl, hs⟩
  | succ t ih =>
    obtain ⟨T1, b1, s1, m1⟩ := ih
    obtain ⟨T2, b2, s2, m2⟩ := round u v t b1 (s1 h1) (s1 h0) (fun e α β => s1 (hp e α β)) m1
    refine ⟨T2, b2.relax (by rw [Nat.succ_mul]; omega) le_rfl, s1.trans s2,
      fun w α => m2 (w, α) (Finset.mem_univ _)⟩

def outF (t : ℕ) : Col (Sam a b m) := fun s =>
  decide (∀ w ∈ (Finset.univ : Finset (V a b)),
    decide (∃ α ∈ (Finset.univ : Finset (Dom (a+b+1))), Sfun u v t w α s = true) = true)

theorem outF_iff (s : Sam a b m) :
    outF u v (Fintype.card (V a b × Dom (a+b+1)) + 1) s = true ↔
      Good u v s.1 s.2.1 s.2.2.1 s.2.2.2 := by
  rw [← sol_iff]
  have h := decides (u := u) (v := v) (E := s.2.2.1) (z := s.2.2.2) (A := s.1) (B := s.2.1)
    (K := a+b+1)
  simp only at h
  rw [← h]
  simp [outF, Sfun]

theorem built_all :
    ∃ T, Built xin (0 + (Finset.univ : Finset (Fin m × Dom (a+b+1) × Dom (a+b+1))).card * 1 +
      (Fintype.card (V a b × Dom (a+b+1)) + 1) *
        ((Finset.univ : Finset (V a b × Dom (a+b+1))).card * R a b m) +
      (Finset.univ : Finset (V a b)).card * (Finset.univ : Finset (Dom (a+b+1))).card +
      (Finset.univ : Finset (V a b)).card) T ∧
      outF u v (Fintype.card (V a b × Dom (a+b+1)) + 1) ∈ T := by
  obtain ⟨T1, b1, s1, m1⟩ := perms_built (a := a) (b := b) (m := m)
  obtain ⟨T2, b2, s2, m2⟩ := rounds u v (Fintype.card (V a b × Dom (a+b+1)) + 1) b1
    (s1 one_in) (s1 zero_in) (fun e α β => m1 (e, α, β) (Finset.mem_univ _))
    (fun w α => s1 (init_in u v w α))
  obtain ⟨T3, b3, s3, m3⟩ := batch (Finset.univ : Finset (V a b))
    (fun w => fun s => decide (∃ α ∈ (Finset.univ : Finset (Dom (a+b+1))),
      Sfun u v (Fintype.card (V a b × Dom (a+b+1)) + 1) w α s = true))
    (Finset.univ : Finset (Dom (a+b+1))).card b2 (by
      intro K T hT sub w _
      exact anyFold _ _ hT (sub (s2 (s1 zero_in))) (fun α _ => sub (m2 w α)))
  obtain ⟨T4, b4, s4, m4⟩ := allFold (Finset.univ : Finset (V a b)) _ b3
    (s3 (s2 (s1 one_in))) m3
  refine ⟨T4, b4, ?_⟩
  convert m4 using 1
  funext s
  exact Bool.eq_iff_iff.mpr (by simp [outF])

theorem size_ok :
    0 + (Finset.univ : Finset (Fin m × Dom (a+b+1) × Dom (a+b+1))).card * 1 +
      (Fintype.card (V a b × Dom (a+b+1)) + 1) *
        ((Finset.univ : Finset (V a b × Dom (a+b+1))).card * R a b m) +
      (Finset.univ : Finset (V a b)).card * (Finset.univ : Finset (Dom (a+b+1))).card +
      (Finset.univ : Finset (V a b)).card ≤ (32*(a+b+m+1))^8 := by
  simp only [Finset.card_univ, Fintype.card_prod, Fintype.card_sum, Fintype.card_fin, R]
  set N := a+b+m+1 with hN
  have hab : a + b ≤ N := by omega
  have hm : m ≤ N := by omega
  have hD : a + b + 1 ≤ N := by omega
  have N1 : 1 ≤ N := by omega
  calc 0 + m * (3 * (a + b + 1) * (3 * (a + b + 1))) * 1 +
        ((a + b) * (3 * (a + b + 1)) + 1) *
          ((a + b) * (3 * (a + b + 1)) * (m * (2 * (3 * (a + b + 1))) + m + 1)) +
        (a + b) * (3 * (a + b + 1)) + (a + b)
      ≤ 0 + N * (3 * N * (3 * N)) * 1 + (N * (3 * N) + 1) * (N * (3 * N) * (N * (2 * (3 * N)) + N + 1)) +
        N * (3 * N) + N := by gcongr
    _ ≤ (32 * N)^8 := by
      have p2 : N ≤ N^2 := by nlinarith
      have p3 : N^2 ≤ N^3 := by nlinarith
      have p4 : N^3 ≤ N^4 := by nlinarith
      have p5 : N^4 ≤ N^5 := by nlinarith
      have p6 : N^5 ≤ N^6 := by nlinarith
      have p7 : N^6 ≤ N^7 := by nlinarith
      have p8 : N^7 ≤ N^8 := by nlinarith
      ring_nf
      omega

theorem main : ∃ (gs : List Gate) (p : ℕ), Monotone2 ⟨gs, 0⟩ ∧
    ReadsBack (3*(a+b) + 11*m + 2) ⟨gs, 0⟩ ∧ p < 3*(a+b) + 11*m + 2 + gs.length ∧
    gs.length ≤ (32*(a+b+m+1))^8 ∧
    ∀ s : Sam a b m, (((Circuit.mk gs 0).wires (lst s)).getD p false = true ↔
      Good u v s.1 s.2.1 s.2.2.1 s.2.2.2) := by
  obtain ⟨T, hT, mem⟩ := built_all u v
  obtain ⟨gs, mono, back, len, sig⟩ := hT
  obtain ⟨p, hp, hv⟩ := sig _ mem
  refine ⟨gs, p, mono, back, hp, len.trans size_ok, fun s => ?_⟩
  have := congrFun hv s
  simp only [val, raw, ofFn_xin] at this
  rw [this, outF_iff]

end Final
end PEqualNP.Outside.L_lib_2238

theorem PEqualNP.Outside.L_lib_2238 :
letI : ∀ P : Prop, Decidable P := Classical.propDecidable
∀ a b m : Nat, ∀ (u : Fin m → Fin a) (v : Fin m → Fin b),
  let inputs := 3*(a+b) + 11*m + 2
  ∃ T : PEqualNP.CircuitLowerBounds.Circuit,
    PEqualNP.MetaComplexity.Monotone2 T ∧ PEqualNP.MetaComplexity.NestedCover.ReadsBack inputs T ∧
    T.output < inputs+T.size ∧ T.size ≤ (32*(a+b+m+1))^8 ∧
    ∀ (A : Fin a → Fin 3 → Bool) (B : Fin b → Fin 3 → Bool)
      (E : Fin m → Fin 3 → Fin 3 → Bool) (z : Fin m → Bool),
      let left := (List.ofFn (fun x => List.ofFn (A x))).flatten
      let right := (List.ofFn (fun y => List.ofFn (B y))).flatten
      let edges := (List.ofFn (fun e => (List.ofFn (fun c => List.ofFn (E e c))).flatten)).flatten
      let marks := (List.ofFn (fun e => [!(z e), z e])).flatten
      ((T.wires (left ++ right ++ edges ++ marks ++ [false,true])).getD T.output false = true ↔
       ∃ (f : Fin a → Fin 3) (g : Fin b → Fin 3),
         (∀ x, A x (f x) = true) ∧ (∀ y, B y (g y) = true) ∧
         (∀ e, f (u e) ≠ g (v e) ∧ E e (f (u e)) (g (v e)) = true) ∧
         ∃ (p : Fin a → Int) (q : Fin b → Int), ∀ e,
           (if f (u e) = 0 ∧ g (v e) = 2 then (1 : Int) else 0) -
           (if z e then 1 else 0) = q (v e) - p (u e)) := by
  intro a b m u v inputs
  obtain ⟨gs, p, mono, back, hp, hlen, hcorr⟩ := PEqualNP.Outside.L_lib_2238.main u v
  refine ⟨⟨gs, p⟩, mono, back, hp, hlen, ?_⟩
  intro A B E z left right edges marks
  have h := hcorr (A, B, E, z)
  change ((PEqualNP.CircuitLowerBounds.Circuit.mk gs 0).wires
    (PEqualNP.Outside.L_lib_2238.lst (A, B, E, z))).getD p false = true ↔ _
  rw [h]
  simp only [PEqualNP.Outside.L_lib_2238.Good, PEqualNP.Outside.L_lib_2238.ind,
    PEqualNP.Outside.L_lib_2238.zI]
  constructor
  · rintro ⟨f, g, h1, h2, h3, p, q, h4⟩
    refine ⟨f, g, h1, h2, h3, p, q, fun e => ?_⟩
    have := h4 e
    split_ifs at this ⊢ <;> simp_all
  · rintro ⟨f, g, h1, h2, h3, p, q, h4⟩
    refine ⟨f, g, h1, h2, h3, p, q, fun e => ?_⟩
    have := h4 e
    split_ifs at this ⊢ <;> simp_all
