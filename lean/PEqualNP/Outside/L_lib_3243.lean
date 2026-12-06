import Mathlib
import PEqualNP.Defs

open Classical

namespace PEqualNP.Outside.L_lib_3243

section Trees
variable {L : Type}

noncomputable def Parents {d : Nat} (leaf : Fin d → Option L) (l r : Fin d → Fin d) (v : Fin d) :
    Finset (Fin d) :=
  Finset.univ.filter (fun z => leaf z = none ∧ (l z = v ∨ r z = v))

theorem mem_parents {d : Nat} {leaf : Fin d → Option L} {l r : Fin d → Fin d} {v z : Fin d} :
    z ∈ Parents leaf l r v ↔ leaf z = none ∧ (l z = v ∨ r z = v) := by
  simp [Parents]

def Ordered {d : Nat} (leaf : Fin d → Option L) (l r : Fin d → Fin d) : Prop :=
  ∀ v, leaf v = none → l v < v ∧ r v < v ∧ l v ≠ r v

def ParentRule {d : Nat} (root : Fin d) (leaf : Fin d → Option L) (l r : Fin d → Fin d) : Prop :=
  ∀ v, (Parents leaf l r v).card = (if v = root then 0 else 1)

def Leaves {d : Nat} (leaf : Fin d → Option L) : Prop := ∀ e : L, ∃! v, leaf v = some e

theorem up_to_root {d : Nat} {root : Fin d} {leaf : Fin d → Option L} {l r : Fin d → Fin d}
    (ord : Ordered leaf l r) (par : ParentRule root leaf l r) (P : Fin d → Prop) (h : P root)
    (step : ∀ v z, z ∈ Parents leaf l r v → P z → P v) : ∀ v, P v := by
  have key : ∀ j (v : Fin d), d - v.val = j → P v := by
    intro j
    induction j using Nat.strong_induction_on with
    | _ j ih =>
      intro v hv
      by_cases e : v = root
      · exact e ▸ h
      have c : (Parents leaf l r v).card = 1 := by simpa [e] using par v
      obtain ⟨z, hz⟩ := Finset.card_pos.mp (by omega : 0 < (Parents leaf l r v).card)
      have m := mem_parents.mp hz
      have o := ord z m.1
      have lt : v.val < z.val := by
        rcases m.2 with q | q
        · exact q ▸ o.1
        · exact q ▸ o.2.1
      exact step v z hz (ih (d - z.val) (by have := z.isLt; omega) z rfl)
  exact fun v => key _ v rfl

def Run {d : Nat} {S : Type} (root : Fin d) (leaf : Fin d → Option L) (l r : Fin d → Fin d)
    (read : Fin d → Bool → S → Prop) (join : Fin d → S → S → S → Prop)
    (accept : S → Prop) (x : L → Bool) (lab : Fin d → S) : Prop :=
  accept (lab root) ∧ ∀ v, (∀ e, leaf v = some e → read v (x e) (lab v)) ∧
    (leaf v = none → join v (lab (l v)) (lab (r v)) (lab v))

def cRead {d w : Nat} {S : Type} (code : S ↪ Fin w) (read : Fin d → Bool → S → Prop) :
    Fin d → Bool → Fin w → Prop :=
  fun v b i => ∃ s, code s = i ∧ read v b s

def cJoin {d w : Nat} {S : Type} (code : S ↪ Fin w) (join : Fin d → S → S → S → Prop) :
    Fin d → Fin w → Fin w → Fin w → Prop :=
  fun v i j z => ∃ s1 s2 s3, code s1 = i ∧ code s2 = j ∧ code s3 = z ∧ join v s1 s2 s3

def cAcc {w : Nat} {S : Type} (code : S ↪ Fin w) (accept : S → Prop) : Fin w → Prop :=
  fun i => ∃ s, code s = i ∧ accept s

theorem transfer {d w : Nat} {S : Type} (code : S ↪ Fin w) (root : Fin d)
    (leaf : Fin d → Option L) (l r : Fin d → Fin d)
    (read : Fin d → Bool → S → Prop) (join : Fin d → S → S → S → Prop)
    (accept : S → Prop) (x : L → Bool) :
    Nat.card {lab : Fin d → Fin w // Run root leaf l r (cRead code read) (cJoin code join)
        (cAcc code accept) x lab} =
      Nat.card {lab : Fin d → S // Run root leaf l r read join accept x lab} := by
  symm
  let f : {lab : Fin d → S // Run root leaf l r read join accept x lab} →
      {lab : Fin d → Fin w // Run root leaf l r (cRead code read) (cJoin code join)
        (cAcc code accept) x lab} := fun lab =>
    ⟨fun v => code (lab.val v), ⟨⟨_, rfl, lab.property.1⟩, fun v =>
      ⟨fun e he => ⟨_, rfl, (lab.property.2 v).1 e he⟩,
       fun hv => ⟨_, _, _, rfl, rfl, rfl, (lab.property.2 v).2 hv⟩⟩⟩⟩
  apply Nat.card_congr
  apply Equiv.ofBijective f
  constructor
  · intro a b e
    apply Subtype.ext
    funext v
    exact code.injective (congrFun (congrArg Subtype.val e) v)
  · intro lab
    have inr : ∀ v, ∃ s, code s = lab.val v := by
      intro v
      cases hv : leaf v with
      | none =>
        obtain ⟨_, _, s, _, _, h3, _⟩ := (lab.property.2 v).2 hv
        exact ⟨s, h3⟩
      | some e =>
        obtain ⟨s, h, _⟩ := (lab.property.2 v).1 e hv
        exact ⟨s, h⟩
    let g : Fin d → S := fun v => Classical.choose (inr v)
    have hg : ∀ v, code (g v) = lab.val v := fun v => Classical.choose_spec (inr v)
    have back : ∀ v s, code s = lab.val v → s = g v := fun v s h => code.injective (h.trans (hg v).symm)
    refine ⟨⟨g, ?_, fun v => ⟨?_, ?_⟩⟩, ?_⟩
    · obtain ⟨s, h, a⟩ := lab.property.1
      exact back _ s h ▸ a
    · intro e he
      obtain ⟨s, h, a⟩ := (lab.property.2 v).1 e he
      exact back _ s h ▸ a
    · intro hv
      obtain ⟨s1, s2, s3, h1, h2, h3, a⟩ := (lab.property.2 v).2 hv
      rw [← back _ s1 h1, ← back _ s2 h2, ← back _ s3 h3]
      exact a
    · apply Subtype.ext
      funext v
      exact hg v

end Trees

section Reach
variable {n : Nat}

abbrev Arc (n : Nat) := {e : Fin n × Fin n // e.1 ≠ e.2}

def Adj (x : Arc n → Bool) (i j : Fin n) : Prop := ∃ e : Arc n, e.val = (i, j) ∧ x e = false

def Tgt (a b c : Fin n) (x : Arc n → Bool) : Prop :=
  (¬ Relation.ReflTransGen (Adj x) a b) ∨ (¬ Relation.ReflTransGen (Adj x) a c)

noncomputable def lev (x : Arc n → Bool) (a : Fin n) : Nat → Finset (Fin n)
  | 0 => {a}
  | m+1 => lev x a m ∪ Finset.univ.filter (fun j => ∃ i ∈ lev x a m, Adj x i j)

theorem lev_succ (x : Arc n → Bool) (a : Fin n) (m : Nat) (u : Fin n) :
    u ∈ lev x a (m+1) ↔ u ∈ lev x a m ∨ ∃ i ∈ lev x a m, Adj x i u := by
  simp [lev]

theorem lev_zero (x : Arc n → Bool) (a : Fin n) (u : Fin n) : u ∈ lev x a 0 ↔ u = a := by
  simp [lev]

theorem lev_mono (x : Arc n → Bool) (a : Fin n) {m m' : Nat} (h : m ≤ m') :
    lev x a m ⊆ lev x a m' := by
  induction h with
  | refl => exact le_rfl
  | step _ ih => exact fun u hu => (lev_succ x a _ u).mpr (Or.inl (ih hu))

theorem lev_reach (x : Arc n → Bool) (a u : Fin n) :
    Relation.ReflTransGen (Adj x) a u ↔ ∃ m, u ∈ lev x a m := by
  constructor
  · intro h
    induction h with
    | refl => exact ⟨0, (lev_zero x a a).mpr rfl⟩
    | tail _ hij ih =>
      obtain ⟨m, hm⟩ := ih
      exact ⟨m+1, (lev_succ x a m _).mpr (Or.inr ⟨_, hm, hij⟩)⟩
  · rintro ⟨m, hm⟩
    induction m generalizing u with
    | zero => rw [(lev_zero x a u).mp hm]
    | succ m ih =>
      rcases (lev_succ x a m u).mp hm with h | ⟨i, hi, hiu⟩
      · exact ih u h
      · exact (ih i hi).tail hiu

theorem lev_stable (x : Arc n → Bool) (a : Fin n) (m : Nat) (h : lev x a (m+1) = lev x a m) :
    ∀ j, lev x a (m+j) = lev x a m := by
  intro j
  induction j with
  | zero => rfl
  | succ j ih =>
    have e : lev x a (m + (j+1)) = lev x a (m + j + 1) := rfl
    rw [e]
    simp only [lev] at h ⊢
    rw [ih]
    exact h

theorem lev_growth (x : Arc n → Bool) (a : Fin n) :
    ∀ m, (∀ m' < m, lev x a (m'+1) ≠ lev x a m') → m + 1 ≤ (lev x a m).card := by
  intro m
  induction m with
  | zero => intro _; simp [lev]
  | succ m ih =>
    intro h
    have h1 := ih (fun m' hm' => h m' (by omega))
    have ss : lev x a m ⊂ lev x a (m+1) :=
      Finset.ssubset_iff_subset_ne.mpr ⟨lev_mono x a (Nat.le_succ m), fun e => h m (by omega) e.symm⟩
    have := Finset.card_lt_card ss
    omega

theorem lev_bound (x : Arc n → Bool) (a : Fin n) (u : Fin n) (m : Nat) (h : u ∈ lev x a m) :
    u ∈ lev x a (n-1) := by
  have ex : ∃ m' < n, lev x a (m'+1) = lev x a m' := by
    by_contra hc
    push Not at hc
    have g := lev_growth x a n (fun m' hm' => hc m' hm')
    have c := Finset.card_le_univ (lev x a n)
    simp at c
    omega
  obtain ⟨m', hm', st⟩ := ex
  have h1 : u ∈ lev x a (m' + m) := lev_mono x a (by omega) h
  rw [lev_stable x a m' st m] at h1
  exact lev_mono x a (by omega) h1

def eRead {d : Nat} (leaf : Fin d → Option (Arc n)) : Fin d → Bool → Finset (Fin n) → Prop :=
  fun v β S => ∀ e, leaf v = some e → β = false → e.val.1 ∈ S → e.val.2 ∈ S

def eJoin {d : Nat} : Fin d → Finset (Fin n) → Finset (Fin n) → Finset (Fin n) → Prop :=
  fun _ S1 S2 S3 => S1 = S3 ∧ S2 = S3

def eAcc (a b c : Fin n) : Finset (Fin n) → Prop := fun S => a ∈ S ∧ (b ∉ S ∨ c ∉ S)

theorem exist_runs (a b c : Fin n) {d : Nat} {root : Fin d} {leaf : Fin d → Option (Arc n)}
    {l r : Fin d → Fin d} (ord : Ordered leaf l r) (par : ParentRule root leaf l r)
    (lv : Leaves leaf) (x : Arc n → Bool) :
    0 < Nat.card {lab : Fin d → Finset (Fin n) //
      Run root leaf l r (eRead leaf) eJoin (eAcc a b c) x lab} ↔ Tgt a b c x := by
  constructor
  · intro h
    obtain ⟨lab⟩ := (Nat.card_pos_iff.mp h).1
    have const : ∀ v, lab.val v = lab.val root := up_to_root ord par _ rfl (by
      intro v z hz hzv
      obtain ⟨hn, hlr⟩ := mem_parents.mp hz
      have j := (lab.property.2 z).2 hn
      rcases hlr with e | e
      · rw [← e]; exact j.1.trans hzv
      · rw [← e]; exact j.2.trans hzv)
    have closed : ∀ i j, Adj x i j → i ∈ lab.val root → j ∈ lab.val root := by
      rintro i j ⟨e, he, hx⟩ hi
      obtain ⟨z, hz, _⟩ := lv e
      have rd := (lab.property.2 z).1 e hz
      rw [const z] at rd
      have := rd e hz hx (by rw [he]; exact hi)
      rwa [he] at this
    have reach : ∀ u, Relation.ReflTransGen (Adj x) a u → u ∈ lab.val root := by
      intro u hu
      induction hu with
      | refl => exact lab.property.1.1
      | tail _ hij ih => exact closed _ _ hij ih
    rcases lab.property.1.2 with hb | hc
    · exact Or.inl (fun hr => hb (reach _ hr))
    · exact Or.inr (fun hr => hc (reach _ hr))
  · intro h
    let S : Finset (Fin n) := Finset.univ.filter (fun u => Relation.ReflTransGen (Adj x) a u)
    have run : Run root leaf l r (eRead leaf) eJoin (eAcc a b c) x (fun _ => S) := by
      refine ⟨⟨by simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]; exact .refl, ?_⟩, fun v => ⟨?_, fun _ => ⟨rfl, rfl⟩⟩⟩
      · rcases h with hb | hc
        · exact Or.inl (by simpa [S] using hb)
        · exact Or.inr (by simpa [S] using hc)
      · intro e he e' he' hx h1
        cases Option.some.inj (he.symm.trans he')
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at h1 ⊢
        exact h1.tail ⟨e, rfl, hx⟩
    have : Finite {lab : Fin d → Finset (Fin n) //
      Run root leaf l r (eRead leaf) eJoin (eAcc a b c) x lab} := Subtype.finite
    exact Nat.card_pos_iff.mpr ⟨⟨⟨_, run⟩⟩, inferInstance⟩

end Reach

section Unique
variable {n : Nat}

abbrev USt (n : Nat) := Fin n → Option (Fin n × Bool)

def Dv (σ : USt n) : Fin n → Option (Fin n) := fun u => (σ u).map Prod.fst

def Fl (σ : USt n) : Fin n → Bool := fun u => Option.elim (σ u) false Prod.snd

theorem ust_ext {σ τ : USt n} (hD : Dv σ = Dv τ) (hF : Fl σ = Fl τ) : σ = τ := by
  funext u
  have h1 := congrFun hD u
  have h2 := congrFun hF u
  simp only [Dv, Fl] at h1 h2
  rcases hs : σ u with _ | ⟨p1, p2⟩ <;> rcases ht : τ u with _ | ⟨q1, q2⟩ <;>
    simp_all

def Cert (D : Fin n → Option (Fin n)) (i j : Fin n) : Prop :=
  ∃ di dj, D i = some di ∧ D j = some dj ∧ dj.val = di.val + 1

def LeafOK (e : Arc n) (β : Bool) (σ : USt n) : Prop :=
  (β = false → ∀ di, Dv σ e.val.1 = some di → ∃ dj, Dv σ e.val.2 = some dj ∧ dj.val ≤ di.val + 1) ∧
  ∀ u, (Fl σ u = true ↔ (β = false ∧ u = e.val.2 ∧ Cert (Dv σ) e.val.1 e.val.2))

def uRead {d : Nat} (leaf : Fin d → Option (Arc n)) : Fin d → Bool → USt n → Prop :=
  fun v β σ => ∀ e, leaf v = some e → LeafOK e β σ

def uJoin {d : Nat} : Fin d → USt n → USt n → USt n → Prop :=
  fun _ σ1 σ2 σ3 => Dv σ1 = Dv σ3 ∧ Dv σ2 = Dv σ3 ∧
    ∀ u, (Fl σ3 u = true ↔ (Fl σ1 u = true ∨ Fl σ2 u = true))

def uAcc (a b c : Fin n) : USt n → Prop := fun σ =>
  (∃ d0, Dv σ a = some d0 ∧ d0.val = 0) ∧ (∀ u, u ≠ a → Dv σ u ≠ none → Fl σ u = true) ∧
    (Dv σ b = none ∨ Dv σ c = none)

abbrev URun (a b c : Fin n) {d : Nat} (root : Fin d) (leaf : Fin d → Option (Arc n))
    (l r : Fin d → Fin d) (x : Arc n → Bool) (lab : Fin d → USt n) : Prop :=
  Run root leaf l r (uRead leaf) uJoin (uAcc a b c) x lab

theorem run_D (a b c : Fin n) {d : Nat} {root : Fin d} {leaf : Fin d → Option (Arc n)}
    {l r : Fin d → Fin d} (ord : Ordered leaf l r) (par : ParentRule root leaf l r)
    {x : Arc n → Bool} {lab : Fin d → USt n} (h : URun a b c root leaf l r x lab) :
    ∀ v, Dv (lab v) = Dv (lab root) := up_to_root ord par _ rfl (by
  intro v z hz hzv
  obtain ⟨hn, hlr⟩ := mem_parents.mp hz
  have j := (h.2 z).2 hn
  rcases hlr with e | e
  · rw [← e]; exact j.1.trans hzv
  · rw [← e]; exact j.2.1.trans hzv)

theorem run_closed (a b c : Fin n) {d : Nat} {root : Fin d} {leaf : Fin d → Option (Arc n)}
    {l r : Fin d → Fin d} (ord : Ordered leaf l r) (par : ParentRule root leaf l r)
    (lv : Leaves leaf) {x : Arc n → Bool} {lab : Fin d → USt n}
    (h : URun a b c root leaf l r x lab) (i j : Fin n) (hij : Adj x i j) (di : Fin n)
    (hi : Dv (lab root) i = some di) :
    ∃ dj, Dv (lab root) j = some dj ∧ dj.val ≤ di.val + 1 := by
  obtain ⟨e, he, hx⟩ := hij
  obtain ⟨z, hz, _⟩ := lv e
  have rd := ((h.2 z).1 e hz e hz).1 hx di (by rw [run_D a b c ord par h z, he]; exact hi)
  rw [run_D a b c ord par h z, he] at rd
  exact rd

theorem run_flag (a b c : Fin n) {d : Nat} {root : Fin d} {leaf : Fin d → Option (Arc n)}
    {l r : Fin d → Fin d} (ord : Ordered leaf l r) (par : ParentRule root leaf l r)
    {x : Arc n → Bool} {lab : Fin d → USt n}
    (h : URun a b c root leaf l r x lab) :
    ∀ v u, Fl (lab v) u = true → ∃ i, Adj x i u ∧ Cert (Dv (lab root)) i u := by
  have key : ∀ j (v : Fin d), v.val = j → ∀ u, Fl (lab v) u = true →
      ∃ i, Adj x i u ∧ Cert (Dv (lab root)) i u := by
    intro j
    induction j using Nat.strong_induction_on with
    | _ j ih =>
      intro v hv u hu
      cases hl : leaf v with
      | some e =>
        obtain ⟨hx, hu', hc⟩ := (((h.2 v).1 e hl e hl).2 u).mp hu
        subst hu'
        refine ⟨e.val.1, ⟨e, rfl, hx⟩, ?_⟩
        rwa [← run_D a b c ord par h v]
      | none =>
        have jn := (h.2 v).2 hl
        rcases (jn.2.2 u).mp hu with q | q
        · exact ih _ (hv ▸ (ord v hl).1) _ rfl u q
        · exact ih _ (hv ▸ (ord v hl).2.1) _ rfl u q
  exact fun v => key _ v rfl

theorem run_lev (a b c : Fin n) {d : Nat} {root : Fin d} {leaf : Fin d → Option (Arc n)}
    {l r : Fin d → Fin d} (ord : Ordered leaf l r) (par : ParentRule root leaf l r)
    {x : Arc n → Bool} {lab : Fin d → USt n}
    (h : URun a b c root leaf l r x lab) :
    ∀ u dd, Dv (lab root) u = some dd → u ∈ lev x a dd.val := by
  have key : ∀ j u (dd : Fin n), dd.val = j → Dv (lab root) u = some dd → u ∈ lev x a j := by
    intro j
    induction j using Nat.strong_induction_on with
    | _ j ih =>
      intro u dd hj hu
      by_cases ua : u = a
      · exact lev_mono x a (Nat.zero_le j) ((lev_zero x a u).mpr ua)
      · have f := h.1.2.1 u ua (by rw [hu]; simp)
        obtain ⟨i, hiu, di, dj, hi, hj', hv⟩ := run_flag a b c ord par h root u f
        rw [hu] at hj'
        cases Option.some.inj hj'
        have m := ih di.val (by omega) i di rfl hi
        have : j = di.val + 1 := by omega
        rw [this]
        exact (lev_succ x a _ u).mpr (Or.inr ⟨i, m, hiu⟩)
  exact fun u dd hu => key _ u dd rfl hu

theorem run_lev2 (a b c : Fin n) {d : Nat} {root : Fin d} {leaf : Fin d → Option (Arc n)}
    {l r : Fin d → Fin d} (ord : Ordered leaf l r) (par : ParentRule root leaf l r)
    (lv : Leaves leaf) {x : Arc n → Bool} {lab : Fin d → USt n}
    (h : URun a b c root leaf l r x lab) :
    ∀ m u, u ∈ lev x a m → ∃ dd, Dv (lab root) u = some dd ∧ dd.val ≤ m := by
  intro m
  induction m with
  | zero =>
    intro u hu
    rw [(lev_zero x a u).mp hu]
    obtain ⟨d0, h0, h0'⟩ := h.1.1
    exact ⟨d0, h0, by omega⟩
  | succ m ih =>
    intro u hu
    rcases (lev_succ x a m u).mp hu with q | ⟨i, hi, hiu⟩
    · obtain ⟨dd, h1, h2⟩ := ih u q
      exact ⟨dd, h1, by omega⟩
    · obtain ⟨di, h1, h2⟩ := ih i hi
      obtain ⟨dj, h3, h4⟩ := run_closed a b c ord par lv h i u hiu di h1
      exact ⟨dj, h3, by omega⟩

theorem run_none (a b c : Fin n) {d : Nat} {root : Fin d} {leaf : Fin d → Option (Arc n)}
    {l r : Fin d → Fin d} (ord : Ordered leaf l r) (par : ParentRule root leaf l r)
    (lv : Leaves leaf) {x : Arc n → Bool} {lab : Fin d → USt n}
    (h : URun a b c root leaf l r x lab) (u : Fin n) :
    Dv (lab root) u = none ↔ ¬ Relation.ReflTransGen (Adj x) a u := by
  rw [lev_reach]
  constructor
  · rintro hn ⟨m, hm⟩
    obtain ⟨dd, h1, _⟩ := run_lev2 a b c ord par lv h m u hm
    rw [hn] at h1
    cases h1
  · intro hn
    cases hu : Dv (lab root) u with
    | none => rfl
    | some dd => exact (hn ⟨_, run_lev a b c ord par h u dd hu⟩).elim

theorem run_unique_D (a b c : Fin n) {d : Nat} {root : Fin d} {leaf : Fin d → Option (Arc n)}
    {l r : Fin d → Fin d} (ord : Ordered leaf l r) (par : ParentRule root leaf l r)
    (lv : Leaves leaf) {x : Arc n → Bool} {lab lab' : Fin d → USt n}
    (h : URun a b c root leaf l r x lab) (h' : URun a b c root leaf l r x lab') :
    Dv (lab root) = Dv (lab' root) := by
  funext u
  cases hu : Dv (lab root) u with
  | none =>
    exact ((run_none a b c ord par lv h' u).mpr ((run_none a b c ord par lv h u).mp hu)).symm
  | some dd =>
    obtain ⟨d2, e2, l2⟩ := run_lev2 a b c ord par lv h' _ u (run_lev a b c ord par h u dd hu)
    obtain ⟨d1, e1, l1⟩ := run_lev2 a b c ord par lv h _ u (run_lev a b c ord par h' u d2 e2)
    rw [hu] at e1
    cases Option.some.inj e1
    rw [e2]
    congr 1
    exact Fin.ext (by omega)

theorem run_unique (a b c : Fin n) {d : Nat} {root : Fin d} {leaf : Fin d → Option (Arc n)}
    {l r : Fin d → Fin d} (ord : Ordered leaf l r) (par : ParentRule root leaf l r)
    (lv : Leaves leaf) {x : Arc n → Bool} {lab lab' : Fin d → USt n}
    (h : URun a b c root leaf l r x lab) (h' : URun a b c root leaf l r x lab') :
    lab = lab' := by
  have DD := run_unique_D a b c ord par lv h h'
  have Dall : ∀ v, Dv (lab v) = Dv (lab' v) := fun v => by
    rw [run_D a b c ord par h v, run_D a b c ord par h' v, DD]
  have key : ∀ j (v : Fin d), v.val = j → lab v = lab' v := by
    intro j
    induction j using Nat.strong_induction_on with
    | _ j ih =>
      intro v hv
      apply ust_ext (Dall v)
      funext u
      apply Bool.eq_iff_iff.mpr
      cases hl : leaf v with
      | some e =>
        rw [(((h.2 v).1 e hl e hl).2 u), (((h'.2 v).1 e hl e hl).2 u), Dall v]
      | none =>
        rw [((h.2 v).2 hl).2.2 u, ((h'.2 v).2 hl).2.2 u,
          ih _ (hv ▸ (ord v hl).1) _ rfl, ih _ (hv ▸ (ord v hl).2.1) _ rfl]
  funext v
  exact key _ v rfl

end Unique

section Count
variable {n : Nat}

noncomputable def dist0 (x : Arc n → Bool) (a : Fin n) (u : Fin n) : Option (Fin n) :=
  if h : ∃ m, u ∈ lev x a m then
    some ⟨Nat.find h, lt_of_le_of_lt (Nat.find_min' h (lev_bound x a u _ (Nat.find_spec h)))
      (by have := u.pos; omega)⟩
  else none

theorem dist_some (x : Arc n → Bool) (a u : Fin n) (dd : Fin n) (h : dist0 x a u = some dd) :
    u ∈ lev x a dd.val ∧ ∀ m < dd.val, u ∉ lev x a m := by
  unfold dist0 at h
  split_ifs at h with hh
  cases Option.some.inj h
  exact ⟨Nat.find_spec hh, fun m hm => Nat.find_min hh hm⟩

theorem dist_of_mem (x : Arc n → Bool) (a u : Fin n) (m : Nat) (h : u ∈ lev x a m) :
    ∃ dd, dist0 x a u = some dd ∧ dd.val ≤ m := by
  have hh : ∃ m, u ∈ lev x a m := ⟨m, h⟩
  unfold dist0
  rw [dif_pos hh]
  exact ⟨_, rfl, Nat.find_min' hh h⟩

theorem dist_none (x : Arc n → Bool) (a u : Fin n) :
    dist0 x a u = none ↔ ¬ Relation.ReflTransGen (Adj x) a u := by
  rw [lev_reach]
  unfold dist0
  by_cases hh : ∃ m, u ∈ lev x a m
  · rw [dif_pos hh]; simp [hh]
  · rw [dif_neg hh]; simp [hh]

noncomputable def flv {d : Nat} (leaf : Fin d → Option (Arc n)) (l r : Fin d → Fin d)
    (ord : Ordered leaf l r) (x : Arc n → Bool) (D : Fin n → Option (Fin n)) :
    Fin d → Fin n → Bool :=
  (measure (fun v : Fin d => v.val)).wf.fix (fun v rec =>
    if h : leaf v = none then fun u => rec (l v) (ord v h).1 u || rec (r v) (ord v h).2.1 u
    else Option.elim (leaf v) (fun _ => false)
      (fun e u => decide (x e = false ∧ u = e.val.2 ∧ Cert D e.val.1 e.val.2)))

theorem flv_leaf {d : Nat} {leaf : Fin d → Option (Arc n)} {l r : Fin d → Fin d}
    (ord : Ordered leaf l r) (x : Arc n → Bool) (D : Fin n → Option (Fin n)) {v : Fin d}
    {e : Arc n} (h : leaf v = some e) :
    flv leaf l r ord x D v = fun u => decide (x e = false ∧ u = e.val.2 ∧ Cert D e.val.1 e.val.2) := by
  unfold flv
  rw [WellFounded.fix_eq]
  simp [h]

theorem flv_join {d : Nat} {leaf : Fin d → Option (Arc n)} {l r : Fin d → Fin d}
    (ord : Ordered leaf l r) (x : Arc n → Bool) (D : Fin n → Option (Fin n)) {v : Fin d}
    (h : leaf v = none) :
    flv leaf l r ord x D v =
      fun u => flv leaf l r ord x D (l v) u || flv leaf l r ord x D (r v) u := by
  unfold flv
  rw [WellFounded.fix_eq]
  simp [h]

theorem flv_some {d : Nat} {leaf : Fin d → Option (Arc n)} {l r : Fin d → Fin d}
    (ord : Ordered leaf l r) (x : Arc n → Bool) (D : Fin n → Option (Fin n)) :
    ∀ v u, flv leaf l r ord x D v u = true → D u ≠ none := by
  have key : ∀ j (v : Fin d), v.val = j → ∀ u, flv leaf l r ord x D v u = true → D u ≠ none := by
    intro j
    induction j using Nat.strong_induction_on with
    | _ j ih =>
      intro v hv u hu
      cases hl : leaf v with
      | some e =>
        rw [flv_leaf ord x D hl] at hu
        obtain ⟨_, rfl, _, dj, _, hj, _⟩ := of_decide_eq_true hu
        rw [hj]; simp
      | none =>
        rw [flv_join ord x D hl] at hu
        rcases Bool.or_eq_true_iff.mp hu with q | q
        · exact ih _ (hv ▸ (ord v hl).1) _ rfl u q
        · exact ih _ (hv ▸ (ord v hl).2.1) _ rfl u q
  exact fun v => key _ v rfl

def mkSt (D : Fin n → Option (Fin n)) (F : Fin n → Bool) : USt n :=
  fun u => (D u).map (fun dd => (dd, F u))

theorem mk_D (D : Fin n → Option (Fin n)) (F : Fin n → Bool) : Dv (mkSt D F) = D := by
  funext u
  simp only [Dv, mkSt]
  cases D u <;> rfl

theorem mk_F (D : Fin n → Option (Fin n)) (F : Fin n → Bool) (hF : ∀ u, F u = true → D u ≠ none) :
    Fl (mkSt D F) = F := by
  funext u
  simp only [Fl, mkSt]
  cases hu : D u with
  | none =>
    cases hf : F u
    · rfl
    · exact (hF u hf hu).elim
  | some dd => rfl

theorem unique_count (a b c : Fin n) {d : Nat} {root : Fin d} {leaf : Fin d → Option (Arc n)}
    {l r : Fin d → Fin d} (ord : Ordered leaf l r) (par : ParentRule root leaf l r)
    (lv : Leaves leaf) (x : Arc n → Bool) :
    Nat.card {lab : Fin d → USt n // URun a b c root leaf l r x lab} =
      if Tgt a b c x then 1 else 0 := by
  by_cases ht : Tgt a b c x
  · rw [if_pos ht]
    let D := dist0 x a
    let F := flv leaf l r ord x D
    have hF : ∀ v, Fl (mkSt D (F v)) = F v := fun v => mk_F D (F v) (flv_some ord x D v)
    have top : ∀ v u, F v u = true → F root u = true := up_to_root ord par _ (fun _ h => h) (by
      intro v z hz hzv u hu
      obtain ⟨hn, hlr⟩ := mem_parents.mp hz
      apply hzv u
      simp only [F] at hu ⊢
      rw [flv_join ord x D hn]
      rcases hlr with e | e
      · rw [e]; simp [hu]
      · rw [e]; simp [hu])
    have run : URun a b c root leaf l r x (fun v => mkSt D (F v)) := by
      refine ⟨⟨?_, ?_, ?_⟩, fun v => ⟨?_, ?_⟩⟩
      · rw [mk_D]
        obtain ⟨dd, h1, h2⟩ := dist_of_mem x a a 0 ((lev_zero x a a).mpr rfl)
        exact ⟨dd, h1, by omega⟩
      · intro u ua hu
        rw [mk_D] at hu
        rw [hF]
        obtain ⟨dd, hdd⟩ := Option.ne_none_iff_exists'.mp hu
        obtain ⟨m1, m2⟩ := dist_some x a u dd hdd
        have pos : dd.val ≠ 0 := by
          intro z
          rw [z] at m1
          exact ua ((lev_zero x a u).mp m1)
        have m3 : u ∈ lev x a (dd.val - 1 + 1) := by rwa [show dd.val - 1 + 1 = dd.val by omega]
        rcases (lev_succ x a _ u).mp m3 with q | ⟨i, hi, hiu⟩
        · exact (m2 _ (by omega) q).elim
        obtain ⟨di, h1, h2⟩ := dist_of_mem x a i _ hi
        have h3 : dd.val ≤ di.val + 1 := by
          by_contra hc
          exact m2 (di.val + 1) (by omega)
            ((lev_succ x a _ u).mpr (Or.inr ⟨i, (dist_some x a i di h1).1, hiu⟩))
        obtain ⟨e, he, hx⟩ := hiu
        obtain ⟨z, hz, _⟩ := lv e
        apply top z u
        simp only [F]
        rw [flv_leaf ord x D hz]
        apply decide_eq_true
        refine ⟨hx, by rw [he], ?_⟩
        rw [he]
        exact ⟨di, dd, h1, hdd, by omega⟩
      · rw [mk_D]
        rcases ht with hb | hc
        · exact Or.inl ((dist_none x a b).mpr hb)
        · exact Or.inr ((dist_none x a c).mpr hc)
      · intro e he e' he'
        cases Option.some.inj (he.symm.trans he')
        refine ⟨?_, ?_⟩
        · intro hx di hdi
          rw [mk_D] at hdi ⊢
          have m := (dist_some x a _ di hdi).1
          obtain ⟨dj, h1, h2⟩ := dist_of_mem x a e.val.2 (di.val + 1)
            ((lev_succ x a _ _).mpr (Or.inr ⟨_, m, ⟨e, rfl, hx⟩⟩))
          exact ⟨dj, h1, h2⟩
        · intro u
          rw [hF, mk_D]
          simp only [F]
          rw [flv_leaf ord x D he]
          simp
      · intro hl
        refine ⟨by rw [mk_D, mk_D], by rw [mk_D, mk_D], fun u => ?_⟩
        rw [hF, hF, hF]
        simp only [F]
        rw [flv_join ord x D hl]
        simp
    have : Unique {lab : Fin d → USt n // URun a b c root leaf l r x lab} :=
      { default := ⟨_, run⟩
        uniq := fun q => Subtype.ext (run_unique a b c ord par lv q.property run) }
    exact Nat.card_unique
  · rw [if_neg ht]
    apply Nat.card_eq_zero.mpr
    left
    refine ⟨fun lab => ht ?_⟩
    rcases lab.property.1.2.2 with hb | hc
    · exact Or.inl ((run_none a b c ord par lv lab.property b).mp hb)
    · exact Or.inr ((run_none a b c ord par lv lab.property c).mp hc)

end Count

section Cat
variable {Lf : Type}

def cd (N : Nat) : Nat := 2*N - 1

def cLeaf {N : Nat} (enum : Fin N ≃ Lf) (v : Fin (cd N)) : Option Lf :=
  if h : v.val < N then some (enum ⟨v.val, h⟩) else none

def cL (N : Nat) (v : Fin (cd N)) : Fin (cd N) :=
  ⟨if v.val = N then 0 else v.val - 1, by have := v.isLt; split_ifs <;> omega⟩

def cR (N : Nat) (v : Fin (cd N)) : Fin (cd N) :=
  ⟨v.val + 1 - N, by have := v.isLt; unfold cd at *; omega⟩

def cRoot (N : Nat) (hN : 2 ≤ N) : Fin (cd N) := ⟨2*N-2, by unfold cd; omega⟩

theorem cLeaf_none {N : Nat} (enum : Fin N ≃ Lf) (v : Fin (cd N)) :
    cLeaf enum v = none ↔ N ≤ v.val := by
  unfold cLeaf
  by_cases h : v.val < N
  · simp [h]
  · simp [h]; omega

theorem cL_val (N : Nat) (v : Fin (cd N)) : (cL N v).val = if v.val = N then 0 else v.val - 1 := rfl
theorem cR_val (N : Nat) (v : Fin (cd N)) : (cR N v).val = v.val + 1 - N := rfl

theorem cat_ord {N : Nat} (hN : 2 ≤ N) (enum : Fin N ≃ Lf) : Ordered (cLeaf enum) (cL N) (cR N) := by
  intro v hv
  have h := (cLeaf_none enum v).mp hv
  have hv' := v.isLt
  unfold cd at hv'
  refine ⟨?_, ?_, ?_⟩
  · show (cL N v).val < v.val
    rw [cL_val]; split_ifs <;> omega
  · show (cR N v).val < v.val
    rw [cR_val]; omega
  · intro e
    have e' := congrArg Fin.val e
    rw [cL_val, cR_val] at e'
    split_ifs at e' with h1
    · omega
    · omega

theorem cat_par {N : Nat} (hN : 2 ≤ N) (enum : Fin N ≃ Lf) :
    ParentRule (cRoot N hN) (cLeaf enum) (cL N) (cR N) := by
  intro v
  have hv' := v.isLt
  unfold cd at hv'
  by_cases hr : v = cRoot N hN
  · rw [if_pos hr]
    have hv : v.val = 2*N-2 := congrArg Fin.val hr
    apply Finset.card_eq_zero.mpr
    apply Finset.eq_empty_of_forall_notMem
    intro z hz
    obtain ⟨h1, h2⟩ := mem_parents.mp hz
    have h1' := (cLeaf_none enum z).mp h1
    have hz' := z.isLt
    unfold cd at hz'
    rcases h2 with e | e <;> have e' := congrArg Fin.val e
    · rw [cL_val] at e'; split_ifs at e' <;> omega
    · rw [cR_val] at e'; omega
  · rw [if_neg hr]
    have hv : v.val ≠ 2*N-2 := fun e => hr (Fin.ext e)
    apply Finset.card_eq_one.mpr
    refine ⟨⟨if v.val = 0 then N else if v.val < N then v.val + N - 1 else v.val + 1,
      by unfold cd; split_ifs <;> omega⟩, ?_⟩
    ext z
    rw [mem_parents, Finset.mem_singleton, cLeaf_none, Fin.ext_iff, Fin.ext_iff, Fin.ext_iff,
      cL_val, cR_val]
    have hz' := z.isLt
    unfold cd at hz'
    simp only
    constructor
    · rintro ⟨h1, h2 | h2⟩ <;> split_ifs at h2 ⊢ <;> omega
    · intro h
      split_ifs at h with h1 h2 <;> refine ⟨by omega, ?_⟩
      · left; split_ifs <;> omega
      · right; omega
      · left; split_ifs <;> omega

theorem cat_leaves {N : Nat} (enum : Fin N ≃ Lf) : Leaves (cLeaf enum) := by
  intro e
  have h1 : (enum.symm e).val < cd N := by have := (enum.symm e).isLt; unfold cd; omega
  refine ⟨⟨(enum.symm e).val, h1⟩, ?_, ?_⟩
  · simp [cLeaf]
  · intro z hz
    unfold cLeaf at hz
    split_ifs at hz with h
    have := Option.some.inj hz
    apply Fin.ext
    simp only
    rw [← this]
    simp

end Cat

section Factor
variable {Lf : Type} {N M : Nat}

def Inn (N M : Nat) (v : Fin (cd N)) : Prop := v.val < M ∨ (N ≤ v.val ∧ v.val ≤ N + M - 2)

def cT (hM : 2 ≤ M) (hMN : M < N) : Fin (cd N) := ⟨N + M - 2, by unfold cd; omega⟩

theorem T_in (hM : 2 ≤ M) (hMN : M < N) : Inn N M (cT hM hMN) := by
  unfold Inn cT; simp only; omega

theorem in_child (hM : 2 ≤ M) (hMN : M < N) (enum : Fin N ≃ Lf) {v : Fin (cd N)}
    (hv : Inn N M v) (hn : cLeaf enum v = none) : Inn N M (cL N v) ∧ Inn N M (cR N v) := by
  have h := (cLeaf_none enum v).mp hn
  unfold Inn at *
  rw [cL_val, cR_val]
  split_ifs <;> omega

theorem out_childL (hM : 2 ≤ M) (hMN : M < N) (enum : Fin N ≃ Lf) {v : Fin (cd N)}
    (hv : ¬ Inn N M v) (hn : cLeaf enum v = none) (hc : Inn N M (cL N v)) :
    cL N v = cT hM hMN := by
  have h := (cLeaf_none enum v).mp hn
  unfold Inn at *
  apply Fin.ext
  rw [cL_val] at *
  simp only [cT]
  split_ifs at * <;> omega

theorem out_childR (hM : 2 ≤ M) (hMN : M < N) (enum : Fin N ≃ Lf) {v : Fin (cd N)}
    (hv : ¬ Inn N M v) (hn : cLeaf enum v = none) : ¬ Inn N M (cR N v) := by
  have h := (cLeaf_none enum v).mp hn
  have h2 : v.val < 2*N-1 := v.isLt
  unfold Inn at *
  rw [cR_val]
  omega

theorem root_out (hM : 2 ≤ M) (hMN : M < N) : ¬ Inn N M (cRoot N (by omega)) := by
  unfold Inn cRoot
  simp only
  omega

theorem cLeaf_some {enum : Fin N ≃ Lf} {v : Fin (cd N)} {e : Lf} (h : cLeaf enum v = some e) :
    ∃ hv : v.val < N, enum ⟨v.val, hv⟩ = e := by
  unfold cLeaf at h
  split_ifs at h with hv
  exact ⟨hv, Option.some.inj h⟩

variable {S : Type}

def InRuns (hM : 2 ≤ M) (hMN : M < N) (enum : Fin N ≃ Lf) (read : Fin (cd N) → Bool → S → Prop)
    (join : Fin (cd N) → S → S → S → Prop) (X : Lf → Bool) (z : S) :=
  {f : {v // Inn N M v} → S // f ⟨cT hM hMN, T_in hM hMN⟩ = z ∧
    ∀ v (hv : Inn N M v), (∀ e, cLeaf enum v = some e → read v (X e) (f ⟨v, hv⟩)) ∧
      ∀ hn : cLeaf enum v = none, join v (f ⟨cL N v, (in_child hM hMN enum hv hn).1⟩)
        (f ⟨cR N v, (in_child hM hMN enum hv hn).2⟩) (f ⟨v, hv⟩)}

noncomputable def extO (g : {v // ¬ Inn N M v} → S) (z : S) (c : Fin (cd N)) : S :=
  if h : Inn N M c then z else g ⟨c, h⟩

def OutRuns (hM : 2 ≤ M) (hMN : M < N) (enum : Fin N ≃ Lf) (read : Fin (cd N) → Bool → S → Prop)
    (join : Fin (cd N) → S → S → S → Prop) (accept : S → Prop) (Y : Lf → Bool) (z : S) :=
  {g : {v // ¬ Inn N M v} → S // accept (g ⟨cRoot N (by omega), root_out hM hMN⟩) ∧
    ∀ v (hv : ¬ Inn N M v), (∀ e, cLeaf enum v = some e → read v (Y e) (g ⟨v, hv⟩)) ∧
      (cLeaf enum v = none → join v (extO g z (cL N v)) (extO g z (cR N v)) (g ⟨v, hv⟩))}

theorem factor (hM : 2 ≤ M) (hMN : M < N) (enum : Fin N ≃ Lf)
    (read : Fin (cd N) → Bool → S → Prop) (join : Fin (cd N) → S → S → S → Prop)
    (accept : S → Prop) (x X Y : Lf → Bool)
    (hX : ∀ i : Fin N, i.val < M → x (enum i) = X (enum i))
    (hY : ∀ i : Fin N, M ≤ i.val → x (enum i) = Y (enum i)) (z : S) :
    Nat.card {q : {lab : Fin (cd N) → S //
        Run (cRoot N (by omega)) (cLeaf enum) (cL N) (cR N) read join accept x lab} //
        q.val (cT hM hMN) = z} =
      Nat.card (InRuns hM hMN enum read join X z) *
        Nat.card (OutRuns hM hMN enum read join accept Y z) := by
  rw [← Nat.card_prod]
  apply Nat.card_congr
  have xin : ∀ v e, Inn N M v → cLeaf enum v = some e → x e = X e := by
    intro v e hv he
    obtain ⟨hvN, rfl⟩ := cLeaf_some he
    exact hX _ (by unfold Inn at hv; simp only; omega)
  have xout : ∀ v e, ¬ Inn N M v → cLeaf enum v = some e → x e = Y e := by
    intro v e hv he
    obtain ⟨hvN, rfl⟩ := cLeaf_some he
    exact hY _ (by unfold Inn at hv; simp only; omega)
  have extEq : ∀ (lab : Fin (cd N) → S) v, ¬ Inn N M v → cLeaf enum v = none →
      extO (fun u : {v // ¬ Inn N M v} => lab u.val) (lab (cT hM hMN)) (cL N v) = lab (cL N v) ∧
      extO (fun u : {v // ¬ Inn N M v} => lab u.val) (lab (cT hM hMN)) (cR N v) = lab (cR N v) := by
    intro lab v hv hn
    constructor
    · unfold extO
      split_ifs with h
      · rw [out_childL hM hMN enum hv hn h]
      · rfl
    · unfold extO
      rw [dif_neg (out_childR hM hMN enum hv hn)]
  have outJoin : ∀ (q : {q : {lab : Fin (cd N) → S //
        Run (cRoot N (by omega)) (cLeaf enum) (cL N) (cR N) read join accept x lab} //
        q.val (cT hM hMN) = z}) v (hv : ¬ Inn N M v) (hn : cLeaf enum v = none),
      join v (extO (fun u : {v // ¬ Inn N M v} => q.val.val u.val) z (cL N v))
        (extO (fun u : {v // ¬ Inn N M v} => q.val.val u.val) z (cR N v)) (q.val.val v) := by
    intro q v hv hn
    have h1 := (q.val.property.2 v).2 hn
    have h2 := extEq q.val.val v hv hn
    rw [q.property] at h2
    rw [h2.1, h2.2]
    exact h1
  let F : {q : {lab : Fin (cd N) → S //
        Run (cRoot N (by omega)) (cLeaf enum) (cL N) (cR N) read join accept x lab} //
        q.val (cT hM hMN) = z} →
      InRuns hM hMN enum read join X z × OutRuns hM hMN enum read join accept Y z := fun q =>
    (⟨fun u => q.val.val u.val, q.property, fun v hv =>
      ⟨fun e he => xin v e hv he ▸ (q.val.property.2 v).1 e he,
       fun hn => (q.val.property.2 v).2 hn⟩⟩,
     ⟨fun u => q.val.val u.val, q.val.property.1, fun v hv =>
      ⟨fun e he => xout v e hv he ▸ (q.val.property.2 v).1 e he,
       fun hn => outJoin q v hv hn⟩⟩)
  apply Equiv.ofBijective F
  constructor
  · intro q1 q2 e
    apply Subtype.ext; apply Subtype.ext
    funext v
    by_cases hv : Inn N M v
    · exact congrFun (congrArg (fun p => p.1.val) e) ⟨v, hv⟩
    · exact congrFun (congrArg (fun p => p.2.val) e) ⟨v, hv⟩
  · rintro ⟨f, g⟩
    let lab : Fin (cd N) → S := fun v => if h : Inn N M v then f.val ⟨v, h⟩ else g.val ⟨v, h⟩
    have labT : lab (cT hM hMN) = z := by
      simp only [lab]; rw [dif_pos (T_in hM hMN)]; exact f.property.1
    have run : Run (cRoot N (by omega)) (cLeaf enum) (cL N) (cR N) read join accept x lab := by
      refine ⟨?_, fun v => ?_⟩
      · simp only [lab]; rw [dif_neg (root_out hM hMN)]; exact g.property.1
      · by_cases hv : Inn N M v
        · have fp := f.property.2 v hv
          refine ⟨fun e he => ?_, fun hn => ?_⟩
          · simp only [lab]; rw [dif_pos hv, xin v e hv he]; exact fp.1 e he
          · have ic := in_child hM hMN enum hv hn
            simp only [lab]; rw [dif_pos hv, dif_pos ic.1, dif_pos ic.2]; exact fp.2 hn
        · have gp := g.property.2 v hv
          refine ⟨fun e he => ?_, fun hn => ?_⟩
          · simp only [lab]; rw [dif_neg hv, xout v e hv he]; exact gp.1 e he
          · have j := gp.2 hn
            have e1 : extO g.val z (cL N v) = lab (cL N v) := by
              unfold extO
              split_ifs with h
              · rw [out_childL hM hMN enum hv hn h, labT]
              · simp only [lab]; rw [dif_neg h]
            have e2 : extO g.val z (cR N v) = lab (cR N v) := by
              unfold extO
              rw [dif_neg (out_childR hM hMN enum hv hn)]
              simp only [lab]; rw [dif_neg (out_childR hM hMN enum hv hn)]
            simp only [lab] at e1 e2 ⊢
            rw [dif_neg hv, ← e1, ← e2]
            exact j
    refine ⟨⟨⟨lab, run⟩, labT⟩, ?_⟩
    apply Prod.ext
    · apply Subtype.ext; funext u
      show lab u.val = f.val u
      simp only [lab]; rw [dif_pos u.property]
    · apply Subtype.ext; funext u
      show lab u.val = g.val u
      simp only [lab]; rw [dif_neg u.property]

end Factor

section Part

abbrev V (k : Nat) := Fin (k+2)

variable {k : Nat}

abbrev s : V k := 0
abbrev t : V k := 1

theorem terminals : (s : V k) ≠ t := by
  intro h
  have z := congrArg Fin.val h
  have a : (s : V k).val=0 := rfl
  have b : (t : V k).val=1 := by change 1 % (k+2)=1; exact Nat.mod_eq_of_lt (by omega)
  omega

abbrev Partition (k : Nat) := Setoid (V k)
abbrev Separated (k : Nat) := {p : Partition k // ¬ p.r s t}

theorem setoid_eq {A : Type*} {p q : Setoid A} (h : ∀ a b,p.r a b ↔ q.r a b) : p=q :=
  Setoid.ext h

noncomputable def encode (p : Partition k) : Finset (V k × V k) :=
  @Finset.filter _ (fun e => p.r e.1 e.2) (fun _ => Classical.propDecidable _) Finset.univ

theorem mem_encode {p : Partition k} {a b : V k} : (a,b)∈encode p ↔ p.r a b := by simp [encode]

noncomputable def rels (k : Nat) : Finset (Finset (V k × V k)) :=
  @Finset.filter _ (fun R => Equivalence (fun i j : V k => (i,j)∈R))
    (fun _ => Classical.propDecidable _) Finset.univ

noncomputable def split (k : Nat) : Finset (Finset (V k × V k)) :=
  @Finset.filter _ (fun R => (s,t)∉R) (fun _ => Classical.propDecidable _) (rels k)

theorem split_mem {R : Finset (V k × V k)} :
    R∈split k ↔ Equivalence (fun i j : V k => (i,j)∈R) ∧ (s,t)∉R := by simp [split,rels]

noncomputable def partsEquiv (k : Nat) : Separated k ≃ ↥(split k) := by
  let f : Separated k→↥(split k) := fun p =>
    ⟨encode p.val,split_mem.mpr ⟨
      ⟨fun x => mem_encode.mpr (p.val.refl x),fun h => mem_encode.mpr (p.val.symm (mem_encode.mp h)),
        fun h j => mem_encode.mpr (p.val.trans (mem_encode.mp h) (mem_encode.mp j))⟩,
      fun h => p.property (mem_encode.mp h)⟩⟩
  apply Equiv.ofBijective f
  constructor
  · intro p q eq
    apply Subtype.ext
    apply setoid_eq
    intro a b
    have h : encode p.val=encode q.val := congrArg Subtype.val eq
    rw [← mem_encode (p:=p.val),h,mem_encode]
  · intro Q
    let r : Setoid (V k) := ⟨fun i j => (i,j)∈Q.val,(split_mem.mp Q.property).1⟩
    refine ⟨⟨r,(split_mem.mp Q.property).2⟩,Subtype.ext ?_⟩
    ext e
    obtain ⟨a,b⟩ := e
    exact mem_encode

theorem separated_card (k : Nat) : Nat.card (Separated k)=(split k).card :=
  (Nat.card_congr (partsEquiv k)).trans (Nat.card_eq_fintype_card.trans (Fintype.card_coe _))
abbrev Except {A : Type} (a b : A) := {x : A // x ≠ a ∧ x ≠ b}

theorem except_card {A : Type} [Fintype A] (a b : A) (h : a ≠ b) :
    Nat.card (Except a b)=Fintype.card A-2 := by
  classical
  let S : Finset A := {a,b}
  have e (x : A) : x ≠ a ∧ x ≠ b ↔ x∈Sᶜ := by simp [S]
  rw [Nat.card_congr (Equiv.subtypeEquivRight e),Nat.card_eq_fintype_card,Fintype.card_coe,
    Finset.card_compl]
  simp [S,h]

abbrev Pins {A B : Type} (a b : A) (c d : B) :=
  {f : A→B // f a=c ∧ f b=d}

noncomputable def freePins {A B : Type} {a b : A} (h : a ≠ b) (c d : B) :
    (Except a b→B) ≃ Pins a b c d := by
  let f (g : Except a b→B) (x : A) : B :=
    if ha : x=a then c else if hb : x=b then d else g ⟨x,ha,hb⟩
  let F : (Except a b→B)→Pins a b c d := fun g => ⟨f g,by simp [f,h.symm]⟩
  apply Equiv.ofBijective F
  constructor
  · intro g g' eq
    funext x
    have e := congrArg (fun p : Pins a b c d => p.val x.val) eq
    simpa [F,f,x.property.1,x.property.2] using e
  · intro g
    refine ⟨fun x => g.val x.val,Subtype.ext ?_⟩
    funext x
    by_cases ha : x=a
    · subst x
      simp [F,f,g.property.1]
    · by_cases hb : x=b
      · subst x
        simpa [F,f,ha] using g.property.2.symm
      · simp [F,f,ha,hb]

theorem pins_card {A B : Type} [Fintype A] [Fintype B] {a b : A} (h : a ≠ b) (c d : B) :
    Nat.card (Pins a b c d)=(Fintype.card B)^(Fintype.card A-2) := by
  have e : Fintype.card (Except a b)=Fintype.card A-2 := Nat.card_eq_fintype_card.symm.trans (except_card a b h)
  rw [Nat.card_congr (freePins h c d).symm,Nat.card_eq_fintype_card,Fintype.card_fun,e]

abbrev PinsInj {A B : Type} (a b : A) (c d : B) :=
  {f : A ↪ B // f a=c ∧ f b=d}

noncomputable def freeEmb {A B : Type} {a b : A} {c d : B} (h : a ≠ b) (h' : c ≠ d) :
    PinsInj a b c d ≃ (Except a b ↪ Except c d) := by
  let extend (g : Except a b ↪ Except c d) : Pins a b c d := freePins h c d (fun x => (g x).val)
  have inject (g : Except a b ↪ Except c d) : Function.Injective (extend g).val := by
    intro x y e
    change (freePins h c d _).val x=(freePins h c d _).val y at e
    have onA (z : A) : z=a → (extend g).val z=c := fun ez => ez.symm ▸ (extend g).property.1
    have onB (z : A) : z=b → (extend g).val z=d := fun ez => ez.symm ▸ (extend g).property.2
    have onOther (z : A) (hz : z ≠ a ∧ z ≠ b) : (extend g).val z=(g ⟨z,hz⟩).val := by
      simp [extend,freePins,Equiv.ofBijective,hz.1,hz.2]
    by_cases xa : x=a <;> by_cases xb : x=b <;> by_cases ya : y=a <;> by_cases yb : y=b
    all_goals try first
      | exact (h (xa.symm.trans xb)).elim
      | exact (h (ya.symm.trans yb)).elim
      | exact xa.trans ya.symm
      | exact xb.trans yb.symm
    · exact (h' ((onA _ xa).symm.trans (e.trans (onB _ yb)))).elim
    · exact (((g ⟨y,ya,yb⟩).property.1) ((onOther y ⟨ya,yb⟩).symm.trans (e.symm.trans (onA _ xa)))).elim
    · exact (h' ((onA _ ya).symm.trans (e.symm.trans (onB _ xb)))).elim
    · exact (((g ⟨y,ya,yb⟩).property.2) ((onOther y ⟨ya,yb⟩).symm.trans (e.symm.trans (onB _ xb)))).elim
    · exact (((g ⟨x,xa,xb⟩).property.1) ((onOther x ⟨xa,xb⟩).symm.trans (e.trans (onA _ ya)))).elim
    · exact (((g ⟨x,xa,xb⟩).property.2) ((onOther x ⟨xa,xb⟩).symm.trans (e.trans (onB _ yb)))).elim
    · exact congrArg Subtype.val (g.injective (Subtype.ext
        ((onOther x ⟨xa,xb⟩).symm.trans (e.trans (onOther y ⟨ya,yb⟩)))))
  let F (g : PinsInj a b c d) : Except a b ↪ Except c d :=
    ⟨fun x => ⟨g.val x.val,⟨fun e => x.property.1 (g.val.injective (e.trans g.property.1.symm)),
      fun e => x.property.2 (g.val.injective (e.trans g.property.2.symm))⟩⟩,
      fun x y e => Subtype.ext (g.val.injective (congrArg Subtype.val e))⟩
  apply Equiv.ofBijective F
  constructor
  · intro g g' eq
    apply Subtype.ext
    apply Function.Embedding.ext
    intro x
    by_cases ha : x=a
    · subst x
      exact g.property.1.trans g'.property.1.symm
    · by_cases hb : x=b
      · subst x
        exact g.property.2.trans g'.property.2.symm
      · exact congrArg (fun e : Except a b ↪ Except c d => (e ⟨x,ha,hb⟩).val) eq
  · intro g
    refine ⟨⟨⟨(extend g).val,inject g⟩,(extend g).property⟩,?_⟩
    apply Function.Embedding.ext
    intro x
    apply Subtype.ext
    simp [F,extend,freePins,Equiv.ofBijective,x.property.1,x.property.2]

theorem pinEmb_card {A B : Type} [Fintype A] [Fintype B] {a b : A} {c d : B}
    (h : a ≠ b) (j : c ≠ d) :
    Nat.card (PinsInj a b c d)=(Fintype.card B-2).descFactorial (Fintype.card A-2) := by
  have ea : Fintype.card (Except a b)=Fintype.card A-2 := Nat.card_eq_fintype_card.symm.trans (except_card a b h)
  have eb : Fintype.card (Except c d)=Fintype.card B-2 := Nat.card_eq_fintype_card.symm.trans (except_card c d j)
  rw [Nat.card_congr (freeEmb h j),Nat.card_eq_fintype_card,Fintype.card_embedding_eq,ea,eb]

abbrev Pinned (k q : Nat) := Pins (s : V k) t (s : V q) t

abbrev Coloring (p : Partition k) (q : Nat) := {f : Pinned k q // p ≤ Setoid.ker f.val}

abbrev ExactColoring (p : Partition k) (q : Nat) :=
  {f : Pinned k q // Setoid.ker f.val=p}

noncomputable def freeCount (p : Partition k) : Nat := Nat.card (Quotient p)-2

theorem repr_distinct {p : Partition k} (h : ¬p.r s t) :
    (Quotient.mk p s : Quotient p) ≠ Quotient.mk p t := fun e => h (Quotient.exact e)

noncomputable def quotientPins (p : Partition k) (q : Nat) :
    Pins (Quotient.mk p s) (Quotient.mk p t) (s : V q) t ≃ Coloring p q := by
  let f (g : Pins (Quotient.mk p s) (Quotient.mk p t) (s : V q) t) : Coloring p q :=
    ⟨⟨fun a => g.val (Quotient.mk p a),g.property⟩,
      fun a b h => congrArg g.val (Quotient.sound h)⟩
  apply Equiv.ofBijective f
  constructor
  · intro g h eq
    apply Subtype.ext
    funext a
    obtain ⟨b,rfl⟩ := Quotient.exists_rep a
    exact congrArg (fun a : Coloring p q => a.val.val b) eq
  · intro g
    refine ⟨⟨Quotient.lift g.val.val g.property,g.val.property⟩,?_⟩
    apply Subtype.ext
    exact Subtype.ext rfl

theorem color_card {p : Partition k} (h : ¬p.r s t) (q : Nat) :
    Nat.card (Coloring p q)=(q+2)^freeCount p := by
  let _ : Fintype (Quotient p) := Fintype.ofFinite _
  rw [Nat.card_congr (quotientPins p q).symm,pins_card (repr_distinct h),Fintype.card_fin,freeCount,
    Nat.card_eq_fintype_card]

theorem exactColor_card {p : Partition k} (h : ¬p.r s t) (q : Nat) :
    Nat.card (ExactColoring p q)=q.descFactorial (freeCount p) := by
  classical
  let e := quotientPins p q
  have hE (g : Pins (Quotient.mk p s) (Quotient.mk p t) (s : V q) t) :
      Function.Injective g.val ↔ Setoid.ker (e g).val.val=p := by
    constructor
    · intro h'
      apply setoid_eq
      intro a b
      exact ⟨fun eq => Quotient.exact (h' eq),fun h => (e g).property h⟩
    · intro eq a b ee
      obtain ⟨x,rfl⟩ := Quotient.exists_rep a
      obtain ⟨y,rfl⟩ := Quotient.exists_rep b
      apply Quotient.sound
      rw [← eq]
      exact ee
  let f (g : PinsInj (Quotient.mk p s) (Quotient.mk p t) (s : V q) t) : ExactColoring p q :=
    ⟨(e ⟨g.val,g.property⟩).val,(hE _).mp g.val.injective⟩
  have inj : Function.Injective f := by
    intro a b eq
    have hf := congrArg (fun x : ExactColoring p q => x.val) eq
    have ee : e ⟨a.val,a.property⟩ = e ⟨b.val,b.property⟩ := Subtype.ext hf
    have x := e.injective ee
    apply Subtype.ext
    apply Function.Embedding.ext
    exact congrFun (congrArg Subtype.val x)
  have sur : Function.Surjective f := by
    intro a
    let b : Coloring p q := ⟨a.val,by rw [a.property]⟩
    let c := e.symm b
    have eq : e c=b := e.apply_symm_apply _
    have ih : Function.Injective c.val := (hE c).mpr (by rw [eq]; exact a.property)
    exact ⟨⟨⟨c.val,ih⟩,c.property⟩,Subtype.ext (congrArg (fun x : Coloring p q => x.val) eq)⟩
  let _ : Fintype (Quotient p) := Fintype.ofFinite _
  rw [← Nat.card_congr (Equiv.ofBijective f ⟨inj,sur⟩),pinEmb_card (repr_distinct h) terminals,
    Fintype.card_fin,freeCount,Nat.card_eq_fintype_card]
  simp

noncomputable abbrev sepFintype (k : Nat) : Fintype (Separated k) :=
  Fintype.ofEquiv ↥(split k) (partsEquiv k).symm

theorem coloring_empty {p : Partition k} (h : p.r s t) (q : Nat) :
    Nat.card (Coloring p q)=0 := by
  apply Nat.card_eq_zero.mpr
  left
  refine ⟨fun f => terminals (f.val.property.1.symm.trans ((f.property h).trans f.val.property.2))⟩

theorem census (p : Partition k) (q : Nat) [Fintype (Separated k)] :
    Nat.card (Coloring p q) =
      ∑ j : Separated k, if p ≤ j.val then q.descFactorial (freeCount j.val) else 0 := by
  classical
  let S := Σ j : Separated k, {_c : ExactColoring j.val q // p ≤ j.val}
  let f (a : S) : Coloring p q :=
    ⟨a.2.val.val,by rw [a.2.val.property]; exact a.2.property⟩
  have inj : Function.Injective f := by
    rintro ⟨j,a⟩ ⟨i,b⟩ eq
    have e : a.val.val=b.val.val := congrArg (fun z : Coloring p q => z.val) eq
    have ne : j=i := Subtype.ext (a.val.property.symm.trans
      ((congrArg (fun z : Pinned k q => Setoid.ker z.val) e).trans b.val.property))
    subst i
    exact congrArg (Sigma.mk j) (Subtype.ext (Subtype.ext e))
  have sur : Function.Surjective f := by
    intro a
    let j : Separated k := ⟨Setoid.ker a.val.val,fun e =>
      terminals (a.val.property.1.symm.trans (e.trans a.val.property.2))⟩
    exact ⟨⟨j,⟨⟨a.val,rfl⟩,a.property⟩⟩,Subtype.ext rfl⟩
  rw [← Nat.card_congr (Equiv.ofBijective f ⟨inj,sur⟩)]
  unfold S
  rw [Nat.card_sigma]
  apply Finset.sum_congr rfl
  intro j _
  by_cases h : p ≤ j.val
  · simp only [h,ite_true]
    exact (Nat.card_congr (Equiv.subtypeUnivEquiv (fun _ => trivial))).trans
      (exactColor_card j.property q)
  · simp only [h,ite_false]
    exact Nat.card_eq_zero.mpr (Or.inl ⟨fun x => x.property⟩)

theorem free_le (p : Partition k) : freeCount p ≤ k := by
  have c := Nat.card_le_card_of_surjective (Quotient.mk p) Quotient.mk_surjective
  rw [Nat.card_eq_fintype_card (α:=V k),Fintype.card_fin] at c
  unfold freeCount
  omega

open Polynomial

noncomputable def falling (j : Nat) : ℚ[X] :=
  ∏ i ∈ Finset.range j, (X-C (i:ℚ))

theorem falling_eval (j q : Nat) (h : j ≤ q) : (falling j).eval (q:ℚ)=(q.descFactorial j:ℚ) := by
  rw [falling,eval_prod,Nat.descFactorial_eq_prod_range,Nat.cast_prod]
  apply Finset.prod_congr rfl
  intro i hi
  simp only [eval_sub,eval_X,eval_C]
  rw [Nat.cast_sub (by have := Finset.mem_range.mp hi; omega)]

theorem falling_nonzero (j : Nat) : (falling j).eval (-1) ≠ 0 := by
  rw [falling,eval_prod]
  apply Finset.prod_ne_zero_iff.mpr
  intro i _
  simp only [eval_sub,eval_X,eval_C]
  have hi : (0:ℚ) ≤ i := by positivity
  linarith

theorem weight_sum (p : Partition k) [Fintype (Separated k)] :
    (∑ j : Separated k, if p ≤ j.val then (falling (freeCount j.val)).eval (-1) else 0) =
      if p.r s t then 0 else (1:ℚ) := by
  classical
  by_cases h : p.r s t
  · simp only [h,ite_true]
    apply Finset.sum_eq_zero
    intro j _
    have e : ¬p ≤ j.val := fun e => j.property (e h)
    simp [e]
  · simp only [h,ite_false]
    let left : ℚ[X] := (X+C 2)^freeCount p
    let right : ℚ[X] := ∑ j : Separated k, if p ≤ j.val then falling (freeCount j.val) else 0
    have e : left=right := by
      apply Polynomial.eq_of_infinite_eval_eq _ _
      have inj : Function.Injective (fun q : Nat => ((q+k:Nat):ℚ)) := by
        intro a b eq
        change ((a+k:Nat):ℚ)=((b+k:Nat):ℚ) at eq
        exact Nat.add_right_cancel (by exact_mod_cast eq)
      refine (Set.infinite_range_of_injective inj).mono ?_
      rintro x ⟨q,rfl⟩
      have c := (color_card h (q+k)).symm.trans (census p (q+k))
      have hh (j : Separated k) : freeCount j.val ≤ q+k := (free_le _).trans (Nat.le_add_left _ _)
      have rhs : right.eval ((q+k:Nat):ℚ) =
          (∑ j : Separated k, if p ≤ j.val then ((q+k).descFactorial (freeCount j.val):ℚ) else 0) := by
        change evalRingHom _ (∑ j : Separated k, _) = _
        rw [map_sum]
        apply Finset.sum_congr rfl
        intro i _
        by_cases a : p ≤ i.val
        · simp only [a,ite_true]
          exact falling_eval _ _ (hh i)
        · simp [a]
      change left.eval ((q+k:Nat):ℚ)=right.eval ((q+k:Nat):ℚ)
      rw [rhs]
      unfold left
      rw [eval_pow,eval_add,eval_X,eval_C]
      exact_mod_cast c
    have ee := congrArg (Polynomial.eval (-1)) e
    have el : left.eval (-1)=1 := by
      rw [show (-1:ℚ)=-1 by rfl]
      norm_num [left]
    have er : right.eval (-1) =
        ∑ j : Separated k, if p ≤ j.val then (falling (freeCount j.val)).eval (-1) else 0 := by
      change evalRingHom _ (∑ j : Separated k, _) = _
      rw [map_sum]
      apply Finset.sum_congr rfl
      intro j _
      by_cases hj : p ≤ j.val <;> simp [hj]
    exact er.symm.trans (ee.symm.trans el)

theorem encode_mono {p q : Partition k} (h : p ≤ q) : encode p⊆encode q := by
  rintro ⟨a,b⟩ hp
  exact mem_encode.mpr (h (mem_encode.mp hp))

theorem encode_inj : Function.Injective (encode (k:=k)) := by
  intro p q eq
  apply setoid_eq
  intro a b
  rw [← mem_encode (p:=p),eq,mem_encode]

noncomputable def zeta {F I : Type} [Zero F] [One F] (sub : I→Separated k) : Matrix I I F :=
  fun i j => if (sub i).val ≤ (sub j).val then 1 else 0

theorem zeta_unit {F I : Type} [Field F] [Fintype I] [DecidableEq I]
    (sub : I→Separated k) (inj : Function.Injective sub) : IsUnit (zeta (F:=F) sub) := by
  classical
  let A := zeta (F:=F) sub
  apply Matrix.mulVec_injective_iff_isUnit.mp
  intro f g eq
  by_contra ne
  let v := f-g
  have hz : A.mulVec v=0 := by
    change A.mulVec (f-g)=0
    rw [Matrix.mulVec_sub,eq,sub_self]
  let S := Finset.univ.filter (fun j : I => v j ≠ 0)
  have nn : S.Nonempty := by
    have ex : ∃ i,f i ≠ g i := by
      by_contra! h
      exact ne (funext h)
    obtain ⟨i,h⟩ := ex
    exact ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,sub_ne_zero.mpr h⟩⟩
  let h (i : I) := (encode (sub i).val).card
  obtain ⟨j,hj,max⟩ := Finset.exists_max_image S h nn
  have unique (i : I) (ne : i ≠ j) : A j i*v i=0 := by
    by_cases hi : v i=0
    · rw [hi,mul_zero]
    · by_cases e : (sub j).val ≤ (sub i).val
      · have dc : h j < h i := by
          apply Finset.card_lt_card
          exact Finset.ssubset_iff_subset_ne.mpr ⟨encode_mono e,fun eq =>
            ne (inj (Subtype.ext (encode_inj eq.symm)))⟩
        exact (not_lt_of_ge (max i (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩)) dc).elim
      · simp [A,zeta,e]
  have hh : (A.mulVec v) j=v j := by
    unfold Matrix.mulVec dotProduct
    rw [Finset.sum_eq_single j]
    · simp [A,zeta]
    · intro i _ hi
      exact unique i hi
    · simp
  exact (Finset.mem_filter.mp hj).2 (by rw [← hh,hz]; rfl)

theorem unit_from_zeta {F I : Type} [Field F] [Fintype I] [DecidableEq I]
    (sub : I→Separated k) (inj : Function.Injective sub) (W : I→F) (hW : ∀ j,W j ≠ 0)
    (M : Matrix I I F)
    (h : ∀ i j,M i j =
      ∑ l : I, if ((sub i).val⊔(sub j).val) ≤ (sub l).val then W l else 0) :
    IsUnit M := by
  let Z := zeta (F:=F) sub
  let D := Matrix.diagonal W
  have hZ : IsUnit Z := zeta_unit sub inj
  have hZT : IsUnit Z.transpose := (Matrix.isUnit_transpose Z).mpr hZ
  have hD : IsUnit D := Matrix.isUnit_diagonal.mpr (Pi.isUnit_iff.mpr (fun j => isUnit_iff_ne_zero.mpr (hW j)))
  have e : M=Z*D*Z.transpose := by
    ext i j
    rw [h,Matrix.mul_apply]
    apply Finset.sum_congr rfl
    intro l _
    rw [Matrix.mul_diagonal,Matrix.transpose_apply]
    simp only [Z,zeta,sup_le_iff]
    by_cases a : (sub i).val ≤ (sub l).val <;> by_cases b : (sub j).val ≤ (sub l).val <;> simp [a,b]
  rw [e]
  exact (hZ.mul hD).mul hZT

noncomputable def compat (F : Type) [Zero F] [One F] (u v : Separated k) : F :=
  if (u.val⊔v.val).r s t then 0 else 1

theorem factor_rank {F I : Type} [Field F] [Fintype I] {w : Nat}
    (M : Matrix I I F) (L R : I→Fin w→Nat)
    (h : ∀ i j,M i j=(↑(∑ z : Fin w,L i z*R j z):F)) : M.rank ≤ w := by
  let X : Matrix I (Fin w) F := fun i z => L i z
  let Y : Matrix (Fin w) I F := fun z i => R i z
  have e : M=X*Y := by
    ext i j
    rw [h,Matrix.mul_apply,Nat.cast_sum]
    simp [X,Y]
  rw [e]
  exact (Matrix.rank_mul_le_left X Y).trans (by simpa only [Fintype.card_fin] using Matrix.rank_le_card_width X)

end Part

section Embed
variable {k : Nat}

def U (k pad : Nat) (i : V k) : Fin (2*(k+2)+pad+1) :=
  ⟨if i.val ≤ 1 then i.val else i.val + 1, by have := i.isLt; split_ifs <;> omega⟩

def Vx (k pad : Nat) (j : V k) : Fin (2*(k+2)+pad+1) :=
  ⟨k + 3 + j.val, by have := j.isLt; omega⟩

theorem U_val (pad : Nat) (i : V k) : (U k pad i).val = if i.val ≤ 1 then i.val else i.val + 1 := rfl
theorem Vx_val (pad : Nat) (j : V k) : (Vx k pad j).val = k + 3 + j.val := rfl

theorem lit0 (pad : Nat) : ((0 : Fin (2*(k+2)+pad+1))).val = 0 := rfl
theorem lit1 (pad : Nat) : ((1 : Fin (2*(k+2)+pad+1))).val = 1 := by
  show 1 % (2*(k+2)+pad+1) = 1
  exact Nat.mod_eq_of_lt (by omega)
theorem lit2 (pad : Nat) : ((2 : Fin (2*(k+2)+pad+1))).val = 2 := by
  show 2 % (2*(k+2)+pad+1) = 2
  exact Nat.mod_eq_of_lt (by omega)
theorem s_val : (s : V k).val = 0 := rfl
theorem t_val : (t : V k).val = 1 := by
  show 1 % (k+2) = 1
  exact Nat.mod_eq_of_lt (by omega)

theorem U_inj (pad : Nat) {i j : V k} (h : U k pad i = U k pad j) : i = j := by
  have h' := congrArg Fin.val h
  rw [U_val, U_val] at h'
  apply Fin.ext
  split_ifs at h' <;> omega

theorem U_ne_V (pad : Nat) (i j : V k) : U k pad i ≠ Vx k pad j := by
  intro h
  have h' := congrArg Fin.val h
  rw [U_val, Vx_val] at h'
  have := i.isLt
  split_ifs at h' <;> omega

theorem U_ne_c (pad : Nat) (i : V k) : U k pad i ≠ 2 := by
  intro h
  have h' := congrArg Fin.val h
  rw [U_val, lit2] at h'
  split_ifs at h' <;> omega

theorem V_ne_c (pad : Nat) (j : V k) : Vx k pad j ≠ 2 := by
  intro h
  have h' := congrArg Fin.val h
  rw [Vx_val, lit2] at h'
  omega

theorem U_s (pad : Nat) : U k pad s = 0 := by
  apply Fin.ext; rw [U_val, lit0, s_val]; simp

theorem U_t (pad : Nat) : U k pad t = 1 := by
  apply Fin.ext; rw [U_val, lit1, t_val]; simp

def bank1 (pad : Nat) (e : Arc (2*(k+2)+pad+1)) : Prop :=
  ∃ i j, e.val = (U k pad i, Vx k pad j) ∨ e.val = (Vx k pad j, U k pad i)

noncomputable def Xp (pad : Nat) (p : Partition k) (e : Arc (2*(k+2)+pad+1)) : Bool :=
  if ∃ i j, (e.val = (U k pad i, Vx k pad j) ∨ e.val = (Vx k pad j, U k pad i)) ∧ p.r i j
  then false else true

noncomputable def Yq (pad : Nat) (q : Partition k) (e : Arc (2*(k+2)+pad+1)) : Bool :=
  if (∃ i j, e.val = (U k pad i, U k pad j) ∧ q.r i j) ∨ e.val = (0, 2) then false else true

noncomputable def xpq (pad : Nat) (p q : Partition k) (e : Arc (2*(k+2)+pad+1)) : Bool :=
  if bank1 pad e then Xp pad p e else Yq pad q e

theorem adj_cases (pad : Nat) (p q : Partition k) (u w : Fin (2*(k+2)+pad+1))
    (h : Adj (xpq pad p q) u w) :
    (∃ i j, ((u, w) = (U k pad i, Vx k pad j) ∨ (u, w) = (Vx k pad j, U k pad i)) ∧ p.r i j) ∨
    (∃ i j, (u, w) = (U k pad i, U k pad j) ∧ q.r i j) ∨ (u, w) = (0, 2) := by
  obtain ⟨e, he, hx⟩ := h
  rw [← he]
  unfold xpq at hx
  split_ifs at hx with hb
  · unfold Xp at hx
    split_ifs at hx with h1
    exact Or.inl h1
  · unfold Yq at hx
    split_ifs at hx with h1
    rcases h1 with h1 | h1
    · exact Or.inr (Or.inl h1)
    · exact Or.inr (Or.inr h1)

theorem not_bank_UU (pad : Nat) (i j : V k) (e : Arc (2*(k+2)+pad+1))
    (he : e.val = (U k pad i, U k pad j)) : ¬ bank1 pad e := by
  rintro ⟨i', j', h | h⟩ <;> rw [he] at h <;> simp only [Prod.mk.injEq] at h
  · exact U_ne_V pad _ _ h.2
  · exact U_ne_V pad _ _ h.1

theorem adj_p (pad : Nat) (p q : Partition k) (i j : V k) (h : p.r i j) :
    Adj (xpq pad p q) (U k pad i) (Vx k pad j) ∧ Adj (xpq pad p q) (Vx k pad j) (U k pad i) := by
  constructor
  · refine ⟨⟨(U k pad i, Vx k pad j), U_ne_V pad i j⟩, rfl, ?_⟩
    unfold xpq
    rw [if_pos ⟨i, j, Or.inl rfl⟩]
    unfold Xp
    rw [if_pos ⟨i, j, Or.inl rfl, h⟩]
  · refine ⟨⟨(Vx k pad j, U k pad i), fun e => U_ne_V pad i j e.symm⟩, rfl, ?_⟩
    unfold xpq
    rw [if_pos ⟨i, j, Or.inr rfl⟩]
    unfold Xp
    rw [if_pos ⟨i, j, Or.inr rfl, h⟩]

theorem adj_q (pad : Nat) (p q : Partition k) (i j : V k) (h : q.r i j) (ne : i ≠ j) :
    Adj (xpq pad p q) (U k pad i) (U k pad j) := by
  refine ⟨⟨(U k pad i, U k pad j), fun e => ne (U_inj pad e)⟩, rfl, ?_⟩
  unfold xpq
  rw [if_neg (not_bank_UU pad i j _ rfl)]
  unfold Yq
  rw [if_pos (Or.inl ⟨i, j, rfl, h⟩)]

theorem adj_ac (pad : Nat) (p q : Partition k) :
    Adj (xpq pad p q) (0 : Fin (2*(k+2)+pad+1)) 2 := by
  have ne : (0 : Fin (2*(k+2)+pad+1)) ≠ 2 := by
    intro e; have := congrArg Fin.val e; rw [lit0, lit2] at this; omega
  refine ⟨⟨(0, 2), ne⟩, rfl, ?_⟩
  unfold xpq
  have nb : ¬ bank1 pad (⟨(0, 2), ne⟩ : Arc (2*(k+2)+pad+1)) := by
    rintro ⟨i', j', h | h⟩ <;> simp only [Prod.mk.injEq] at h
    · exact V_ne_c pad j' h.2.symm
    · exact U_ne_V pad s j' ((U_s pad).trans h.1)
  rw [if_neg nb]
  unfold Yq
  rw [if_pos (Or.inr rfl)]

end Embed

section Lower
variable {k : Nat}

theorem sup_reach (pad : Nat) (p q : Partition k) (i j : V k) (h : (p ⊔ q).r i j) :
    Relation.ReflTransGen (Adj (xpq pad p q)) (U k pad i) (U k pad j) := by
  have h' : Relation.EqvGen (fun x y => p.r x y ∨ q.r x y) i j := by
    rw [Setoid.sup_eq_eqvGen] at h
    exact h
  have key : ∀ i j, Relation.EqvGen (fun x y => p.r x y ∨ q.r x y) i j →
      Relation.ReflTransGen (Adj (xpq pad p q)) (U k pad i) (U k pad j) ∧
      Relation.ReflTransGen (Adj (xpq pad p q)) (U k pad j) (U k pad i) := by
    intro i j e
    induction e with
    | rel x y hr =>
      rcases hr with hp | hq
      · have a1 := adj_p pad p q x y hp
        have a2 := adj_p pad p q y y (p.refl y)
        have a3 := adj_p pad p q y x (p.symm hp)
        have a4 := adj_p pad p q x x (p.refl x)
        exact ⟨(Relation.ReflTransGen.single a1.1).tail a2.2,
          (Relation.ReflTransGen.single a3.1).tail a4.2⟩
      · by_cases ne : x = y
        · subst ne; exact ⟨.refl, .refl⟩
        · exact ⟨.single (adj_q pad p q x y hq ne),
            .single (adj_q pad p q y x (q.symm hq) (Ne.symm ne))⟩
    | refl => exact ⟨.refl, .refl⟩
    | symm _ _ _ ih => exact ⟨ih.2, ih.1⟩
    | trans _ _ _ _ _ ih1 ih2 => exact ⟨ih1.1.trans ih2.1, ih2.2.trans ih1.2⟩
  exact (key i j h').1

theorem tgt_iff (pad : Nat) (p q : Partition k) :
    Tgt (0 : Fin (2*(k+2)+pad+1)) 1 2 (xpq pad p q) ↔ ¬ (p ⊔ q).r s t := by
  have reach_c : Relation.ReflTransGen (Adj (xpq pad p q)) (0 : Fin (2*(k+2)+pad+1)) 2 :=
    .single (adj_ac pad p q)
  have inv : ∀ w, Relation.ReflTransGen (Adj (xpq pad p q)) (0 : Fin (2*(k+2)+pad+1)) w →
      (∃ i, (w = U k pad i ∨ w = Vx k pad i) ∧ (p ⊔ q).r s i) ∨ w = 2 := by
    intro w hw
    induction hw with
    | refl => exact Or.inl ⟨s, Or.inl (U_s pad).symm, (p ⊔ q).refl s⟩
    | tail _ hadj ih =>
      rename_i u w _
      have fromU : ∀ i, (∃ i', (U k pad i = U k pad i' ∨ U k pad i = Vx k pad i') ∧ (p ⊔ q).r s i') ∨
          U k pad i = 2 → (p ⊔ q).r s i := by
        rintro i (⟨i', h1 | h1, h2⟩ | h1)
        · rwa [U_inj pad h1]
        · exact (U_ne_V pad _ _ h1).elim
        · exact (U_ne_c pad _ h1).elim
      have fromV : ∀ j, (∃ i', (Vx k pad j = U k pad i' ∨ Vx k pad j = Vx k pad i') ∧
          (p ⊔ q).r s i') ∨ Vx k pad j = 2 → (p ⊔ q).r s j := by
        rintro j (⟨i', h1 | h1, h2⟩ | h1)
        · exact (U_ne_V pad _ _ h1.symm).elim
        · have : j = i' := by
            have := congrArg Fin.val h1
            rw [Vx_val, Vx_val] at this
            exact Fin.ext (by omega)
          rwa [this]
        · exact (V_ne_c pad _ h1).elim
      have pl : ∀ x y, p.r x y → (p ⊔ q).r x y := fun x y h => (le_sup_left : p ≤ p ⊔ q) h
      have ql : ∀ x y, q.r x y → (p ⊔ q).r x y := fun x y h => (le_sup_right : q ≤ p ⊔ q) h
      rcases adj_cases pad p q u w hadj with ⟨i, j, h | h, hp⟩ | ⟨i, j, h, hq⟩ | h <;>
        simp only [Prod.mk.injEq] at h <;> obtain ⟨rfl, rfl⟩ := h
      · exact Or.inl ⟨j, Or.inr rfl, (p ⊔ q).trans (fromU i ih) (pl _ _ hp)⟩
      · exact Or.inl ⟨i, Or.inl rfl, (p ⊔ q).trans (fromV j ih) (pl _ _ (p.symm hp))⟩
      · exact Or.inl ⟨j, Or.inl rfl, (p ⊔ q).trans (fromU i ih) (ql _ _ hq)⟩
      · exact Or.inr rfl
  have reach_b : Relation.ReflTransGen (Adj (xpq pad p q)) (0 : Fin (2*(k+2)+pad+1)) 1 ↔
      (p ⊔ q).r s t := by
    constructor
    · intro h
      rcases inv 1 h with ⟨i, h1 | h1, h2⟩ | h1
      · rw [← U_t pad] at h1
        rwa [← U_inj pad h1] at h2
      · rw [← U_t pad] at h1
        exact (U_ne_V pad _ _ h1).elim
      · have := congrArg Fin.val h1
        rw [lit1, lit2] at this
        omega
    · intro h
      have := sup_reach pad p q s t h
      rwa [U_s, U_t] at this
  unfold Tgt
  rw [reach_b]
  constructor
  · rintro (h | h)
    · exact h
    · exact (h reach_c).elim
  · exact Or.inl

end Lower

section Final
variable {k : Nat}

noncomputable abbrev Mb (k pad : Nat) : Nat := Fintype.card {e : Arc (2*(k+2)+pad+1) // bank1 (k := k) pad e}
noncomputable abbrev Kb (k pad : Nat) : Nat := Fintype.card {e : Arc (2*(k+2)+pad+1) // ¬ bank1 (k := k) pad e}

noncomputable def enumA (k pad : Nat) : Fin (Mb k pad + Kb k pad) ≃ Arc (2*(k+2)+pad+1) :=
  finSumFinEquiv.symm.trans ((Equiv.sumCongr (Fintype.equivFin _).symm (Fintype.equivFin _).symm).trans
    (Equiv.sumCompl (bank1 (k := k) pad)))

theorem enum_lt (pad : Nat) (i : Fin (Mb k pad + Kb k pad)) (h : i.val < Mb k pad) :
    bank1 pad (enumA k pad i) := by
  have e : i = Fin.castAdd (Kb k pad) ⟨i.val, h⟩ := Fin.ext rfl
  rw [e]
  simp only [enumA, Equiv.coe_trans, Function.comp_apply, finSumFinEquiv_symm_apply_castAdd,
    Equiv.sumCongr_apply, Sum.map_inl, Equiv.sumCompl_apply_inl]
  exact Subtype.property _

theorem enum_ge (pad : Nat) (i : Fin (Mb k pad + Kb k pad)) (h : Mb k pad ≤ i.val) :
    ¬ bank1 pad (enumA k pad i) := by
  have e : i = Fin.natAdd (Mb k pad) ⟨i.val - Mb k pad, by have := i.isLt; omega⟩ :=
    Fin.ext (by simp only [Fin.natAdd]; omega)
  rw [e]
  simp only [enumA, Equiv.coe_trans, Function.comp_apply, finSumFinEquiv_symm_apply_natAdd,
    Equiv.sumCongr_apply, Sum.map_inr, Equiv.sumCompl_apply_inr]
  exact Subtype.property (p := fun e => ¬ bank1 (k := k) pad e) _

theorem Mb_ge (pad : Nat) : 2 ≤ Mb k pad := by
  unfold Mb
  have : 1 < Fintype.card {e : Arc (2*(k+2)+pad+1) // bank1 (k := k) pad e} := by
    apply Fintype.one_lt_card_iff.mpr
    refine ⟨⟨⟨(U k pad s, Vx k pad s), U_ne_V pad s s⟩, ⟨s, s, Or.inl rfl⟩⟩,
      ⟨⟨(Vx k pad s, U k pad s), fun e => U_ne_V pad s s e.symm⟩, ⟨s, s, Or.inr rfl⟩⟩, ?_⟩
    intro e
    have := congrArg (fun z => z.val.val.1) e
    exact U_ne_V pad s s this
  omega

theorem Kb_ge (pad : Nat) : 1 ≤ Kb k pad := by
  unfold Kb
  have ne : (0 : Fin (2*(k+2)+pad+1)) ≠ 2 := by
    intro e; have := congrArg Fin.val e; rw [lit0, lit2] at this; omega
  have nb : ¬ bank1 (k := k) pad (⟨(0, 2), ne⟩ : Arc (2*(k+2)+pad+1)) := by
    rintro ⟨i', j', h | h⟩ <;> simp only [Prod.mk.injEq] at h
    · exact V_ne_c pad j' h.2.symm
    · exact U_ne_V pad s j' ((U_s pad).trans h.1)
  exact Fintype.card_pos_iff.mpr ⟨⟨_, nb⟩⟩

theorem lower_bound (pad : Nat) (w : Nat)
    (read : Fin (cd (Mb k pad + Kb k pad)) → Bool → Fin w → Prop)
    (join : Fin (cd (Mb k pad + Kb k pad)) → Fin w → Fin w → Fin w → Prop) (accept : Fin w → Prop)
    (h : ∀ x, Nat.card {lab // Run (cRoot (Mb k pad + Kb k pad)
      (by have := Mb_ge (k := k) pad; omega)) (cLeaf (enumA k pad))
      (cL _) (cR _) read join accept x lab} = if Tgt (0 : Fin (2*(k+2)+pad+1)) 1 2 x then 1 else 0) :
    (split k).card ≤ w := by
  have hM := Mb_ge (k := k) pad
  have hMN : Mb k pad < Mb k pad + Kb k pad := by have := Kb_ge (k := k) pad; omega
  let L : Separated k → Fin w → Nat := fun p z =>
    Nat.card (InRuns hM hMN (enumA k pad) read join (Xp pad p.val) z)
  let R : Separated k → Fin w → Nat := fun q z =>
    Nat.card (OutRuns hM hMN (enumA k pad) read join accept (Yq pad q.val) z)
  have run : ∀ p q : Separated k, (∑ z : Fin w, L p z * R q z) =
      if ¬ (p.val ⊔ q.val).r s t then 1 else 0 := by
    intro p q
    have h1 := h (xpq pad p.val q.val)
    rw [← Nat.card_congr (Equiv.sigmaFiberEquiv (fun q' : {lab // Run (cRoot (Mb k pad + Kb k pad)
      (by omega)) (cLeaf (enumA k pad))
      (cL _) (cR _) read join accept (xpq pad p.val q.val) lab} => q'.val (cT hM hMN))),
      Nat.card_sigma] at h1
    have h2 : ∀ z, Nat.card {q' : {lab // Run (cRoot (Mb k pad + Kb k pad)
      (by omega)) (cLeaf (enumA k pad))
      (cL _) (cR _) read join accept (xpq pad p.val q.val) lab} // q'.val (cT hM hMN) = z} =
        L p z * R q z := by
      intro z
      apply factor hM hMN (enumA k pad) read join accept _ _ _ _ _ z
      · intro i hi
        unfold xpq
        rw [if_pos (enum_lt pad i hi)]
      · intro i hi
        unfold xpq
        rw [if_neg (enum_ge pad i hi)]
    simp only [h2] at h1
    rw [h1]
    by_cases hh : (p.val ⊔ q.val).r s t
    · simp [tgt_iff, hh]
    · simp [tgt_iff, hh]
  classical
  let _ : Fintype (Separated k) := sepFintype k
  let Mx : Matrix (Separated k) (Separated k) ℚ := fun i j => compat _ i j
  have isU : IsUnit Mx := by
    apply unit_from_zeta id (fun _ _ h => h) (fun j => (falling (freeCount j.val)).eval (-1))
      (fun _ => falling_nonzero _)
    intro i j
    exact (weight_sum (i.val ⊔ j.val)).symm
  have rank : Mx.rank ≤ w := factor_rank Mx L R (by
    intro i j
    rw [run i j]
    by_cases hh : (i.val ⊔ j.val).r s t <;> simp [Mx, compat, hh])
  rw [Matrix.rank_of_isUnit _ isU, ← Nat.card_eq_fintype_card, separated_card] at rank
  exact rank

end Final

section Bridge

theorem count_eq {α : Type} {inst : Fintype α} (P : α → Prop) {dp : DecidablePred P} :
    (@Finset.filter α P dp (@Finset.univ α inst)).card = Nat.card {x // P x} := by
  rw [← Nat.card_eq_finsetCard]
  exact Nat.card_congr (Equiv.subtypeEquivRight (fun x => by simp [Finset.mem_filter]))

theorem card_ust (n : Nat) : Fintype.card (USt n) = (2*n+1)^n := by
  simp only [USt, Fintype.card_fun, Fintype.card_option, Fintype.card_prod, Fintype.card_fin,
    Fintype.card_bool]
  ring_nf

end Bridge

end PEqualNP.Outside.L_lib_3243

open PEqualNP.Outside.L_lib_3243 in
theorem PEqualNP.Outside.L_lib_3243 :
letI : ∀ P : Prop, Decidable P := Classical.propDecidable
∀ (k pad : Nat), pad ≤ 1 →
  let V := Fin (k+2)
  let s : V := 0
  let t : V := 1
  let rels := (Finset.univ : Finset (Finset (V × V))).filter (fun R =>
    Equivalence (fun i j : V => (i,j) ∈ R))
  let split := rels.filter (fun R => (s,t) ∉ R)
  let n := 2*(k+2)+pad+1
  let W := Fin n
  let E := {e : W × W // e.1 ≠ e.2}
  let a : W := 0
  let b : W := 1
  let c : W := 2
  let target := fun (x : E → Bool) =>
    let arc := fun i j : W => ∃ e : E, e.val = (i,j) ∧ x e = false
    (¬ Relation.ReflTransGen arc a b) ∨ (¬ Relation.ReflTransGen arc a c)
  let tree := fun (d : Nat) (root : Fin d) (leaf : Fin d → Option E) (l r : Fin d → Fin d) =>
    (∀ v, leaf v = none → l v < v ∧ r v < v ∧ l v ≠ r v) ∧
    (∀ v, ((Finset.univ : Finset (Fin d)).filter (fun z =>
      leaf z = none ∧ (l z = v ∨ r z = v))).card = (if v = root then 0 else 1)) ∧
    (∀ e : E, ∃! v, leaf v = some e)
  let fits := fun (d : Nat) (root : Fin d) (leaf : Fin d → Option E) (l r : Fin d → Fin d)
    (w : Nat) (uniqueRun : Bool) =>
    ∃ (read : Fin d → Bool → Fin w → Prop) (join : Fin d → Fin w → Fin w → Fin w → Prop)
      (accept : Fin w → Prop), ∀ x : E → Bool,
      let count := ((Finset.univ : Finset (Fin d → Fin w)).filter (fun lab =>
        accept (lab root) ∧ ∀ v, (∀ e, leaf v = some e → read v (x e) (lab v)) ∧
          (leaf v = none → join v (lab (l v)) (lab (r v)) (lab v)))).card
      if uniqueRun = true then count = (if target x then 1 else 0) else (0 < count ↔ target x)
  (∀ d root leaf l r, tree d root leaf l r →
    fits d root leaf l r (2^n) false ∧ fits d root leaf l r ((2*n+1)^n) true) ∧
  ∃ d root leaf l r, tree d root leaf l r ∧ ∀ w, fits d root leaf l r w true → split.card ≤ w := by
  intro k pad hpad
  dsimp only
  refine ⟨fun d root leaf l r ht => ?_, ?_⟩
  · obtain ⟨h1, h2, h3⟩ := ht
    have par : ParentRule root leaf l r := by
      intro v
      convert h2 v
      ext z
      rw [mem_parents]
      simp
    refine ⟨?_, ?_⟩
    · have hc : Fintype.card (Finset (Fin (2*(k+2)+pad+1))) = 2^(2*(k+2)+pad+1) := by
        simp [Fintype.card_finset]
      let code : Finset (Fin (2*(k+2)+pad+1)) ↪ Fin (2^(2*(k+2)+pad+1)) :=
        (Fintype.equivFinOfCardEq hc).toEmbedding
      refine ⟨cRead code (eRead leaf), cJoin code eJoin, cAcc code (eAcc 0 1 2), fun x => ?_⟩
      rw [if_neg Bool.false_ne_true]
      have key := transfer code root leaf l r (eRead leaf) eJoin (eAcc 0 1 2) x
      have ex := exist_runs (0 : Fin (2*(k+2)+pad+1)) 1 2 h1 par h3 x
      rw [← key] at ex
      rw [count_eq]
      exact ex
    · let code : USt (2*(k+2)+pad+1) ↪ Fin ((2*(2*(k+2)+pad+1)+1)^(2*(k+2)+pad+1)) :=
        (Fintype.equivFinOfCardEq (card_ust _)).toEmbedding
      refine ⟨cRead code (uRead leaf), cJoin code uJoin, cAcc code (uAcc 0 1 2), fun x => ?_⟩
      rw [if_pos rfl]
      have key := transfer code root leaf l r (uRead leaf) uJoin (uAcc 0 1 2) x
      have ex := unique_count (0 : Fin (2*(k+2)+pad+1)) 1 2 h1 par h3 x
      rw [← key] at ex
      rw [count_eq]
      exact ex
  · have hN : 2 ≤ Mb k pad + Kb k pad := by have := Mb_ge (k := k) pad; omega
    refine ⟨cd (Mb k pad + Kb k pad), cRoot _ hN, cLeaf (enumA k pad), cL _, cR _,
      ⟨cat_ord hN (enumA k pad), ?_, cat_leaves (enumA k pad)⟩, ?_⟩
    · intro v
      have := cat_par hN (enumA k pad) v
      convert this using 2
      ext z
      rw [mem_parents]
      simp
    · rintro w ⟨read, join, accept, hx⟩
      have lb := lower_bound pad w read join accept (fun x => by
        have h := hx x
        rw [if_pos rfl, count_eq] at h
        exact h)
      convert lb using 2
      ext R
      simp [split, rels]
