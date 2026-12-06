import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_1606

lemma mpos {a b : ℕ} (h : 0 < a * b) : 0 < a ∧ 0 < b :=
  ⟨Nat.pos_of_ne_zero (by rintro rfl; simp at h), Nat.pos_of_ne_zero (by rintro rfl; simp at h)⟩

lemma f4 : (3 : Fin 4) ≠ 0 ∧ (3 : Fin 4) ≠ 1 ∧ (3 : Fin 4) ≠ 2 ∧ (2 : Fin 4) ≠ 0 ∧
    (2 : Fin 4) ≠ 1 ∧ (2 : Fin 4) ≠ 3 ∧ (1 : Fin 4) ≠ 0 ∧ (1 : Fin 4) ≠ 2 ∧ (1 : Fin 4) ≠ 3 ∧
    (0 : Fin 4) ≠ 1 ∧ (0 : Fin 4) ≠ 2 ∧ (0 : Fin 4) ≠ 3 := by decide

section LB

variable {n : ℕ} [dec : ∀ P : Prop, Decidable P]

def liveSet (W : Fin n → Fin n → ℕ) : Finset (Equiv.Perm (Fin n)) :=
  Finset.univ.filter (fun p : Equiv.Perm (Fin n) => ∀ i, 0 < W i (p i))

def BrOK (tree : Finset (Finset (Fin n))) (left right : Finset (Fin n) → Finset (Fin n)) : Prop :=
  ∀ U, (U ∈ tree ∧ 2 ≤ U.card) → left U ∈ tree ∧ right U ∈ tree ∧
      Disjoint (left U) (right U) ∧ left U ∪ right U = U

def GateOK (W : Fin n → Fin n → ℕ) (tree : Finset (Finset (Fin n)))
    (left right : Finset (Fin n) → Finset (Fin n)) {m : ℕ} (scope : Fin m → Finset (Fin n))
    (op : Fin m → Fin 4) (val : Fin m → (Fin n → Fin n) → ℕ) : Prop :=
  ∀ g, (op g = 0 ∧ ∀ x, val g x = 0) ∨
          (op g = 1 ∧ ∃ i j, scope g = {i} ∧
            ∀ x, val g x = if x i = j then W i j else 0) ∨
          (op g = 2 ∧ ∃ a b, a < g ∧ b < g ∧ scope a = scope g ∧ scope b = scope g ∧
            ∀ x, val g x = val a x + val b x) ∨
          (op g = 3 ∧ (scope g ∈ tree ∧ 2 ≤ (scope g).card) ∧ ∃ a b, a < g ∧ b < g ∧
            scope a = left (scope g) ∧ scope b = right (scope g) ∧
            ∀ x, val g x = val a x * val b x)

lemma img_split {x : Fin n → Fin n} {V L R : Finset (Fin n)} (hU : L ∪ R = V) (hD : Disjoint L R)
    (hinj : ∀ i ∈ V, ∀ j ∈ V, x i = x j → i = j) :
    L.image x = V.image x \ R.image x := by
  ext y
  simp only [Finset.mem_image, Finset.mem_sdiff]
  constructor
  · rintro ⟨i, hi, rfl⟩
    refine ⟨⟨i, hU ▸ Finset.mem_union_left _ hi, rfl⟩, ?_⟩
    rintro ⟨j, hj, hji⟩
    have := hinj j (hU ▸ Finset.mem_union_right _ hj) i (hU ▸ Finset.mem_union_left _ hi) hji
    subst this
    exact Finset.disjoint_left.mp hD hi hj
  · rintro ⟨⟨i, hi, rfl⟩, h2⟩
    rw [← hU, Finset.mem_union] at hi
    rcases hi with hi | hi
    · exact ⟨i, hi, rfl⟩
    · exact absurd ⟨i, hi, rfl⟩ h2

variable {W : Fin n → Fin n → ℕ} {tree : Finset (Finset (Fin n))}
  {left right : Finset (Fin n) → Finset (Fin n)} {m : ℕ} {scope : Fin m → Finset (Fin n)}
  {op : Fin m → Fin 4} {val : Fin m → (Fin n → Fin n) → ℕ}

lemma loc (hbr : BrOK tree left right) (hg : GateOK W tree left right scope op val) :
    ∀ g x y, (∀ i ∈ scope g, x i = y i) → val g x = val g y := by
  intro g
  induction g using WellFoundedLT.induction with
  | _ g ih =>
  intro x y hxy
  rcases hg g with ⟨_, h0⟩ | ⟨_, i, j, hs, h1⟩ | ⟨_, a, b, ha, hb, hsa, hsb, h2⟩ |
    ⟨_, hbg, a, b, ha, hb, hsa, hsb, h3⟩
  · rw [h0, h0]
  · rw [h1, h1, hxy i (by rw [hs]; exact Finset.mem_singleton_self i)]
  · rw [h2, h2, ih a ha x y (fun i hi => hxy i (hsa ▸ hi)),
      ih b hb x y (fun i hi => hxy i (hsb ▸ hi))]
  · obtain ⟨-, -, -, hu⟩ := hbr _ hbg
    rw [h3, h3, ih a ha x y (fun i hi => hxy i (hu ▸ Finset.mem_union_left _ (hsa ▸ hi))),
      ih b hb x y (fun i hi => hxy i (hu ▸ Finset.mem_union_right _ (hsb ▸ hi)))]

def Pure (V J : Finset (Fin n)) (val : Fin m → (Fin n → Fin n) → ℕ) (g : Fin m) : Prop :=
  ∀ x, 0 < val g x → V.image x = J ∧ ∀ i ∈ V, ∀ j ∈ V, x i = x j → i = j

def Sp (W : Fin n → Fin n → ℕ) (L R : Finset (Fin n)) (val : Fin m → (Fin n → Fin n) → ℕ)
    (G : Finset (Fin m)) : Finset (Finset (Fin n) × Finset (Fin n)) :=
  ((liveSet W).filter (fun r : Equiv.Perm (Fin n) => ∃ g ∈ G, 0 < val g r)).image
    (fun r : Equiv.Perm (Fin n) => (L.image (fun i => r i), R.image (fun i => r i)))

lemma sp_mono {L R : Finset (Fin n)} {G G' : Finset (Fin m)}
    (h : ∀ r : Equiv.Perm (Fin n), ∀ g ∈ G, 0 < val g r → ∃ g' ∈ G', 0 < val g' r) :
    Sp W L R val G ⊆ Sp W L R val G' := by
  intro s hs
  simp only [Sp, Finset.mem_image, Finset.mem_filter] at hs ⊢
  obtain ⟨r, ⟨hr, g, hg, hpos⟩, rfl⟩ := hs
  exact ⟨r, ⟨hr, h r g hg hpos⟩, rfl⟩

lemma sp_union {L R : Finset (Fin n)} (G : Finset (Fin m)) (g : Fin m) :
    Sp W L R val (insert g G) ⊆ Sp W L R val G ∪ Sp W L R val {g} := by
  intro s hs
  simp only [Sp, Finset.mem_image, Finset.mem_filter, Finset.mem_union, Finset.mem_insert,
    Finset.mem_singleton] at hs ⊢
  obtain ⟨r, ⟨hr, g', hg', hpos⟩, rfl⟩ := hs
  rcases hg' with rfl | hg'
  · exact Or.inr ⟨r, ⟨hr, g', rfl, hpos⟩, rfl⟩
  · exact Or.inl ⟨r, ⟨hr, g', hg', hpos⟩, rfl⟩

lemma sp_mul_le_one (hbr : BrOK tree left right) (hg : GateOK W tree left right scope op val)
    {g : Fin m} {V J : Finset (Fin n)} (hs : scope g = V) (hop : op g = 3)
    (hp : Pure V J val g) : (Sp W (left V) (right V) val {g}).card ≤ 1 := by
  rcases hg g with ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨-, hbg, a, b, -, -, hsa, hsb, h3⟩
  · rw [hop] at h; exact absurd h f4.1
  · rw [hop] at h; exact absurd h f4.2.1
  · rw [hop] at h; exact absurd h f4.2.2.1
  rw [hs] at hbg hsa hsb
  obtain ⟨-, -, hD, hU⟩ := hbr _ hbg
  have hloc := loc hbr hg
  have key : ∀ r r' : Fin n → Fin n, 0 < val g r → 0 < val g r' →
      (left V).image r = (left V).image r' := by
    intro r r' hr hr'
    obtain ⟨himg', hinj'⟩ := hp r' hr'
    rw [h3] at hr hr'
    let z : Fin n → Fin n := fun i => if i ∈ left V then r i else r' i
    have hza : val a z = val a r := hloc a z r (fun i hi => by rw [hsa] at hi; simp [z, hi])
    have hzb : val b z = val b r' := hloc b z r' (fun i hi => by
      rw [hsb] at hi; simp [z, Finset.disjoint_right.mp hD hi])
    have hz : 0 < val g z := by
      rw [h3, hza, hzb]; exact Nat.mul_pos (mpos hr).1 (mpos hr').2
    obtain ⟨himg, hinj⟩ := hp z hz
    have e1 : (left V).image z = (left V).image r :=
      Finset.image_congr (fun i hi => by simp [z, Finset.mem_coe.mp hi])
    have e2 : (right V).image z = (right V).image r' :=
      Finset.image_congr (fun i hi => by simp [z, Finset.disjoint_right.mp hD (Finset.mem_coe.mp hi)])
    rw [← e1, img_split hU hD hinj, img_split hU hD hinj', e2, himg, himg']
  rw [Finset.card_le_one]
  intro s hs s' hs'
  simp only [Sp, Finset.mem_image, Finset.mem_filter, Finset.mem_singleton] at hs hs'
  obtain ⟨r, ⟨-, _, rfl, hr⟩, rfl⟩ := hs
  obtain ⟨r', ⟨-, _, rfl, hr'⟩, rfl⟩ := hs'
  have hl := key r r' hr hr'
  obtain ⟨hi1, hj1⟩ := hp r hr
  obtain ⟨hi2, hj2⟩ := hp r' hr'
  have hU' : right V ∪ left V = V := by rw [Finset.union_comm]; exact hU
  rw [Prod.mk.injEq]
  refine ⟨hl, ?_⟩
  rw [img_split hU' hD.symm hj1, img_split hU' hD.symm hj2, hl, hi1, hi2]


def AddCnt (scope : Fin m → Finset (Fin n)) (op : Fin m → Fin 4)
    (val : Fin m → (Fin n → Fin n) → ℕ) (V J : Finset (Fin n)) (k : ℕ) : Finset (Fin m) :=
  Finset.univ.filter (fun h : Fin m => h.val < k ∧ scope h = V ∧ op h = 2 ∧ Pure V J val h ∧
    ∃ x, 0 < val h x)

lemma count_aux (hbr : BrOK tree left right) (hg : GateOK W tree left right scope op val)
    {V J : Finset (Fin n)} (hV : 2 ≤ V.card) :
    ∀ k, ∀ G : Finset (Fin m), (∀ g ∈ G, g.val < k ∧ scope g = V ∧ Pure V J val g) →
    (Sp W (left V) (right V) val G).card ≤ G.card + (AddCnt scope op val V J k).card := by
  intro k
  induction k with
  | zero =>
    intro G hG
    have : G = ∅ := by
      ext g
      simp only [Finset.notMem_empty, iff_false]
      intro h
      exact absurd (hG g h).1 (Nat.not_lt_zero _)
    subst this
    simp [Sp]
  | succ k ih =>
    intro G hG
    have hmono : (AddCnt scope op val V J k).card ≤ (AddCnt scope op val V J (k+1)).card :=
      Finset.card_le_card (fun h hh => by
        simp only [AddCnt, Finset.mem_filter] at hh ⊢
        exact ⟨hh.1, Nat.lt_succ_of_lt hh.2.1, hh.2.2⟩)
    by_cases hk : ∃ g ∈ G, g.val = k
    · obtain ⟨g, hgG, hgk⟩ := hk
      have hG0 : ∀ g' ∈ G.erase g, g'.val < k ∧ scope g' = V ∧ Pure V J val g' := by
        intro g' hg'
        rw [Finset.mem_erase] at hg'
        obtain ⟨h1, h2, h3⟩ := hG g' hg'.2
        refine ⟨?_, h2, h3⟩
        have : g'.val ≠ k := fun e => hg'.1 (Fin.ext (e.trans hgk.symm))
        exact lt_of_le_of_ne (Nat.lt_succ_iff.mp h1) this
      have hins : insert g (G.erase g) = G := Finset.insert_erase hgG
      have hcard : (G.erase g).card + 1 = G.card := Finset.card_erase_add_one hgG
      obtain ⟨-, hsg, hpg⟩ := hG g hgG
      by_cases hz : ∀ x, val g x = 0
      · have hsub : Sp W (left V) (right V) val G ⊆ Sp W (left V) (right V) val (G.erase g) :=
          sp_mono (fun r g' hg' hpos => ⟨g', by
            rw [Finset.mem_erase]
            refine ⟨?_, hg'⟩
            rintro rfl
            rw [hz] at hpos
            exact lt_irrefl _ hpos, hpos⟩)
        calc (Sp W (left V) (right V) val G).card
            ≤ (Sp W (left V) (right V) val (G.erase g)).card := Finset.card_le_card hsub
          _ ≤ (G.erase g).card + (AddCnt scope op val V J k).card := ih _ hG0
          _ ≤ G.card + (AddCnt scope op val V J (k+1)).card := by
            rw [← hcard]; exact Nat.add_le_add (Nat.le_succ _) hmono
      · push_neg at hz
        obtain ⟨x0, hx0⟩ := hz
        rcases hg g with ⟨_, h0⟩ | ⟨_, i, j, hs1, _⟩ | ⟨hop, a, b, ha, hb, hsa, hsb, h2⟩ |
          ⟨hop, -, -⟩
        · exact absurd (h0 x0) hx0
        · rw [hsg] at hs1
          rw [hs1, Finset.card_singleton] at hV
          exact absurd hV (by norm_num)
        · have hG' : ∀ g' ∈ insert a (insert b (G.erase g)),
              g'.val < k ∧ scope g' = V ∧ Pure V J val g' := by
            intro g' hg'
            rw [Finset.mem_insert, Finset.mem_insert] at hg'
            rcases hg' with rfl | rfl | hg'
            · refine ⟨hgk ▸ ha, hsa.trans hsg, fun x hx => hpg x ?_⟩
              rw [h2]; exact Nat.lt_of_lt_of_le hx (Nat.le_add_right _ _)
            · refine ⟨hgk ▸ hb, hsb.trans hsg, fun x hx => hpg x ?_⟩
              rw [h2]; exact Nat.lt_of_lt_of_le hx (Nat.le_add_left _ _)
            · exact hG0 g' hg'
          have hsub : Sp W (left V) (right V) val G ⊆
              Sp W (left V) (right V) val (insert a (insert b (G.erase g))) := by
            apply sp_mono
            intro r g' hg' hpos
            by_cases he : g' = g
            · subst he
              rw [h2] at hpos
              rcases Nat.eq_zero_or_pos (val a r) with h | h
              · rw [h, zero_add] at hpos
                exact ⟨b, by simp, hpos⟩
              · exact ⟨a, by simp, h⟩
            · exact ⟨g', by simp [Finset.mem_erase, he, hg'], hpos⟩
          have hc2 : (insert a (insert b (G.erase g))).card ≤ (G.erase g).card + 2 :=
            (Finset.card_insert_le _ _).trans (Nat.succ_le_succ (Finset.card_insert_le _ _))
          have hcnt : (AddCnt scope op val V J k).card + 1 ≤
              (AddCnt scope op val V J (k+1)).card := by
            have hnot : g ∉ AddCnt scope op val V J k := by
              simp only [AddCnt, Finset.mem_filter]
              intro h; exact lt_irrefl _ (hgk ▸ h.2.1)
            rw [← Finset.card_insert_of_notMem hnot]
            apply Finset.card_le_card
            intro h hh
            rw [Finset.mem_insert] at hh
            rcases hh with rfl | hh
            · simp only [AddCnt, Finset.mem_filter, Finset.mem_univ, true_and]
              exact ⟨hgk ▸ Nat.lt_succ_self _, hsg, hop, hpg, x0, Nat.pos_of_ne_zero hx0⟩
            · simp only [AddCnt, Finset.mem_filter] at hh ⊢
              exact ⟨hh.1, Nat.lt_succ_of_lt hh.2.1, hh.2.2⟩
          calc (Sp W (left V) (right V) val G).card
              ≤ (Sp W (left V) (right V) val (insert a (insert b (G.erase g)))).card :=
                Finset.card_le_card hsub
            _ ≤ (insert a (insert b (G.erase g))).card + (AddCnt scope op val V J k).card :=
                ih _ hG'
            _ ≤ G.card + (AddCnt scope op val V J (k+1)).card := by
                rw [← hcard]
                calc (insert a (insert b (G.erase g))).card + (AddCnt scope op val V J k).card
                    ≤ (G.erase g).card + 2 + (AddCnt scope op val V J k).card :=
                      Nat.add_le_add_right hc2 _
                  _ = (G.erase g).card + 1 + ((AddCnt scope op val V J k).card + 1) := by ring
                  _ ≤ _ := Nat.add_le_add_left hcnt _
        · have hsub := sp_union (W := W) (L := left V) (R := right V) (val := val) (G.erase g) g
          rw [hins] at hsub
          calc (Sp W (left V) (right V) val G).card
              ≤ (Sp W (left V) (right V) val (G.erase g)).card +
                (Sp W (left V) (right V) val {g}).card :=
                (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
            _ ≤ ((G.erase g).card + (AddCnt scope op val V J k).card) + 1 :=
                Nat.add_le_add (ih _ hG0) (sp_mul_le_one hbr hg hsg hop hpg)
            _ ≤ G.card + (AddCnt scope op val V J (k+1)).card := by
                rw [← hcard]
                calc (G.erase g).card + (AddCnt scope op val V J k).card + 1
                    = (G.erase g).card + 1 + (AddCnt scope op val V J k).card := by ring
                  _ ≤ _ := Nat.add_le_add_left hmono _
    · push_neg at hk
      have hG' : ∀ g ∈ G, g.val < k ∧ scope g = V ∧ Pure V J val g := by
        intro g hg'
        obtain ⟨h1, h2, h3⟩ := hG g hg'
        exact ⟨lt_of_le_of_ne (Nat.lt_succ_iff.mp h1) (hk g hg'), h2, h3⟩
      exact (ih G hG').trans (Nat.add_le_add_left hmono _)

def Fv (W : Fin n → Fin n → ℕ) (x : Fin n → Fin n) : ℕ :=
  if Function.Injective x then ∏ i, W i (x i) else 0

lemma Fv_live {p : Equiv.Perm (Fin n)} (hp : p ∈ liveSet W) : 0 < Fv W p := by
  simp only [liveSet, Finset.mem_filter, Finset.mem_univ, true_and] at hp
  rw [Fv, if_pos p.injective]
  exact Finset.prod_pos (fun i _ => hp i)

lemma Fv_inj {x : Fin n → Fin n} (h : 0 < Fv W x) : Function.Injective x := by
  by_contra hc
  rw [Fv, if_neg hc] at h
  exact lt_irrefl _ h

lemma univ_image_inj {x : Fin n → Fin n} (h : Function.Injective x) :
    (Finset.univ : Finset (Fin n)).image x = Finset.univ :=
  Finset.image_univ_of_surjective (Finite.injective_iff_surjective.mp h)

lemma root_bound (hbr : BrOK tree left right) (hg : GateOK W tree left right scope op val)
    {out : Fin m} (hos : scope out = Finset.univ) (hout : ∀ x, val out x = Fv W x)
    (hV : 2 ≤ (Finset.univ : Finset (Fin n)).card) :
    ((liveSet W).image (fun p : Equiv.Perm (Fin n) =>
      ((left Finset.univ).image (fun i => p i), (right Finset.univ).image (fun i => p i)))).card
      ≤ (Finset.univ.filter (fun g => scope g = Finset.univ ∧ op g = 2)).card + 1 := by
  have hpure : Pure Finset.univ Finset.univ val out := by
    intro x hx
    rw [hout] at hx
    have hi := Fv_inj hx
    exact ⟨univ_image_inj hi, fun i _ j _ e => hi e⟩
  have hsub : (liveSet W).image (fun p : Equiv.Perm (Fin n) =>
      ((left Finset.univ).image (fun i => p i), (right Finset.univ).image (fun i => p i))) ⊆
      Sp W (left Finset.univ) (right Finset.univ) val {out} := by
    intro s hs
    simp only [Sp, Finset.mem_image, Finset.mem_filter, Finset.mem_singleton] at hs ⊢
    obtain ⟨p, hp, rfl⟩ := hs
    exact ⟨p, ⟨hp, out, rfl, by rw [hout]; exact Fv_live hp⟩, rfl⟩
  have hc := count_aux hbr hg hV m {out} (fun g hg' => by
    rw [Finset.mem_singleton] at hg'; subst hg'; exact ⟨g.isLt, hos, hpure⟩)
  have hc2 : (AddCnt scope op val Finset.univ Finset.univ m).card ≤
      (Finset.univ.filter (fun g => scope g = Finset.univ ∧ op g = 2)).card :=
    Finset.card_le_card (fun h hh => by
      simp only [AddCnt, Finset.mem_filter] at hh ⊢
      exact ⟨hh.1, hh.2.2.1, hh.2.2.2.1⟩)
  rw [Finset.card_singleton] at hc
  calc _ ≤ _ := Finset.card_le_card hsub
    _ ≤ _ := hc
    _ ≤ _ := by rw [Nat.add_comm]; exact Nat.add_le_add_right hc2 _

def Act (W : Fin n → Fin n → ℕ) (val : Fin m → (Fin n → Fin n) → ℕ) (V : Finset (Fin n))
    (g : Fin m) (p : Fin n → Fin n) : Prop :=
  0 < val g p ∧ ∃ c : (Fin n → Fin n) → ℕ, (∀ x y, (∀ i, i ∉ V → x i = y i) → c x = c y) ∧
    (∀ x, val g x * c x ≤ Fv W x) ∧ 0 < c p

lemma act_desc (hg : GateOK W tree left right scope op val) {V : Finset (Fin n)}
    (hV : 2 ≤ V.card) (p : Fin n → Fin n) :
    ∀ g, scope g = V → Act W val V g p → ∃ h, scope h = V ∧ op h = 3 ∧ Act W val V h p := by
  intro g
  induction g using WellFoundedLT.induction with
  | _ g ih =>
  intro hs ha
  obtain ⟨hpos, c, hc1, hc2, hc3⟩ := ha
  rcases hg g with ⟨_, h0⟩ | ⟨_, i, j, hs1, _⟩ | ⟨hop, a, b, ha, hb, hsa, hsb, h2⟩ |
    ⟨hop, -, -⟩
  · rw [h0] at hpos; exact absurd hpos (lt_irrefl _)
  · rw [hs] at hs1
    rw [hs1, Finset.card_singleton] at hV
    exact absurd hV (by norm_num)
  · rw [h2] at hpos
    rcases Nat.eq_zero_or_pos (val a p) with h | h
    · rw [h, zero_add] at hpos
      refine ih b hb (hsb.trans hs) ⟨hpos, c, hc1, fun x => le_trans ?_ (hc2 x), hc3⟩
      rw [h2]; exact Nat.mul_le_mul_right _ (Nat.le_add_left _ _)
    · refine ih a ha (hsa.trans hs) ⟨h, c, hc1, fun x => le_trans ?_ (hc2 x), hc3⟩
      rw [h2]; exact Nat.mul_le_mul_right _ (Nat.le_add_right _ _)
  · exact ⟨g, hs, hop, hpos, c, hc1, hc2, hc3⟩

lemma act_child (hbr : BrOK tree left right) (hg : GateOK W tree left right scope op val)
    {V : Finset (Fin n)} {p : Fin n → Fin n} {g : Fin m} (hs : scope g = V) (hop : op g = 3)
    (ha : Act W val V g p) :
    ∃ a b, scope a = left V ∧ scope b = right V ∧ Act W val (left V) a p ∧
      Act W val (right V) b p := by
  obtain ⟨hpos, c, hc1, hc2, hc3⟩ := ha
  rcases hg g with ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨-, hbg, a, b, -, -, hsa, hsb, h3⟩
  · rw [hop] at h; exact absurd h f4.1
  · rw [hop] at h; exact absurd h f4.2.1
  · rw [hop] at h; exact absurd h f4.2.2.1
  rw [hs] at hbg hsa hsb
  obtain ⟨-, -, hD, hU⟩ := hbr _ hbg
  have hloc := loc hbr hg
  rw [h3] at hpos
  obtain ⟨hpa, hpb⟩ := mpos hpos
  refine ⟨a, b, hsa, hsb, ⟨hpa, fun x => c x * val b x, ?_, ?_, Nat.mul_pos hc3 hpb⟩,
    ⟨hpb, fun x => c x * val a x, ?_, ?_, Nat.mul_pos hc3 hpa⟩⟩
  · intro x y hxy
    show c x * _ = c y * _
    rw [hc1 x y (fun i hi => hxy i (fun h' => hi (hU ▸ Finset.mem_union_left _ h'))),
      hloc b x y (fun i hi => hxy i (fun h' => Finset.disjoint_left.mp hD h' (hsb ▸ hi)))]
  · intro x
    have := hc2 x
    rw [h3] at this
    calc val a x * (c x * val b x) = val a x * val b x * c x := by ring
      _ ≤ _ := this
  · intro x y hxy
    show c x * _ = c y * _
    rw [hc1 x y (fun i hi => hxy i (fun h' => hi (hU ▸ Finset.mem_union_right _ h'))),
      hloc a x y (fun i hi => hxy i (fun h' => Finset.disjoint_right.mp hD h' (hsa ▸ hi)))]
  · intro x
    have := hc2 x
    rw [h3] at this
    calc val b x * (c x * val a x) = val a x * val b x * c x := by ring
      _ ≤ _ := this

lemma act_all (hbr : BrOK tree left right) (hg : GateOK W tree left right scope op val)
    (hne : ∀ V ∈ tree, V.Nonempty)
    (hpar : ∀ V ∈ tree, V ≠ Finset.univ → ∃ Q, (Q ∈ tree ∧ 2 ≤ Q.card) ∧ (left Q = V ∨ right Q = V))
    {out : Fin m} (hos : scope out = Finset.univ) (hout : ∀ x, val out x = Fv W x)
    {p : Equiv.Perm (Fin n)} (hp : p ∈ liveSet W) :
    ∀ V ∈ tree, ∃ g, scope g = V ∧ Act W val V g p := by
  suffices H : ∀ k, ∀ V ∈ tree, n - V.card = k → ∃ g, scope g = V ∧ Act W val V g p from
    fun V hV => H _ V hV rfl
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  intro V hV hk
  by_cases hroot : V = Finset.univ
  · subst hroot
    refine ⟨out, hos, by rw [hout]; exact Fv_live hp, fun _ => 1, fun _ _ _ => rfl,
      fun x => by rw [hout, Nat.mul_one], Nat.one_pos⟩
  obtain ⟨Q, hQ, hQV⟩ := hpar V hV hroot
  obtain ⟨hl, hr, hD, hU⟩ := hbr Q hQ
  have hQn : Q.card ≤ n := by
    have := Finset.card_le_univ Q; rwa [Fintype.card_fin] at this
  have hlt : V.card < Q.card := by
    rw [← hU, Finset.card_union_of_disjoint hD]
    rcases hQV with rfl | rfl
    · exact Nat.lt_add_of_pos_right (Finset.card_pos.mpr (hne _ hr))
    · exact Nat.lt_add_of_pos_left (Finset.card_pos.mpr (hne _ hl))
  obtain ⟨g, hgs, hga⟩ := ih (n - Q.card) (hk ▸ Nat.sub_lt_sub_left (lt_of_lt_of_le hlt hQn) hlt) Q hQ.1 rfl
  obtain ⟨h, hhs, hhop, hha⟩ := act_desc hg hQ.2 p g hgs hga
  obtain ⟨a, b, hsa, hsb, haa, hba⟩ := act_child hbr hg hhs hhop hha
  rcases hQV with rfl | rfl
  · exact ⟨a, hsa, haa⟩
  · exact ⟨b, hsb, hba⟩

lemma pmul_pure (hbr : BrOK tree left right) (hg : GateOK W tree left right scope op val)
    {U R P : Finset (Fin n)} (hUR : U ∪ R = P) (hD : Disjoint U R)
    (hmul : ∀ g, scope g = P → op g = 3 → ∃ a b, scope a = U ∧ scope b = R ∧
      ∀ x, val g x = val a x * val b x)
    {p : Equiv.Perm (Fin n)} {g : Fin m} (hs : scope g = P) (hop : op g = 3)
    (hact : Act W val P g p) :
    ∀ x, 0 < val g x → U.image x = U.image (fun i => p i) ∧ R.image x = R.image (fun i => p i) ∧
      ∀ i ∈ P, ∀ j ∈ P, x i = x j → i = j := by
  obtain ⟨hpos, c, hc1, hc2, hc3⟩ := hact
  have hloc := loc hbr hg
  have pinj : ∀ (V : Finset (Fin n)), ∀ i ∈ V, ∀ j ∈ V, p i = p j → i = j :=
    fun _ i _ j _ e => p.injective e
  have stepA : ∀ x, 0 < val g x → P.image x = P.image (fun i => p i) ∧
      ∀ i ∈ P, ∀ j ∈ P, x i = x j → i = j := by
    intro x hx
    let y : Fin n → Fin n := fun i => if i ∈ P then x i else p i
    have hy1 : val g y = val g x := hloc g y x (fun i hi => by rw [hs] at hi; simp [y, hi])
    have hy2 : c y = c p := hc1 y p (fun i hi => by simp [y, hi])
    have hFy : 0 < Fv W y :=
      lt_of_lt_of_le (by rw [hy1, hy2]; exact Nat.mul_pos hx hc3) (hc2 y)
    have hinj := Fv_inj hFy
    have e1 : P.image x = P.image y :=
      Finset.image_congr (fun i hi => by simp [y, Finset.mem_coe.mp hi])
    have e2 : Pᶜ.image y = Pᶜ.image (fun i => p i) :=
      Finset.image_congr (fun i hi => by simp [y, Finset.mem_compl.mp (Finset.mem_coe.mp hi)])
    refine ⟨?_, fun i hi j hj e => hinj (by simp [y, hi, hj, e])⟩
    rw [e1, img_split (Finset.union_compl P) disjoint_compl_right (fun i _ j _ e => hinj e),
      img_split (Finset.union_compl P) disjoint_compl_right (pinj _), e2, univ_image_inj hinj,
      univ_image_inj (x := fun i => p i) p.injective]
  intro x hx
  obtain ⟨hPx, hinjx⟩ := stepA x hx
  obtain ⟨a, b, hsa, hsb, hab⟩ := hmul g hs hop
  have hxa := (mpos (hab x ▸ hx)).1
  have hpb := (mpos (hab p ▸ hpos)).2
  let z : Fin n → Fin n := fun i => if i ∈ U then x i else p i
  have hza : val a z = val a x := hloc a z x (fun i hi => by rw [hsa] at hi; simp [z, hi])
  have hzb : val b z = val b (fun i => p i) := by
    exact hloc b z p (fun i hi => by rw [hsb] at hi; simp [z, Finset.disjoint_right.mp hD hi])
  have hz : 0 < val g z := by rw [hab, hza, hzb]; exact Nat.mul_pos hxa hpb
  obtain ⟨hPz, hinjz⟩ := stepA z hz
  have e1 : U.image z = U.image x :=
    Finset.image_congr (fun i hi => by simp [z, Finset.mem_coe.mp hi])
  have e3 : R.image z = R.image (fun i => p i) :=
    Finset.image_congr (fun i hi => by
      simp [z, Finset.disjoint_right.mp hD (Finset.mem_coe.mp hi)])
  have hU' : U.image x = U.image (fun i => p i) := by
    rw [← e1, img_split hUR hD hinjz, img_split hUR hD (pinj _), hPz, e3]
  refine ⟨hU', ?_, hinjx⟩
  have hRU : R ∪ U = P := by rw [Finset.union_comm]; exact hUR
  rw [img_split hRU hD.symm hinjx, img_split hRU hD.symm (pinj _), hPx, hU']

lemma mix_perm (p q : Equiv.Perm (Fin n)) (U : Finset (Fin n))
    (h : U.image (fun i => q i) = U.image (fun i => p i)) :
    ∃ r : Equiv.Perm (Fin n), ∀ i, r i = if i ∈ U then q i else p i := by
  let f : Fin n → Fin n := fun i => if i ∈ U then q i else p i
  have hf : Function.Injective f := by
    have cross : ∀ i j, i ∈ U → j ∉ U → q i ≠ p j := by
      intro i j hi hj e
      have : q i ∈ U.image (fun i => p i) := h ▸ Finset.mem_image_of_mem _ hi
      obtain ⟨k, hk, hk2⟩ := Finset.mem_image.mp this
      rw [e] at hk2
      exact hj (p.injective hk2 ▸ hk)
    intro i j e
    by_cases hi : i ∈ U <;> by_cases hj : j ∈ U <;> simp only [f, hi, hj, if_true, if_false] at e
    · exact q.injective e
    · exact absurd e (cross i j hi hj)
    · exact absurd e.symm (cross j i hj hi)
    · exact p.injective e
  exact ⟨Equiv.ofBijective f ⟨hf, Finite.surjective_of_injective hf⟩, fun i => rfl⟩

lemma main2 (hbr : BrOK tree left right) (hg : GateOK W tree left right scope op val)
    (hne : ∀ V ∈ tree, V.Nonempty)
    (hpar : ∀ V ∈ tree, V ≠ Finset.univ → ∃ Q, (Q ∈ tree ∧ 2 ≤ Q.card) ∧ (left Q = V ∨ right Q = V))
    {out : Fin m} (hos : scope out = Finset.univ) (hout : ∀ x, val out x = Fv W x)
    {U R P : Finset (Fin n)} (hP : P ∈ tree ∧ 2 ≤ P.card) (hUb : U ∈ tree ∧ 2 ≤ U.card)
    (hUR : U ∪ R = P) (hD : Disjoint U R)
    (hmul : ∀ g, scope g = P → op g = 3 → ∃ a b, scope a = U ∧ scope b = R ∧
      ∀ x, val g x = val a x * val b x) :
    ((liveSet W).image (fun p : Equiv.Perm (Fin n) =>
      ((left U).image (fun i => p i), (right U).image (fun i => p i)))).card
    + ((liveSet W).image (fun p : Equiv.Perm (Fin n) =>
      (U.image (fun i => p i), R.image (fun i => p i)))).card
    ≤ (Finset.univ.filter (fun g => scope g = U ∧ op g = 2)).card
      + ((liveSet W).image (fun p : Equiv.Perm (Fin n) => U.image (fun i => p i))).card
      + (Finset.univ.filter (fun g => scope g = P ∧ op g = 3)).card := by
  have hloc := loc hbr hg
  obtain ⟨-, -, hDU, hUU⟩ := hbr U hUb
  set SU := (liveSet W).image (fun p : Equiv.Perm (Fin n) =>
      ((left U).image (fun i => p i), (right U).image (fun i => p i))) with hSU
  set SP := (liveSet W).image (fun p : Equiv.Perm (Fin n) =>
      (U.image (fun i => p i), R.image (fun i => p i))) with hSP
  set ST := (liveSet W).image (fun p : Equiv.Perm (Fin n) => U.image (fun i => p i)) with hST
  let MP : Finset (Fin n) × Finset (Fin n) → Finset (Fin m) := fun π =>
    Finset.univ.filter (fun g => scope g = P ∧ op g = 3 ∧
      (∀ x, 0 < val g x → U.image x = π.1 ∧ R.image x = π.2 ∧
        ∀ i ∈ P, ∀ j ∈ P, x i = x j → i = j) ∧ ∃ x, 0 < val g x)
  let AJ : Finset (Fin n) → Finset (Fin m) := fun J =>
    Finset.univ.filter (fun h => scope h = U ∧ op h = 2 ∧ Pure U J val h ∧ ∃ x, 0 < val h x)
  have cover : ∀ p : Equiv.Perm (Fin n), p ∈ liveSet W →
      ∃ g ∈ MP (U.image (fun i => p i), R.image (fun i => p i)), 0 < val g p := by
    intro p hp
    obtain ⟨g, hgs, hga⟩ := act_all hbr hg hne hpar hos hout hp P hP.1
    obtain ⟨h, hhs, hhop, hha⟩ := act_desc hg hP.2 p g hgs hga
    refine ⟨h, ?_, hha.1⟩
    simp only [MP, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨hhs, hhop, pmul_pure hbr hg hUR hD hmul hhs hhop hha, p, hha.1⟩
  have hch : ∀ g : Fin m, ∃ a : Fin m, scope g = P → op g = 3 → scope a = U ∧
      ∃ b, scope b = R ∧ ∀ x, val g x = val a x * val b x := by
    intro g
    by_cases h : scope g = P ∧ op g = 3
    · obtain ⟨a, b, hsa, hsb, hab⟩ := hmul g h.1 h.2
      exact ⟨a, fun _ _ => ⟨hsa, b, hsb, hab⟩⟩
    · exact ⟨g, fun h1 h2 => absurd ⟨h1, h2⟩ h⟩
  choose ch hch using hch
  have key : ∀ p : Equiv.Perm (Fin n), p ∈ liveSet W →
      (SU.filter (fun ν => ν.1 ∪ ν.2 = U.image (fun i => p i))).card ≤
      (MP (U.image (fun i => p i), R.image (fun i => p i))).card +
        (AJ (U.image (fun i => p i))).card := by
    intro p hp
    set J := U.image (fun i => p i) with hJ
    set G := (MP (J, R.image (fun i => p i))).image ch with hG
    have hGok : ∀ a ∈ G, a.val < m ∧ scope a = U ∧ Pure U J val a := by
      intro a ha
      obtain ⟨g, hgM, rfl⟩ := Finset.mem_image.mp ha
      simp only [MP, Finset.mem_filter, Finset.mem_univ, true_and] at hgM
      obtain ⟨hgs, hgop, hgpure, x0, hx0⟩ := hgM
      obtain ⟨hsa, b, hsb, hab⟩ := hch g hgs hgop
      refine ⟨(ch g).isLt, hsa, ?_⟩
      intro x hx
      have hb0 : 0 < val b x0 := (mpos (hab x0 ▸ hx0)).2
      let z : Fin n → Fin n := fun i => if i ∈ U then x i else x0 i
      have hz : 0 < val g z := by
        rw [hab, hloc (ch g) z x (fun i hi => by rw [hsa] at hi; simp [z, hi]),
          hloc b z x0 (fun i hi => by rw [hsb] at hi; simp [z, Finset.disjoint_right.mp hD hi])]
        exact Nat.mul_pos hx hb0
      obtain ⟨h1, -, h3⟩ := hgpure z hz
      have e : U.image z = U.image x :=
        Finset.image_congr (fun i hi => by simp [z, Finset.mem_coe.mp hi])
      refine ⟨e ▸ h1, fun i hi j hj hij => h3 i (hUR ▸ Finset.mem_union_left _ hi) j
        (hUR ▸ Finset.mem_union_left _ hj) (by simp [z, hi, hj, hij])⟩
    have hsub : SU.filter (fun ν => ν.1 ∪ ν.2 = J) ⊆ Sp W (left U) (right U) val G := by
      intro ν hν
      rw [Finset.mem_filter] at hν
      obtain ⟨hνS, hνJ⟩ := hν
      obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hνS
      have hqU : U.image (fun i => q i) = J := by
        rw [← hνJ, ← Finset.image_union, hUU]
      obtain ⟨r, hr⟩ := mix_perm p q U hqU
      have hrl : r ∈ liveSet W := by
        simp only [liveSet, Finset.mem_filter, Finset.mem_univ, true_and] at hp hq ⊢
        intro i
        rw [hr]
        split_ifs
        · exact hq i
        · exact hp i
      obtain ⟨g, hgM, hgpos⟩ := cover r hrl
      have hπeq : (U.image (fun i => r i), R.image (fun i => r i)) = (J, R.image (fun i => p i)) := by
        rw [← hqU]
        congr 1
        · exact Finset.image_congr (fun i hi => by simp [hr, Finset.mem_coe.mp hi])
        · exact Finset.image_congr (fun i hi => by
            simp [hr, Finset.disjoint_right.mp hD (Finset.mem_coe.mp hi)])
      rw [hπeq] at hgM
      have hgM' := hgM
      simp only [MP, Finset.mem_filter, Finset.mem_univ, true_and] at hgM'
      obtain ⟨hsa, b, hsb, hab⟩ := hch g hgM'.1 hgM'.2.1
      have hcpos : 0 < val (ch g) r := (mpos (hab r ▸ hgpos)).1
      simp only [Sp, Finset.mem_image, Finset.mem_filter]
      refine ⟨r, ⟨hrl, ch g, Finset.mem_image_of_mem _ hgM, hcpos⟩, ?_⟩
      congr 1
      · exact Finset.image_congr (fun i hi => by
          simp [hr, hUU ▸ Finset.mem_union_left _ (Finset.mem_coe.mp hi)])
      · exact Finset.image_congr (fun i hi => by
          simp [hr, hUU ▸ Finset.mem_union_right _ (Finset.mem_coe.mp hi)])
    have hc := count_aux hbr hg hUb.2 m G hGok
    have hc2 : (AddCnt scope op val U J m).card ≤ (AJ J).card :=
      Finset.card_le_card (fun h hh => by
        simp only [AddCnt, AJ, Finset.mem_filter] at hh ⊢
        exact ⟨hh.1, hh.2.2⟩)
    calc _ ≤ _ := Finset.card_le_card hsub
      _ ≤ _ := hc
      _ ≤ _ := Nat.add_le_add Finset.card_image_le hc2
  have hSUmap : ∀ ν ∈ SU, ν.1 ∪ ν.2 ∈ ST := by
    intro ν hν
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hν
    rw [← Finset.image_union, hUU]
    exact Finset.mem_image_of_mem _ hq
  have hSPmap : ∀ π ∈ SP, π.1 ∈ ST := by
    intro π hπ
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hπ
    exact Finset.mem_image_of_mem _ hq
  have e1 : SU.card = ∑ J ∈ ST, (SU.filter (fun ν => ν.1 ∪ ν.2 = J)).card :=
    Finset.card_eq_sum_card_fiberwise hSUmap
  have e2 : SP.card = ∑ J ∈ ST, (SP.filter (fun π => π.1 = J)).card :=
    Finset.card_eq_sum_card_fiberwise hSPmap
  have e3 : ∑ J ∈ ST, ∑ π ∈ SP.filter (fun π => π.1 = J), (MP π).card =
      ∑ π ∈ SP, (MP π).card :=
    Finset.sum_fiberwise_of_maps_to hSPmap _
  have hMP : ∑ π ∈ SP, (MP π).card ≤
      (Finset.univ.filter (fun g => scope g = P ∧ op g = 3)).card := by
    rw [← Finset.card_biUnion]
    · apply Finset.card_le_card
      intro g hg'
      simp only [Finset.mem_biUnion, MP, Finset.mem_filter, Finset.mem_univ, true_and] at hg' ⊢
      obtain ⟨π, -, h1, h2, -⟩ := hg'
      exact ⟨h1, h2⟩
    · intro π _ π' _ hne'
      rw [Function.onFun, Finset.disjoint_left]
      intro g h1 h2
      simp only [MP, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
      obtain ⟨-, -, hp1, x0, hx0⟩ := h1
      obtain ⟨-, -, hp2, -⟩ := h2
      apply hne'
      obtain ⟨a1, b1, -⟩ := hp1 x0 hx0
      obtain ⟨a2, b2, -⟩ := hp2 x0 hx0
      exact Prod.ext (a1.symm.trans a2) (b1.symm.trans b2)
  have hAJ : ∑ J ∈ ST, (AJ J).card ≤
      (Finset.univ.filter (fun g => scope g = U ∧ op g = 2)).card := by
    rw [← Finset.card_biUnion]
    · apply Finset.card_le_card
      intro g hg'
      simp only [Finset.mem_biUnion, AJ, Finset.mem_filter, Finset.mem_univ, true_and] at hg' ⊢
      obtain ⟨J, -, h1, h2, -⟩ := hg'
      exact ⟨h1, h2⟩
    · intro J _ J' _ hne'
      rw [Function.onFun, Finset.disjoint_left]
      intro g h1 h2
      simp only [AJ, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
      obtain ⟨-, -, hp1, x0, hx0⟩ := h1
      obtain ⟨-, -, hp2, -⟩ := h2
      exact hne' ((hp1 x0 hx0).1.symm.trans (hp2 x0 hx0).1)
  have hper : ∀ J ∈ ST, (SU.filter (fun ν => ν.1 ∪ ν.2 = J)).card +
      (SP.filter (fun π => π.1 = J)).card ≤
      (AJ J).card + 1 + ∑ π ∈ SP.filter (fun π => π.1 = J), (MP π).card := by
    intro J hJ
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hJ
    have hπ0 : (U.image (fun i => p i), R.image (fun i => p i)) ∈
        SP.filter (fun π => π.1 = U.image (fun i => p i)) :=
      Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ hp, rfl⟩
    have hk := key p hp
    rw [← Finset.add_sum_erase _ _ hπ0, ← Finset.card_erase_add_one hπ0]
    have hge : ((SP.filter (fun π => π.1 = U.image (fun i => p i))).erase
          (U.image (fun i => p i), R.image (fun i => p i))).card ≤
        ∑ π ∈ (SP.filter (fun π => π.1 = U.image (fun i => p i))).erase
          (U.image (fun i => p i), R.image (fun i => p i)), (MP π).card := by
      rw [Finset.card_eq_sum_ones]
      apply Finset.sum_le_sum
      intro π hπ
      have hπS : π ∈ SP := (Finset.mem_filter.mp (Finset.mem_of_mem_erase hπ)).1
      obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hπS
      obtain ⟨g, hgM, -⟩ := cover q hq
      exact Finset.card_pos.mpr ⟨g, hgM⟩
    linarith
  calc SU.card + SP.card
      = ∑ J ∈ ST, ((SU.filter (fun ν => ν.1 ∪ ν.2 = J)).card +
          (SP.filter (fun π => π.1 = J)).card) := by rw [e1, e2, Finset.sum_add_distrib]
    _ ≤ ∑ J ∈ ST, ((AJ J).card + 1 + ∑ π ∈ SP.filter (fun π => π.1 = J), (MP π).card) :=
        Finset.sum_le_sum hper
    _ = ∑ J ∈ ST, (AJ J).card + ST.card + ∑ π ∈ SP, (MP π).card := by
        rw [Finset.sum_add_distrib, Finset.sum_add_distrib, e3, Finset.sum_const, smul_eq_mul,
          mul_one]
    _ ≤ _ := Nat.add_le_add (Nat.add_le_add_right hAJ _) hMP

end LB

lemma fin3_cases (a : Fin 3) : a = 0 ∨ a = 1 ∨ a = 2 := by fin_cases a <;> simp

lemma f3 : (1 : Fin 3) ≠ 0 ∧ (2 : Fin 3) ≠ 0 ∧ (2 : Fin 3) ≠ 1 ∧ (1 : Fin 3) ≠ 2 ∧
    (0 : Fin 3) ≠ 2 ∧ (0 : Fin 3) ≠ 1 := by decide

section Con

variable {n : ℕ} [dec : ∀ P : Prop, Decidable P]

lemma mix_fun (p : Equiv.Perm (Fin n)) (q : Fin n → Fin n) (U : Finset (Fin n))
    (hq : ∀ i ∈ U, ∀ j ∈ U, q i = q j → i = j)
    (h : U.image q = U.image (fun i => p i)) :
    ∃ r : Equiv.Perm (Fin n), ∀ i, r i = if i ∈ U then q i else p i := by
  let f : Fin n → Fin n := fun i => if i ∈ U then q i else p i
  have hf : Function.Injective f := by
    have cross : ∀ i j, i ∈ U → j ∉ U → q i ≠ p j := by
      intro i j hi hj e
      have : q i ∈ U.image (fun i => p i) := h ▸ Finset.mem_image_of_mem _ hi
      obtain ⟨k, hk, hk2⟩ := Finset.mem_image.mp this
      rw [e] at hk2
      exact hj (p.injective hk2 ▸ hk)
    intro i j e
    by_cases hi : i ∈ U <;> by_cases hj : j ∈ U <;> simp only [f, hi, hj, if_true, if_false] at e
    · exact hq i hi j hj e
    · exact absurd e (cross i j hi hj)
    · exact absurd e.symm (cross j i hj hi)
    · exact p.injective e
  exact ⟨Equiv.ofBijective f ⟨hf, Finite.surjective_of_injective hf⟩, fun i => rfl⟩

def st (W : Fin n → Fin n → ℕ) (V : Finset (Fin n)) : Finset (Finset (Fin n)) :=
  (liveSet W).image (fun p : Equiv.Perm (Fin n) => V.image (fun i => p i))

def sp (W : Fin n → Fin n → ℕ) (left right : Finset (Fin n) → Finset (Fin n))
    (V : Finset (Fin n)) : Finset (Finset (Fin n) × Finset (Fin n)) :=
  (liveSet W).image (fun p : Equiv.Perm (Fin n) =>
    ((left V).image (fun i => p i), (right V).image (fun i => p i)))

def spS (W : Fin n → Fin n → ℕ) (left right : Finset (Fin n) → Finset (Fin n))
    (V S : Finset (Fin n)) : Finset (Finset (Fin n) × Finset (Fin n)) :=
  (sp W left right V).filter (fun π => π.1 ∪ π.2 = S)

def tv (W : Fin n → Fin n → ℕ) (V S : Finset (Fin n)) (x : Fin n → Fin n) : ℕ :=
  if (∀ i ∈ V, ∀ j ∈ V, x i = x j → i = j) ∧ V.image x = S then ∏ i ∈ V, W i (x i) else 0

lemma tv_single (W : Fin n → Fin n → ℕ) (i j : Fin n) (x : Fin n → Fin n) :
    tv W {i} {j} x = if x i = j then W i j else 0 := by
  unfold tv
  by_cases h : x i = j
  · rw [if_pos h, if_pos]
    · rw [Finset.prod_singleton, h]
    · refine ⟨fun a ha b hb _ => by rw [Finset.mem_singleton] at ha hb; rw [ha, hb], ?_⟩
      rw [Finset.image_singleton, h]
  · rw [if_neg h, if_neg]
    rintro ⟨-, h2⟩
    rw [Finset.image_singleton, Finset.singleton_inj] at h2
    exact h h2

variable {W : Fin n → Fin n → ℕ} {tree : Finset (Finset (Fin n))}
  {left right : Finset (Fin n) → Finset (Fin n)}

lemma sp_disj {V : Finset (Fin n)} (hbr : BrOK tree left right) (hV : V ∈ tree ∧ 2 ≤ V.card)
    {π : Finset (Fin n) × Finset (Fin n)} (hπ : π ∈ sp W left right V) : Disjoint π.1 π.2 := by
  obtain ⟨-, -, hD, -⟩ := hbr V hV
  obtain ⟨p, -, rfl⟩ := Finset.mem_image.mp hπ
  rw [Finset.disjoint_left]
  intro y h1 h2
  obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp h1
  obtain ⟨j, hj, hji⟩ := Finset.mem_image.mp h2
  have := p.injective hji
  subst this
  exact Finset.disjoint_left.mp hD hi hj

lemma term_eq {V S : Finset (Fin n)} (hbr : BrOK tree left right) (hV : V ∈ tree ∧ 2 ≤ V.card)
    {π : Finset (Fin n) × Finset (Fin n)} (hπ : π ∈ spS W left right V S) (x : Fin n → Fin n) :
    tv W (left V) π.1 x * tv W (right V) π.2 x =
      if ((left V).image x, (right V).image x) = π then tv W V S x else 0 := by
  obtain ⟨-, -, hD, hU⟩ := hbr V hV
  rw [spS, Finset.mem_filter] at hπ
  obtain ⟨hπ1, hπS⟩ := hπ
  have hdisj := sp_disj hbr hV hπ1
  obtain ⟨A, B⟩ := π
  simp only at hπS hdisj ⊢
  by_cases he : ((left V).image x, (right V).image x) = (A, B)
  · rw [if_pos he]
    rw [Prod.mk.injEq] at he
    obtain ⟨hA, hB⟩ := he
    have himg : V.image x = S := by rw [← hU, Finset.image_union, hA, hB, hπS]
    by_cases hinj : ∀ i ∈ V, ∀ j ∈ V, x i = x j → i = j
    · unfold tv
      rw [if_pos ⟨fun i hi j hj e => hinj i (hU ▸ Finset.mem_union_left _ hi) j
          (hU ▸ Finset.mem_union_left _ hj) e, hA⟩,
        if_pos ⟨fun i hi j hj e => hinj i (hU ▸ Finset.mem_union_right _ hi) j
          (hU ▸ Finset.mem_union_right _ hj) e, hB⟩, if_pos ⟨hinj, himg⟩,
        ← Finset.prod_union hD, hU]
    · have h0 : tv W V S x = 0 := by unfold tv; exact if_neg (fun h => hinj h.1)
      rw [h0]
      by_cases hl : ∀ i ∈ left V, ∀ j ∈ left V, x i = x j → i = j
      · by_cases hr : ∀ i ∈ right V, ∀ j ∈ right V, x i = x j → i = j
        · exfalso
          apply hinj
          intro i hi j hj e
          rw [← hU, Finset.mem_union] at hi hj
          rcases hi with hi | hi <;> rcases hj with hj | hj
          · exact hl i hi j hj e
          · exfalso
            have h1 : x i ∈ A := hA ▸ Finset.mem_image_of_mem x hi
            have h2 : x j ∈ B := hB ▸ Finset.mem_image_of_mem x hj
            rw [e] at h1
            exact Finset.disjoint_left.mp hdisj h1 h2
          · exfalso
            have h1 : x i ∈ B := hB ▸ Finset.mem_image_of_mem x hi
            have h2 : x j ∈ A := hA ▸ Finset.mem_image_of_mem x hj
            rw [e] at h1
            exact Finset.disjoint_left.mp hdisj h2 h1
          · exact hr i hi j hj e
        · rw [Nat.mul_eq_zero]; right; unfold tv; exact if_neg (fun h => hr h.1)
      · rw [Nat.mul_eq_zero]; left; unfold tv; exact if_neg (fun h => hl h.1)
  · rw [if_neg he, Nat.mul_eq_zero]
    rw [Prod.mk.injEq, not_and_or] at he
    rcases he with he | he
    · left; unfold tv; rw [if_neg (fun h => he h.2)]
    · right; unfold tv; rw [if_neg (fun h => he h.2)]

lemma sum_spS {V S : Finset (Fin n)} (hbr : BrOK tree left right) (hV : V ∈ tree ∧ 2 ≤ V.card)
    (hS : S ∈ st W V) (x : Fin n → Fin n) :
    ∑ π ∈ spS W left right V S, tv W (left V) π.1 x * tv W (right V) π.2 x = tv W V S x := by
  obtain ⟨-, -, hD, hU⟩ := hbr V hV
  rw [Finset.sum_congr rfl (fun π hπ => term_eq hbr hV hπ x), Finset.sum_ite_eq]
  split_ifs with hmem
  · rfl
  · unfold tv
    split_ifs with hc
    · by_contra hz
      apply hmem
      obtain ⟨hinj, himg⟩ := hc
      obtain ⟨p0, hp0, hS0⟩ := Finset.mem_image.mp hS
      obtain ⟨r, hr⟩ := mix_fun p0 x V hinj (by rw [himg, hS0])
      have hpos : ∀ i ∈ V, 0 < W i (x i) := fun i hi =>
        Nat.pos_of_ne_zero (fun h0 => hz (Finset.prod_eq_zero hi h0).symm)
      have hrl : r ∈ liveSet W := by
        simp only [liveSet, Finset.mem_filter, Finset.mem_univ, true_and] at hp0 ⊢
        intro i
        rw [hr]
        split_ifs with hi
        · exact hpos i hi
        · exact hp0 i
      rw [spS, Finset.mem_filter]
      refine ⟨Finset.mem_image.mpr ⟨r, hrl, ?_⟩, ?_⟩
      · congr 1
        · exact Finset.image_congr (fun i hi => by
            simp [hr, hU ▸ Finset.mem_union_left _ (Finset.mem_coe.mp hi)])
        · exact Finset.image_congr (fun i hi => by
            simp [hr, hU ▸ Finset.mem_union_right _ (Finset.mem_coe.mp hi)])
      · simp only
        rw [← Finset.image_union, hU, himg]
    · rfl

end Con

section Code

variable {n : ℕ}

def KK (n : ℕ) : ℕ := Fintype.card (Finset (Fin n) × Finset (Fin n)) + 1

abbrev Lab (n : ℕ) := Fin 3 × Finset (Fin n) × Finset (Fin n) × Finset (Fin n) × Fin (KK n)

def EE (n : ℕ) : ℕ := Fintype.card (Lab n)

lemma KK_pos : 0 < KK n := Nat.succ_pos _

lemma EE_pos : 0 < EE n := Fintype.card_pos_iff.mpr ⟨(0, ∅, ∅, ∅, ⟨0, KK_pos⟩)⟩

noncomputable def enc : Lab n ≃ Fin (EE n) := Fintype.equivFin _

def ph (ℓ : Lab n) : ℕ := if ℓ.1 = 2 then ℓ.2.2.2.2.val else 0

noncomputable def code (ℓ : Lab n) : ℕ := (ℓ.2.1.card * KK n + ph ℓ) * EE n + (enc ℓ).val

def MM (n : ℕ) : ℕ := (n + 1) * KK n * EE n

lemma ph_lt (ℓ : Lab n) : ph ℓ < KK n := by
  unfold ph
  split_ifs
  · exact ℓ.2.2.2.2.isLt
  · exact KK_pos

lemma code_lt' (ℓ : Lab n) : code ℓ < (ℓ.2.1.card + 1) * KK n * EE n := by
  unfold code
  have h1 := (enc ℓ).isLt
  have h2 := ph_lt ℓ
  calc (ℓ.2.1.card * KK n + ph ℓ) * EE n + (enc ℓ).val
      < (ℓ.2.1.card * KK n + ph ℓ) * EE n + EE n := by omega
    _ = (ℓ.2.1.card * KK n + ph ℓ + 1) * EE n := by ring
    _ ≤ (ℓ.2.1.card + 1) * KK n * EE n := by
        rw [Nat.mul_assoc (ℓ.2.1.card + 1)]
        rw [show (ℓ.2.1.card + 1) * (KK n * EE n) = (ℓ.2.1.card * KK n + KK n) * EE n by ring]
        exact Nat.mul_le_mul_right _ (by omega)

lemma code_lt_MM (ℓ : Lab n) : code ℓ < MM n := by
  have h := code_lt' ℓ
  have hc : ℓ.2.1.card ≤ n := by
    have := Finset.card_le_univ ℓ.2.1; rwa [Fintype.card_fin] at this
  unfold MM
  calc code ℓ < _ := h
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega))

lemma code_mod (ℓ : Lab n) : code ℓ % EE n = (enc ℓ).val := by
  unfold code
  rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (enc ℓ).isLt]

lemma code_lt_code {ℓ1 ℓ2 : Lab n}
    (h : ℓ1.2.1.card * KK n + ph ℓ1 < ℓ2.2.1.card * KK n + ph ℓ2) : code ℓ1 < code ℓ2 := by
  unfold code
  have h1 := (enc ℓ1).isLt
  calc (ℓ1.2.1.card * KK n + ph ℓ1) * EE n + (enc ℓ1).val
      < (ℓ1.2.1.card * KK n + ph ℓ1 + 1) * EE n := by
        rw [Nat.add_mul (ℓ1.2.1.card * KK n + ph ℓ1) 1, Nat.one_mul]; omega
    _ ≤ (ℓ2.2.1.card * KK n + ph ℓ2) * EE n := Nat.mul_le_mul_right _ h
    _ ≤ _ := Nat.le_add_right _ _

lemma code_lt_of_card {ℓ1 ℓ2 : Lab n} (h : ℓ1.2.1.card < ℓ2.2.1.card) : code ℓ1 < code ℓ2 := by
  apply code_lt_code
  have h1 := ph_lt ℓ1
  calc ℓ1.2.1.card * KK n + ph ℓ1 < ℓ1.2.1.card * KK n + KK n := by omega
    _ = (ℓ1.2.1.card + 1) * KK n := by ring
    _ ≤ ℓ2.2.1.card * KK n := Nat.mul_le_mul_right _ h
    _ ≤ _ := Nat.le_add_right _ _

noncomputable def lab (g : Fin (MM n)) : Lab n := enc.symm ⟨g.val % EE n, Nat.mod_lt _ EE_pos⟩

noncomputable def gt (ℓ : Lab n) : Fin (MM n) := ⟨code ℓ, code_lt_MM ℓ⟩

lemma lab_gt (ℓ : Lab n) : lab (gt ℓ) = ℓ := by
  unfold lab gt
  simp only [code_mod, Fin.eta, Equiv.symm_apply_apply]

lemma ph_one {ℓ : Lab n} (h : ℓ.1 = 1) : ph ℓ = 0 := by
  unfold ph; rw [if_neg]; rw [h]; decide

lemma ph_two {ℓ : Lab n} (h : ℓ.1 = 2) : ph ℓ = ℓ.2.2.2.2.val := by
  unfold ph; rw [if_pos h]

lemma sub_facts {s : ℕ} (hpos : 1 ≤ s) (h1 : s ≠ 1) : 1 ≤ s - 1 ∧ s - 1 + 1 ≤ s := by omega

lemma k_facts {k s : ℕ} (hk1 : 1 ≤ k) (hk2 : k + 1 ≤ s) (h : k ≠ 1) :
    1 ≤ k - 1 ∧ k - 1 + 1 ≤ s ∧ k - 1 < k ∧ k - 1 + 1 = k := by omega

lemma k_lt {k s : ℕ} (hk2 : k + 1 ≤ s) : k < s := by omega

end Code

section Circ

variable {n : ℕ} [dec : ∀ P : Prop, Decidable P]

noncomputable def sg (W : Fin n → Fin n → ℕ) (left right : Finset (Fin n) → Finset (Fin n))
    (V S : Finset (Fin n)) (t : ℕ) : Finset (Fin n) × Finset (Fin n) :=
  if h : t < (spS W left right V S).card then ((spS W left right V S).equivFin.symm ⟨t, h⟩).1
  else (∅, ∅)

lemma spS_card_lt {W : Fin n → Fin n → ℕ} {left right : Finset (Fin n) → Finset (Fin n)}
    {V S : Finset (Fin n)} : (spS W left right V S).card < KK n :=
  Nat.lt_succ_of_le (Finset.card_le_univ _)

noncomputable def top (W : Fin n → Fin n → ℕ) (left right : Finset (Fin n) → Finset (Fin n))
    (V S : Finset (Fin n)) : Lab n :=
  if 2 ≤ V.card then
    (if (spS W left right V S).card = 1 then
      (1, V, (sg W left right V S 0).1, (sg W left right V S 0).2, ⟨0, KK_pos⟩)
     else (2, V, S, ∅, ⟨(spS W left right V S).card - 1,
       lt_of_le_of_lt (Nat.sub_le _ _) spS_card_lt⟩))
  else (0, V, S, ∅, ⟨0, KK_pos⟩)

noncomputable def term (W : Fin n → Fin n → ℕ) (left right : Finset (Fin n) → Finset (Fin n))
    (V S : Finset (Fin n)) (t : ℕ) (x : Fin n → Fin n) : ℕ :=
  tv W (left V) (sg W left right V S t).1 x * tv W (right V) (sg W left right V S t).2 x

noncomputable def lval (W : Fin n → Fin n → ℕ) (left right : Finset (Fin n) → Finset (Fin n))
    (ℓ : Lab n) (x : Fin n → Fin n) : ℕ :=
  if ℓ.1 = 0 then tv W ℓ.2.1 ℓ.2.2.1 x
  else if ℓ.1 = 1 then tv W (left ℓ.2.1) ℓ.2.2.1 x * tv W (right ℓ.2.1) ℓ.2.2.2.1 x
  else ∑ t ∈ Finset.range (ℓ.2.2.2.2.val + 1), term W left right ℓ.2.1 ℓ.2.2.1 t x

def lop (ℓ : Lab n) : Fin 4 := if ℓ.1 = 0 then 1 else if ℓ.1 = 1 then 3 else 2

def LabOK (W : Fin n → Fin n → ℕ) (tree : Finset (Finset (Fin n)))
    (left right : Finset (Fin n) → Finset (Fin n)) (ℓ : Lab n) : Prop :=
  (ℓ.1 = 0 ∧ ℓ.2.1 ∈ tree ∧ ¬ 2 ≤ ℓ.2.1.card ∧ ℓ.2.2.1 ∈ st W ℓ.2.1 ∧ ℓ.2.2.2.1 = ∅ ∧
    ℓ.2.2.2.2.val = 0) ∨
  (ℓ.1 = 1 ∧ (ℓ.2.1 ∈ tree ∧ 2 ≤ ℓ.2.1.card) ∧ (ℓ.2.2.1, ℓ.2.2.2.1) ∈ sp W left right ℓ.2.1 ∧
    ℓ.2.2.2.2.val = 0) ∨
  (ℓ.1 = 2 ∧ (ℓ.2.1 ∈ tree ∧ 2 ≤ ℓ.2.1.card) ∧ ℓ.2.2.1 ∈ st W ℓ.2.1 ∧ ℓ.2.2.2.1 = ∅ ∧
    1 ≤ ℓ.2.2.2.2.val ∧ ℓ.2.2.2.2.val + 1 ≤ (spS W left right ℓ.2.1 ℓ.2.2.1).card)

def valid (W : Fin n → Fin n → ℕ) (tree : Finset (Finset (Fin n)))
    (left right : Finset (Fin n) → Finset (Fin n)) (g : Fin (MM n)) : Prop :=
  LabOK W tree left right (lab g) ∧ code (lab g) = g.val

noncomputable def gscope (W : Fin n → Fin n → ℕ) (tree : Finset (Finset (Fin n)))
    (left right : Finset (Fin n) → Finset (Fin n)) (g : Fin (MM n)) : Finset (Fin n) :=
  if valid W tree left right g then (lab g).2.1 else Finset.univ

noncomputable def gop (W : Fin n → Fin n → ℕ) (tree : Finset (Finset (Fin n)))
    (left right : Finset (Fin n) → Finset (Fin n)) (g : Fin (MM n)) : Fin 4 :=
  if valid W tree left right g then lop (lab g) else 0

noncomputable def gval (W : Fin n → Fin n → ℕ) (tree : Finset (Finset (Fin n)))
    (left right : Finset (Fin n) → Finset (Fin n)) (g : Fin (MM n)) (x : Fin n → Fin n) : ℕ :=
  if valid W tree left right g then lval W left right (lab g) x else 0

variable {W : Fin n → Fin n → ℕ} {tree : Finset (Finset (Fin n))}
  {left right : Finset (Fin n) → Finset (Fin n)}

lemma valid_gt {ℓ : Lab n} (h : LabOK W tree left right ℓ) : valid W tree left right (gt ℓ) := by
  refine ⟨by rw [lab_gt]; exact h, by rw [lab_gt]; rfl⟩

lemma valid_eq {g : Fin (MM n)} (h : valid W tree left right g) : g = gt (lab g) :=
  Fin.ext h.2.symm

lemma gscope_gt {ℓ : Lab n} (h : LabOK W tree left right ℓ) :
    gscope W tree left right (gt ℓ) = ℓ.2.1 := by
  rw [gscope, if_pos (valid_gt h), lab_gt]

lemma gop_gt {ℓ : Lab n} (h : LabOK W tree left right ℓ) :
    gop W tree left right (gt ℓ) = lop ℓ := by
  rw [gop, if_pos (valid_gt h), lab_gt]

lemma gval_gt {ℓ : Lab n} (h : LabOK W tree left right ℓ) (x : Fin n → Fin n) :
    gval W tree left right (gt ℓ) x = lval W left right ℓ x := by
  rw [gval, if_pos (valid_gt h), lab_gt]

lemma sg_mem {V S : Finset (Fin n)} {t : ℕ} (ht : t < (spS W left right V S).card) :
    sg W left right V S t ∈ spS W left right V S := by
  rw [sg, dif_pos ht]
  exact Finset.coe_mem _

lemma sum_sg (V S : Finset (Fin n)) (f : Finset (Fin n) × Finset (Fin n) → ℕ) :
    ∑ t ∈ Finset.range (spS W left right V S).card, f (sg W left right V S t) =
      ∑ π ∈ spS W left right V S, f π := by
  rw [Finset.sum_range]
  have : ∀ i : Fin (spS W left right V S).card,
      sg W left right V S i = ((spS W left right V S).equivFin.symm i).1 := fun i => by
    rw [sg, dif_pos i.isLt]
  simp_rw [this]
  rw [Equiv.sum_comp (spS W left right V S).equivFin.symm (fun π => f π.1),
    Finset.sum_coe_sort]

lemma spS_pos (hbr : BrOK tree left right) {V S : Finset (Fin n)} (hV : V ∈ tree ∧ 2 ≤ V.card)
    (hS : S ∈ st W V) : 1 ≤ (spS W left right V S).card := by
  obtain ⟨-, -, -, hU⟩ := hbr V hV
  obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hS
  apply Finset.card_pos.mpr
  refine ⟨((left V).image (fun i => p i), (right V).image (fun i => p i)), ?_⟩
  rw [spS, Finset.mem_filter]
  refine ⟨Finset.mem_image_of_mem _ hp, ?_⟩
  simp only
  rw [← Finset.image_union, hU]

lemma spS_sub {V S : Finset (Fin n)} {π : Finset (Fin n) × Finset (Fin n)}
    (h : π ∈ spS W left right V S) : π ∈ sp W left right V := (Finset.mem_filter.mp h).1

lemma top_V (V S : Finset (Fin n)) : (top W left right V S).2.1 = V := by
  unfold top
  split_ifs <;> rfl

lemma top_ok (hbr : BrOK tree left right) {V S : Finset (Fin n)} (hV : V ∈ tree)
    (hS : S ∈ st W V) : LabOK W tree left right (top W left right V S) := by
  unfold top
  by_cases hb : 2 ≤ V.card
  · have hpos := spS_pos hbr ⟨hV, hb⟩ hS
    rw [if_pos hb]
    by_cases h1 : (spS W left right V S).card = 1
    · rw [if_pos h1]
      right; left
      exact ⟨rfl, ⟨hV, hb⟩, spS_sub (sg_mem (by rw [h1]; exact Nat.one_pos)), rfl⟩
    · rw [if_neg h1]
      right; right
      refine ⟨rfl, ⟨hV, hb⟩, hS, rfl, ?_, ?_⟩
      · exact (sub_facts hpos h1).1
      · exact (sub_facts hpos h1).2
  · rw [if_neg hb]
    left
    exact ⟨rfl, hV, hb, hS, rfl, rfl⟩

lemma top_val (hbr : BrOK tree left right) {V S : Finset (Fin n)} (hV : V ∈ tree)
    (hS : S ∈ st W V) (x : Fin n → Fin n) : lval W left right (top W left right V S) x = tv W V S x := by
  unfold top
  by_cases hb : 2 ≤ V.card
  · have hpos := spS_pos hbr ⟨hV, hb⟩ hS
    have hsum := sum_spS hbr ⟨hV, hb⟩ hS x
    rw [← sum_sg V S (fun π => tv W (left V) π.1 x * tv W (right V) π.2 x)] at hsum
    rw [if_pos hb]
    by_cases h1 : (spS W left right V S).card = 1
    · rw [if_pos h1, lval, if_neg f3.1, if_pos rfl, ← hsum, h1, Finset.sum_range_one]
    · rw [if_neg h1, lval, if_neg f3.2.1, if_neg f3.2.2.1, ← hsum]
      simp only
      rw [Nat.sub_add_cancel hpos]
      rfl
  · rw [if_neg hb, lval, if_pos rfl]

end Circ

section Build

variable {n : ℕ} [dec : ∀ P : Prop, Decidable P]
variable {W : Fin n → Fin n → ℕ} {tree : Finset (Finset (Fin n))}
  {left right : Finset (Fin n) → Finset (Fin n)}

lemma lab_ext {ℓ1 ℓ2 : Lab n} (h1 : ℓ1.1 = ℓ2.1) (h2 : ℓ1.2.1 = ℓ2.2.1) (h3 : ℓ1.2.2.1 = ℓ2.2.2.1)
    (h4 : ℓ1.2.2.2.1 = ℓ2.2.2.2.1) (h5 : ℓ1.2.2.2.2.val = ℓ2.2.2.2.2.val) : ℓ1 = ℓ2 :=
  Prod.ext h1 (Prod.ext h2 (Prod.ext h3 (Prod.ext h4 (Fin.ext h5))))

lemma lop_three {ℓ : Lab n} (h : lop ℓ = 3) : ℓ.1 = 1 := by
  unfold lop at h
  rcases fin3_cases ℓ.1 with e | e | e
  · rw [if_pos e] at h; exact absurd h f4.2.2.2.2.2.2.2.2.1
  · exact e
  · rw [if_neg (e ▸ f3.2.1), if_neg (e ▸ f3.2.2.1)] at h; exact absurd h f4.2.2.2.2.2.1

lemma lop_two {ℓ : Lab n} (h : lop ℓ = 2) : ℓ.1 = 2 := by
  unfold lop at h
  rcases fin3_cases ℓ.1 with e | e | e
  · rw [if_pos e] at h; exact absurd h f4.2.2.2.2.2.2.2.1
  · rw [if_neg (e ▸ f3.1), if_pos e] at h; exact absurd h f4.2.2.1
  · exact e

lemma card_child (hbr : BrOK tree left right) (hne : ∀ V ∈ tree, V.Nonempty)
    {V : Finset (Fin n)} (hV : V ∈ tree ∧ 2 ≤ V.card) :
    (left V).card < V.card ∧ (right V).card < V.card := by
  obtain ⟨hl, hr, hD, hU⟩ := hbr V hV
  have e : V.card = (left V).card + (right V).card := by
    rw [← Finset.card_union_of_disjoint hD, hU]
  have h1 := Finset.card_pos.mpr (hne _ hl)
  have h2 := Finset.card_pos.mpr (hne _ hr)
  rw [e]
  exact ⟨Nat.lt_add_of_pos_right h2, Nat.lt_add_of_pos_left h1⟩

lemma gate_ok (hbr : BrOK tree left right) (hne : ∀ V ∈ tree, V.Nonempty) :
    GateOK W tree left right (gscope W tree left right) (gop W tree left right)
      (gval W tree left right) := by
  intro g
  by_cases hv : valid W tree left right g
  swap
  · left
    exact ⟨by rw [gop, if_neg hv], fun x => by rw [gval, if_neg hv]⟩
  have hg : g = gt (lab g) := valid_eq hv
  have hok := hv.1
  have hsc : gscope W tree left right g = (lab g).2.1 := by rw [gscope, if_pos hv]
  have hop : gop W tree left right g = lop (lab g) := by rw [gop, if_pos hv]
  have hval : ∀ x, gval W tree left right g x = lval W left right (lab g) x := fun x => by
    rw [gval, if_pos hv]
  rcases hok with ⟨h0, hVt, hnb, hS, -, -⟩ | ⟨h1, hVb, hAB, -⟩ | ⟨h2, hVb, hS, -, hk1, hk2⟩
  · right; left
    refine ⟨by rw [hop, lop, if_pos h0], ?_⟩
    have hc1 : (lab g).2.1.card = 1 := by
      have := Finset.card_pos.mpr (hne _ hVt)
      push_neg at hnb
      exact le_antisymm (Nat.lt_succ_iff.mp hnb) this
    obtain ⟨i, hi⟩ := Finset.card_eq_one.mp hc1
    obtain ⟨p, -, hpS⟩ := Finset.mem_image.mp hS
    refine ⟨i, p i, by rw [hsc, hi], fun x => ?_⟩
    rw [hval, lval, if_pos h0, ← hpS, hi, Finset.image_singleton, tv_single]
  · right; right; right
    obtain ⟨hLt, hRt, hD, hU⟩ := hbr _ hVb
    obtain ⟨p, hp, hpAB⟩ := Finset.mem_image.mp hAB
    rw [Prod.mk.injEq] at hpAB
    have hA : (lab g).2.2.1 ∈ st W (left (lab g).2.1) :=
      Finset.mem_image.mpr ⟨p, hp, hpAB.1⟩
    have hB : (lab g).2.2.2.1 ∈ st W (right (lab g).2.1) :=
      Finset.mem_image.mpr ⟨p, hp, hpAB.2⟩
    have okA := top_ok hbr hLt hA
    have okB := top_ok hbr hRt hB
    have hcc := card_child hbr hne hVb
    refine ⟨by rw [hop, lop, if_neg (h1 ▸ f3.1), if_pos h1], by rw [hsc]; exact hVb,
      gt (top W left right (left (lab g).2.1) (lab g).2.2.1),
      gt (top W left right (right (lab g).2.1) (lab g).2.2.2.1), ?_, ?_, ?_, ?_, ?_⟩
    · rw [hg, lab_gt, Fin.lt_def]
      show code _ < code _
      apply code_lt_of_card
      rw [top_V]; exact hcc.1
    · rw [hg, lab_gt, Fin.lt_def]
      show code _ < code _
      apply code_lt_of_card
      rw [top_V]; exact hcc.2
    · rw [gscope_gt okA, top_V, hsc]
    · rw [gscope_gt okB, top_V, hsc]
    · intro x
      rw [hval, gval_gt okA, gval_gt okB, top_val hbr hLt hA, top_val hbr hRt hB, lval,
        if_neg (h1 ▸ f3.1), if_pos h1]
  · right; right; left
    refine ⟨by rw [hop, lop, if_neg (h2 ▸ f3.2.1), if_neg (h2 ▸ f3.2.2.1)], ?_⟩
    set V := (lab g).2.1 with hVdef
    set S := (lab g).2.2.1 with hSdef
    set k := (lab g).2.2.2.2.val with hkdef
    have hph : ph (lab g) = k := ph_two h2
    let cur : Lab n := (1, V, (sg W left right V S k).1, (sg W left right V S k).2, ⟨0, KK_pos⟩)
    have okc : LabOK W tree left right cur := by
      right; left
      exact ⟨rfl, hVb, spS_sub (sg_mem (k_lt hk2)), rfl⟩
    have hcur : ∀ x, lval W left right cur x = term W left right V S k x := fun x => by
      rw [lval, if_neg f3.1, if_pos rfl]; rfl
    have hcur_lt : code cur < code (lab g) := by
      apply code_lt_code
      rw [hph, ph_one rfl]
      exact Nat.add_lt_add_left (Nat.lt_of_lt_of_le Nat.zero_lt_one hk1) _
    have hgl : ∀ x, lval W left right (lab g) x =
        ∑ t ∈ Finset.range k, term W left right V S t x + term W left right V S k x := by
      intro x
      rw [lval, if_neg (h2 ▸ f3.2.1), if_neg (h2 ▸ f3.2.2.1), Finset.sum_range_succ]
    by_cases hk : k = 1
    · let prv : Lab n := (1, V, (sg W left right V S 0).1, (sg W left right V S 0).2,
        ⟨0, KK_pos⟩)
      have okp : LabOK W tree left right prv := by
        right; left
        exact ⟨rfl, hVb, spS_sub (sg_mem (lt_of_le_of_lt (Nat.zero_le _) (k_lt hk2))), rfl⟩
      have hprv : ∀ x, lval W left right prv x = term W left right V S 0 x := fun x => by
        rw [lval, if_neg f3.1, if_pos rfl]; rfl
      have hp_lt : code prv < code (lab g) := by
        apply code_lt_code
        rw [hph, ph_one rfl]
        exact Nat.add_lt_add_left (Nat.lt_of_lt_of_le Nat.zero_lt_one hk1) _
      refine ⟨gt prv, gt cur, by rw [hg, Fin.lt_def]; exact hp_lt,
        by rw [hg, Fin.lt_def]; exact hcur_lt, by rw [gscope_gt okp, hsc],
        by rw [gscope_gt okc, hsc], fun x => ?_⟩
      rw [hval, gval_gt okp, gval_gt okc, hgl, hprv, hcur, hk, Finset.sum_range_one]
    · obtain ⟨f1, f2, f3', f4'⟩ := k_facts hk1 hk2 hk
      let prv : Lab n := (2, V, S, ∅, ⟨k - 1, lt_of_le_of_lt (Nat.sub_le _ _) (lab g).2.2.2.2.isLt⟩)
      have okp : LabOK W tree left right prv := by
        right; right
        exact ⟨rfl, hVb, hS, rfl, f1, f2⟩
      have hprv : ∀ x, lval W left right prv x = ∑ t ∈ Finset.range k, term W left right V S t x :=
        fun x => by
          rw [lval, if_neg f3.2.1, if_neg f3.2.2.1]
          show ∑ t ∈ Finset.range (k - 1 + 1), _ = _
          rw [f4']
      have hp_lt : code prv < code (lab g) := by
        apply code_lt_code
        rw [hph, ph_two rfl]
        exact Nat.add_lt_add_left f3' _
      refine ⟨gt prv, gt cur, by rw [hg, Fin.lt_def]; exact hp_lt,
        by rw [hg, Fin.lt_def]; exact hcur_lt, by rw [gscope_gt okp, hsc],
        by rw [gscope_gt okc, hsc], fun x => ?_⟩
      rw [hval, gval_gt okp, gval_gt okc, hgl, hprv, hcur]

lemma valid_of_op {g : Fin (MM n)} {o : Fin 4} (ho : gop W tree left right g = o) (h0 : o ≠ 0) :
    valid W tree left right g := by
  by_contra hv
  rw [gop, if_neg hv] at ho
  exact h0 ho.symm

lemma mul_count (hbr : BrOK tree left right) {U : Finset (Fin n)} (hU : U ∈ tree ∧ 2 ≤ U.card) :
    (Finset.univ.filter (fun g => gscope W tree left right g = U ∧
      gop W tree left right g = 3)).card = (sp W left right U).card := by
  have info : ∀ g, gscope W tree left right g = U → gop W tree left right g = 3 →
      valid W tree left right g ∧ (lab g).1 = 1 ∧ (lab g).2.1 = U ∧
      ((lab g).2.2.1, (lab g).2.2.2.1) ∈ sp W left right U ∧ (lab g).2.2.2.2.val = 0 := by
    intro g hs ho
    have hv := valid_of_op ho f4.1
    rw [gop, if_pos hv] at ho
    rw [gscope, if_pos hv] at hs
    have h1 := lop_three ho
    rcases hv.1 with ⟨h0, -⟩ | ⟨-, -, hAB, hk⟩ | ⟨h2, -⟩
    · rw [h1] at h0; exact absurd h0 f3.1
    · rw [hs] at hAB; exact ⟨hv, h1, hs, hAB, hk⟩
    · rw [h1] at h2; exact absurd h2 f3.2.2.2.1
  apply Finset.card_bij (fun g _ => ((lab g).2.2.1, (lab g).2.2.2.1))
  · intro g hg
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hg
    exact (info g hg.1 hg.2).2.2.2.1
  · intro g1 hg1 g2 hg2 he
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hg1 hg2
    obtain ⟨hv1, a1, b1, -, d1⟩ := info g1 hg1.1 hg1.2
    obtain ⟨hv2, a2, b2, -, d2⟩ := info g2 hg2.1 hg2.2
    rw [Prod.mk.injEq] at he
    rw [valid_eq hv1, valid_eq hv2,
      lab_ext (a1.trans a2.symm) (b1.trans b2.symm) he.1 he.2 (d1.trans d2.symm)]
  · intro π hπ
    let ℓ : Lab n := (1, U, π.1, π.2, ⟨0, KK_pos⟩)
    have ok : LabOK W tree left right ℓ := Or.inr (Or.inl ⟨rfl, hU, hπ, rfl⟩)
    refine ⟨gt ℓ, ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨gscope_gt ok, by rw [gop_gt ok, lop, if_neg f3.1, if_pos rfl]⟩
    · simp only [lab_gt, ℓ]

lemma add_count (hbr : BrOK tree left right) {U : Finset (Fin n)} (hU : U ∈ tree ∧ 2 ≤ U.card) :
    (Finset.univ.filter (fun g => gscope W tree left right g = U ∧
      gop W tree left right g = 2)).card + (st W U).card = (sp W left right U).card := by
  have info : ∀ g, gscope W tree left right g = U → gop W tree left right g = 2 →
      valid W tree left right g ∧ (lab g).1 = 2 ∧ (lab g).2.1 = U ∧
      (lab g).2.2.1 ∈ st W U ∧ (lab g).2.2.2.1 = ∅ ∧ 1 ≤ (lab g).2.2.2.2.val ∧
      (lab g).2.2.2.2.val + 1 ≤ (spS W left right U (lab g).2.2.1).card := by
    intro g hs ho
    have hv := valid_of_op ho f4.2.2.2.1
    rw [gop, if_pos hv] at ho
    rw [gscope, if_pos hv] at hs
    have h2 := lop_two ho
    rcases hv.1 with ⟨h0, -⟩ | ⟨h1, -⟩ | ⟨-, -, hS, hB, hk1, hk2⟩
    · rw [h2] at h0; exact absurd h0 f3.2.1
    · rw [h2] at h1; exact absurd h1 f3.2.2.1
    · rw [hs] at hS hk2; exact ⟨hv, h2, hs, hS, hB, hk1, hk2⟩
  have e1 : (Finset.univ.filter (fun g => gscope W tree left right g = U ∧
      gop W tree left right g = 2)).card =
      ((st W U).sigma (fun S => Finset.Ico 1 (spS W left right U S).card)).card := by
    apply Finset.card_bij (fun g _ => (⟨(lab g).2.2.1, (lab g).2.2.2.2.val⟩ :
      Σ _ : Finset (Fin n), ℕ))
    · intro g hg
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hg
      obtain ⟨-, -, -, hS, -, hk1, hk2⟩ := info g hg.1 hg.2
      rw [Finset.mem_sigma, Finset.mem_Ico]
      exact ⟨hS, hk1, k_lt hk2⟩
    · intro g1 hg1 g2 hg2 he
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hg1 hg2
      obtain ⟨hv1, a1, b1, -, c1, -, -⟩ := info g1 hg1.1 hg1.2
      obtain ⟨hv2, a2, b2, -, c2, -, -⟩ := info g2 hg2.1 hg2.2
      rw [Sigma.mk.inj_iff] at he
      rw [valid_eq hv1, valid_eq hv2,
        lab_ext (a1.trans a2.symm) (b1.trans b2.symm) he.1 (c1.trans c2.symm) (eq_of_heq he.2)]
    · intro q hq
      obtain ⟨S, k⟩ := q
      rw [Finset.mem_sigma, Finset.mem_Ico] at hq
      obtain ⟨hS, hk1, hk2⟩ := hq
      let ℓ : Lab n := (2, U, S, ∅, ⟨k, lt_trans hk2 spS_card_lt⟩)
      have ok : LabOK W tree left right ℓ :=
        Or.inr (Or.inr ⟨rfl, hU, hS, rfl, hk1, Nat.succ_le_of_lt hk2⟩)
      refine ⟨gt ℓ, ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨gscope_gt ok, by rw [gop_gt ok, lop, if_neg f3.2.1, if_neg f3.2.2.1]⟩
      · simp only [lab_gt, ℓ]
  have hmap : ∀ π ∈ sp W left right U, π.1 ∪ π.2 ∈ st W U := by
    obtain ⟨-, -, -, hUU⟩ := hbr U hU
    intro π hπ
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hπ
    simp only
    rw [← Finset.image_union, hUU]
    exact Finset.mem_image_of_mem _ hq
  rw [e1, Finset.card_sigma, Finset.card_eq_sum_card_fiberwise hmap,
    Finset.card_eq_sum_ones (st W U), ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro S hS
  rw [Nat.card_Ico, Nat.sub_add_cancel (spS_pos hbr hU hS)]
  rfl

lemma tv_univ (x : Fin n → Fin n) : tv W Finset.univ Finset.univ x = Fv W x := by
  unfold tv Fv
  by_cases hi : Function.Injective x
  · rw [if_pos ⟨fun i _ j _ e => hi e, univ_image_inj hi⟩, if_pos hi]
  · rw [if_neg (fun h => hi (fun i j e => h.1 i (Finset.mem_univ _) j (Finset.mem_univ _) e)),
      if_neg hi]

lemma construct (hbr : BrOK tree left right) (hne : ∀ V ∈ tree, V.Nonempty)
    (hroot : Finset.univ ∈ tree) (hlive : (liveSet W).Nonempty) :
    ∃ (m : ℕ) (scope : Fin m → Finset (Fin n)) (op : Fin m → Fin 4)
      (val : Fin m → (Fin n → Fin n) → ℕ) (out : Fin m),
      (∀ g, scope g ∈ tree) ∧ scope out = Finset.univ ∧ (∀ x, val out x = Fv W x) ∧
      GateOK W tree left right scope op val ∧
      ∀ U, (U ∈ tree ∧ 2 ≤ U.card) →
        (Finset.univ.filter (fun g => scope g = U ∧ op g = 3)).card = (sp W left right U).card ∧
        (Finset.univ.filter (fun g => scope g = U ∧ op g = 2)).card + (st W U).card =
          (sp W left right U).card := by
  have hSroot : Finset.univ ∈ st W Finset.univ := by
    obtain ⟨p, hp⟩ := hlive
    exact Finset.mem_image.mpr ⟨p, hp, univ_image_inj (x := fun i => p i) p.injective⟩
  have okr := top_ok hbr hroot hSroot
  refine ⟨MM n, gscope W tree left right, gop W tree left right, gval W tree left right,
    gt (top W left right Finset.univ Finset.univ), ?_, ?_, ?_, gate_ok hbr hne,
    fun U hU => ⟨mul_count hbr hU, add_count hbr hU⟩⟩
  · intro g
    unfold gscope
    split_ifs with hv
    · rcases hv.1 with h | h | h
      · exact h.2.1
      · exact h.2.1.1
      · exact h.2.1.1
    · exact hroot
  · rw [gscope_gt okr, top_V]
  · intro x
    rw [gval_gt okr, top_val hbr hroot hSroot x, tv_univ]

end Build

end PEqualNP.Outside.L_lib_1606

theorem PEqualNP.Outside.L_lib_1606 :
letI : ∀ P : Prop, Decidable P := Classical.propDecidable
∀ (n : Nat) (W : Fin n → Fin n → Nat), 0 < n →
  let RowSet := Finset (Fin n)
  ∀ (tree : Finset RowSet) (left right : RowSet → RowSet),
    let root : RowSet := Finset.univ
    let branch := fun U : RowSet => U ∈ tree ∧ 2 ≤ U.card
    root ∈ tree → (∀ U ∈ tree, U.Nonempty) →
    (∀ U, branch U → left U ∈ tree ∧ right U ∈ tree ∧
      Disjoint (left U) (right U) ∧ left U ∪ right U = U) →
    (∀ U ∈ tree, U ≠ root → ∃! P, branch P ∧ (left P = U ∨ right P = U)) →
    let live := Finset.univ.filter (fun p : Equiv.Perm (Fin n) => ∀ i, 0 < W i (p i))
    live.Nonempty →
    let splits := fun U : RowSet => (live.image (fun p =>
      ((left U).image (fun i => p i), (right U).image (fun i => p i)))).card
    let states := fun U : RowSet => (live.image (fun p => U.image (fun i => p i))).card
    let realizes := fun (mulCount addCount : RowSet → Nat) =>
      ∃ (m : Nat) (scope : Fin m → RowSet) (op : Fin m → Fin 4)
        (val : Fin m → (Fin n → Fin n) → Nat) (out : Fin m),
        (∀ g, scope g ∈ tree) ∧ scope out = root ∧
        (∀ x, val out x = if Function.Injective x then ∏ i, W i (x i) else 0) ∧
        (∀ g, (op g = 0 ∧ ∀ x, val g x = 0) ∨
          (op g = 1 ∧ ∃ i j, scope g = {i} ∧
            ∀ x, val g x = if x i = j then W i j else 0) ∨
          (op g = 2 ∧ ∃ a b, a < g ∧ b < g ∧ scope a = scope g ∧ scope b = scope g ∧
            ∀ x, val g x = val a x + val b x) ∨
          (op g = 3 ∧ branch (scope g) ∧ ∃ a b, a < g ∧ b < g ∧
            scope a = left (scope g) ∧ scope b = right (scope g) ∧
            ∀ x, val g x = val a x * val b x)) ∧
        ∀ U, mulCount U = (Finset.univ.filter (fun g => scope g = U ∧ op g = 3)).card ∧
          addCount U = (Finset.univ.filter (fun g => scope g = U ∧ op g = 2)).card
    (∀ M A, realizes M A →
      (branch root → splits root ≤ A root + 1) ∧
      ∀ U P, branch U → branch P → (left P = U ∨ right P = U) →
        splits U + splits P ≤ A U + states U + M P) ∧
    ∃ M A, realizes M A ∧ ∀ U, branch U →
      M U = splits U ∧ A U + states U = splits U := by
  letI : ∀ P : Prop, Decidable P := Classical.propDecidable
  intro n W hn RowSet tree left right root branch hroot hne hbr hpar live hlive splits states
    realizes
  have hbr' : PEqualNP.Outside.L_lib_1606.BrOK tree left right := hbr
  have hpar' : ∀ V ∈ tree, V ≠ Finset.univ → ∃ Q, (Q ∈ tree ∧ 2 ≤ Q.card) ∧
      (left Q = V ∨ right Q = V) := fun V hV hV' => (hpar V hV hV').exists
  refine ⟨?_, ?_⟩
  · intro M A hreal
    obtain ⟨m, scope, op, val, out, hsc, hos, hout, hgate, hcnt⟩ := hreal
    have hg' : PEqualNP.Outside.L_lib_1606.GateOK W tree left right scope op val := hgate
    have hout' : ∀ x, val out x = PEqualNP.Outside.L_lib_1606.Fv W x := hout
    refine ⟨fun hb => ?_, fun U P hU hP hUP => ?_⟩
    · rw [(hcnt root).2]
      exact PEqualNP.Outside.L_lib_1606.root_bound hbr' hg' hos hout' hb.2
    · rw [(hcnt U).2, (hcnt P).1]
      obtain ⟨-, -, hD, hUn⟩ := hbr P hP
      rcases hUP with hl | hr
      · subst hl
        have hmul : ∀ g, scope g = P → op g = 3 → ∃ a b, scope a = left P ∧ scope b = right P ∧
            ∀ x, val g x = val a x * val b x := by
          intro g hs ho
          rcases hgate g with ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨-, -, a, b, -, -, hsa, hsb, hab⟩
          · rw [ho] at h; exact absurd h PEqualNP.Outside.L_lib_1606.f4.1
          · rw [ho] at h; exact absurd h PEqualNP.Outside.L_lib_1606.f4.2.1
          · rw [ho] at h; exact absurd h PEqualNP.Outside.L_lib_1606.f4.2.2.1
          · rw [hs] at hsa hsb
            exact ⟨a, b, hsa, hsb, hab⟩
        exact PEqualNP.Outside.L_lib_1606.main2 hbr' hg' hne hpar' hos hout' hP hU hUn hD hmul
      · subst hr
        have hmul : ∀ g, scope g = P → op g = 3 → ∃ a b, scope a = right P ∧ scope b = left P ∧
            ∀ x, val g x = val a x * val b x := by
          intro g hs ho
          rcases hgate g with ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨-, -, a, b, -, -, hsa, hsb, hab⟩
          · rw [ho] at h; exact absurd h PEqualNP.Outside.L_lib_1606.f4.1
          · rw [ho] at h; exact absurd h PEqualNP.Outside.L_lib_1606.f4.2.1
          · rw [ho] at h; exact absurd h PEqualNP.Outside.L_lib_1606.f4.2.2.1
          · rw [hs] at hsa hsb
            exact ⟨b, a, hsb, hsa, fun x => by rw [hab x, Nat.mul_comm]⟩
        have hUn' : right P ∪ left P = P := by rw [Finset.union_comm]; exact hUn
        have key := PEqualNP.Outside.L_lib_1606.main2 hbr' hg' hne hpar' hos hout' hP hU hUn'
          hD.symm hmul
        have hswap : (live.image (fun p : Equiv.Perm (Fin n) =>
            ((right P).image (fun i => p i), (left P).image (fun i => p i)))).card =
            splits P := by
          show _ = (live.image (fun p : Equiv.Perm (Fin n) =>
            ((left P).image (fun i => p i), (right P).image (fun i => p i)))).card
          rw [← Finset.card_image_of_injective _ Prod.swap_injective, Finset.image_image]
          rfl
        rw [← hswap]
        exact key
  · obtain ⟨m, scope, op, val, out, h1, h2, h3, h4, h5⟩ :=
      PEqualNP.Outside.L_lib_1606.construct (W := W) hbr' hne hroot hlive
    refine ⟨fun U => (Finset.univ.filter (fun g => scope g = U ∧ op g = 3)).card,
      fun U => (Finset.univ.filter (fun g => scope g = U ∧ op g = 2)).card,
      ⟨m, scope, op, val, out, h1, h2, h3, h4, fun U => ⟨rfl, rfl⟩⟩, fun U hU => h5 U hU⟩
