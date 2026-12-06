import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_1994

def NN (r s : ℕ) : ℕ := 2*(r+s+1)

theorem NN_pos (r s : ℕ) : 0 < NN r s := by unfold NN; omega

def mk (r s : ℕ) (z : ℕ) : Fin (NN r s) := ⟨z % NN r s, Nat.mod_lt _ (NN_pos r s)⟩

theorem mk_val {r s z : ℕ} (h : z < NN r s) : (mk r s z).val = z := Nat.mod_eq_of_lt h

theorem eq_mk_iff {r s z : ℕ} (h : z < NN r s) (a : Fin (NN r s)) : a = mk r s z ↔ a.val = z := by
  rw [Fin.ext_iff, mk_val h]

def swp {m : ℕ} (X Y : Fin m) (g : Fin m → Fin m) : Fin m → Fin m :=
  fun z => if z = X then Y else if z = Y then X else g z

def G (r s : ℕ) (i j x : ℕ) : Finset (Fin (NN r s) → Fin (NN r s)) :=
  if i = r ∧ j = s then {swp (mk r s x) (mk r s (2*r+1)) id}
  else (if h1 : i < r then (G r s (i+1) j (2*i+2)).image (swp (mk r s x) (mk r s (2*i+1))) else ∅) ∪
       (if h2 : j < s then (G r s i (j+1) (NN r s-2*j-2)).image
          (swp (mk r s x) (mk r s (NN r s-2*j-1))) else ∅)
termination_by (r - i) + (s - j)
decreasing_by all_goals omega

theorem mem_G {r s i j x : ℕ} {g : Fin (NN r s) → Fin (NN r s)} :
    g ∈ G r s i j x ↔ (i = r ∧ j = s ∧ g = swp (mk r s x) (mk r s (2*r+1)) id) ∨
      (¬(i = r ∧ j = s) ∧
        ((i < r ∧ ∃ g' ∈ G r s (i+1) j (2*i+2), swp (mk r s x) (mk r s (2*i+1)) g' = g) ∨
         (j < s ∧ ∃ g' ∈ G r s i (j+1) (NN r s-2*j-2),
            swp (mk r s x) (mk r s (NN r s-2*j-1)) g' = g))) := by
  rw [G]
  by_cases h : i = r ∧ j = s
  · simp [h]
  · simp only [h, ite_false, Finset.mem_union, false_or, not_false_eq_true, true_and]
    by_cases h1 : i < r <;> by_cases h2 : j < s <;> simp [h1, h2] <;> intro a b <;>
      exact absurd ⟨a, b⟩ h

def S (r s i j x z : ℕ) : Prop := (2*i+1 ≤ z ∧ z ≤ NN r s - 2*j - 1) ∨ z = x

def Vd (r s i j x : ℕ) : Prop := i ≤ r ∧ j ≤ s ∧ (x = 2*i ∨ (0 < j ∧ x = NN r s - 2*j))

theorem swp_X {m} (X Y : Fin m) (g) : swp X Y g X = Y := by simp [swp]
theorem swp_Y {m} (X Y : Fin m) (g) : swp X Y g Y = X := by
  unfold swp; split_ifs with h <;> simp_all
theorem swp_o {m} (X Y : Fin m) (g) (z) (h1 : z ≠ X) (h2 : z ≠ Y) : swp X Y g z = g z := by
  simp [swp, h1, h2]

def I12 (r s i j x : ℕ) (g : Fin (NN r s) → Fin (NN r s)) : Prop :=
  (∀ z : Fin (NN r s), ¬ S r s i j x z.val → g z = z) ∧
  (∀ z : Fin (NN r s), S r s i j x z.val → S r s i j x (g z).val ∧ g (g z) = z ∧ g z ≠ z)

theorem I12_step {r s i j x i' j' x' y : ℕ} (g' : Fin (NN r s) → Fin (NN r s))
    (hx : x < NN r s) (hy : y < NN r s) (hxy : x ≠ y) (hSx : S r s i j x x) (hSy : S r s i j x y)
    (hS' : ∀ z, z < NN r s → (S r s i' j' x' z ↔ (S r s i j x z ∧ z ≠ x ∧ z ≠ y)))
    (h : I12 r s i' j' x' g') : I12 r s i j x (swp (mk r s x) (mk r s y) g') := by
  obtain ⟨h1, h2⟩ := h
  have hXY : mk r s x ≠ mk r s y := by rw [Ne, eq_mk_iff hy, mk_val hx]; exact hxy
  constructor
  · intro z hz
    have zx : z ≠ mk r s x := by rw [Ne, eq_mk_iff hx]; rintro rfl; exact hz hSx
    have zy : z ≠ mk r s y := by rw [Ne, eq_mk_iff hy]; rintro rfl; exact hz hSy
    rw [swp_o _ _ _ _ zx zy]; apply h1; rw [hS' _ z.isLt]; exact fun h => hz h.1
  · intro z hz
    by_cases zx : z = mk r s x
    · subst zx; rw [swp_X, swp_Y, mk_val hy]; exact ⟨hSy, rfl, hXY.symm⟩
    by_cases zy : z = mk r s y
    · subst zy; rw [swp_Y, swp_X, mk_val hx]; exact ⟨hSx, rfl, hXY⟩
    have zx' : z.val ≠ x := by rwa [Ne, ← eq_mk_iff hx]
    have zy' : z.val ≠ y := by rwa [Ne, ← eq_mk_iff hy]
    have hz' : S r s i' j' x' z.val := (hS' _ z.isLt).2 ⟨hz, zx', zy'⟩
    obtain ⟨a1, a2, a3⟩ := h2 z hz'
    rw [hS' _ (g' z).isLt] at a1
    have gx : g' z ≠ mk r s x := by rw [Ne, eq_mk_iff hx]; exact a1.2.1
    have gy : g' z ≠ mk r s y := by rw [Ne, eq_mk_iff hy]; exact a1.2.2
    rw [swp_o _ _ _ _ zx zy, swp_o _ _ _ _ gx gy]
    exact ⟨a1.1, a2, a3⟩

theorem I12_all (r s : ℕ) : ∀ k i j x, (r - i) + (s - j) = k → Vd r s i j x →
    ∀ g ∈ G r s i j x, I12 r s i j x g := by
  have hN : NN r s = 2*(r+s+1) := rfl
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  intro i j x hk hv g hg
  obtain ⟨hi, hj, hx⟩ := hv
  rw [mem_G] at hg
  rcases hg with ⟨rfl, rfl, rfl⟩ | ⟨hne, ⟨hir, g', hg', rfl⟩ | ⟨hjs, g', hg', rfl⟩⟩
  · apply I12_step (i' := i+1) (j' := j) (x' := NN i j) id (by omega) (by omega) (by omega)
      (by unfold S; omega) (by unfold S; omega)
    · intro z hz; unfold S; omega
    · constructor
      · intro z _; rfl
      · intro z hz; unfold S at hz; have := z.isLt; omega
  · apply I12_step (i' := i+1) (j' := j) (x' := 2*i+2) g' (by omega) (by omega) (by omega)
      (by unfold S; omega) (by unfold S; omega)
    · intro z _; unfold S; omega
    · exact ih _ (by omega) (i+1) j _ rfl ⟨by omega, hj, by omega⟩ g' hg'
  · apply I12_step (i' := i) (j' := j+1) (x' := NN r s - 2*j-2) g' (by omega) (by omega) (by omega)
      (by unfold S; omega) (by unfold S; omega)
    · intro z _; unfold S; omega
    · exact ih _ (by omega) i (j+1) _ rfl ⟨hi, by omega, by omega⟩ g' hg'


def NC {m : ℕ} (g : Fin m → Fin m) : Prop :=
  ∀ a b c d : Fin m, a < b → b < c → c < d → g a = c → g b ≠ d

theorem other_of {r s i' j' x' x y : ℕ} (g' : Fin (NN r s) → Fin (NN r s))
    (hx : x < NN r s) (hy : y < NN r s)
    (hS' : ∀ z, z < NN r s → (S r s i' j' x' z → z ≠ x ∧ z ≠ y))
    (h : I12 r s i' j' x' g') (z : Fin (NN r s)) (hz1 : z.val ≠ x) (hz2 : z.val ≠ y) :
    (g' z).val ≠ x ∧ (g' z).val ≠ y := by
  by_cases hs : S r s i' j' x' z.val
  · exact hS' _ (g' z).isLt (h.2 z hs).1
  · rw [h.1 z hs]; exact ⟨hz1, hz2⟩

theorem NC_step {r s i' j' x' x y lo hi : ℕ} (g' : Fin (NN r s) → Fin (NN r s))
    (hx : x < NN r s) (hy : y < NN r s) (hxy : x ≠ y)
    (hS' : ∀ z, z < NN r s → (S r s i' j' x' z ↔ (lo ≤ z ∧ z ≤ hi)))
    (hxo : x < lo ∨ hi < x) (hyo : y < lo ∨ hi < y)
    (h : I12 r s i' j' x' g') (hnc : NC g') : NC (swp (mk r s x) (mk r s y) g') := by
  intro a b c d hab hbc hcd hac hbd
  rw [Fin.lt_def] at hab hbc hcd
  have key : ∀ z w : Fin (NN r s), swp (mk r s x) (mk r s y) g' z = w →
      (z.val = x ∧ w.val = y) ∨ (z.val = y ∧ w.val = x) ∨
      (z.val ≠ x ∧ z.val ≠ y ∧ g' z = w ∧ (z.val = w.val ∨ (lo ≤ z.val ∧ z.val ≤ hi ∧ lo ≤ w.val ∧ w.val ≤ hi))) := by
    intro z w hzw
    by_cases zx : z = mk r s x
    · subst zx; rw [swp_X] at hzw; subst hzw; left; exact ⟨mk_val hx, mk_val hy⟩
    by_cases zy : z = mk r s y
    · subst zy; rw [swp_Y] at hzw; subst hzw; right; left; exact ⟨mk_val hy, mk_val hx⟩
    rw [swp_o _ _ _ _ zx zy] at hzw
    rw [eq_mk_iff hx] at zx; rw [eq_mk_iff hy] at zy
    right; right; refine ⟨zx, zy, hzw, ?_⟩
    by_cases hs : S r s i' j' x' z.val
    · right; have := (h.2 z hs).1; rw [hzw] at this
      rw [hS' _ z.isLt] at hs; rw [hS' _ w.isLt] at this; omega
    · left; rw [← hzw, h.1 z hs]
  rcases key a c hac with h1 | h1 | ⟨a1, a2, a3, a4⟩ <;>
  rcases key b d hbd with h2 | h2 | ⟨b1, b2, b3, b4⟩
  all_goals try omega
  exact hnc a b c d (Fin.lt_def.2 hab) (Fin.lt_def.2 hbc) (Fin.lt_def.2 hcd) a3 b3

theorem NC_all (r s : ℕ) : ∀ k i j x, (r - i) + (s - j) = k → Vd r s i j x →
    ∀ g ∈ G r s i j x, NC g := by
  have hN : NN r s = 2*(r+s+1) := rfl
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  intro i j x hk hv g hg
  have hv0 := hv
  obtain ⟨hi, hj, hx⟩ := hv
  rw [mem_G] at hg
  rcases hg with ⟨rfl, rfl, rfl⟩ | ⟨hne, ⟨hir, g', hg', rfl⟩ | ⟨hjs, g', hg', rfl⟩⟩
  · apply NC_step (i' := i+1) (j' := j) (x' := NN i j) (lo := 1) (hi := 0) id (by omega) (by omega)
      (by omega)
    · intro z hz; unfold S; omega
    · omega
    · omega
    · constructor
      · intro z _; rfl
      · intro z hz; unfold S at hz; have := z.isLt; omega
    · intro a b c d hab hbc _ hac; simp only [id_eq] at hac; subst hac
      exact absurd (hab.trans hbc) (lt_irrefl _)
  · apply NC_step (i' := i+1) (j' := j) (x' := 2*i+2) (lo := 2*i+2) (hi := NN r s - 2*j-1) g'
      (by omega) (by omega) (by omega)
    · intro z _; unfold S; omega
    · omega
    · omega
    · exact I12_all r s _ (i+1) j _ rfl ⟨by omega, hj, by omega⟩ g' hg'
    · exact ih _ (by omega) (i+1) j _ rfl ⟨by omega, hj, by omega⟩ g' hg'
  · apply NC_step (i' := i) (j' := j+1) (x' := NN r s - 2*j-2) (lo := 2*i+1) (hi := NN r s - 2*j-2) g'
      (by omega) (by omega) (by omega)
    · intro z _; unfold S; omega
    · omega
    · omega
    · exact I12_all r s _ i (j+1) _ rfl ⟨hi, by omega, by omega⟩ g' hg'
    · exact ih _ (by omega) i (j+1) _ rfl ⟨hi, by omega, by omega⟩ g' hg'


def isSt (r t : ℕ) : Prop := (0 < t ∧ t < 2*r+1 ∧ t % 2 = 1) ∨ (2*r+1 < t ∧ t % 2 = 0)

def sg (r s : ℕ) (D : Finset (Fin (NN r s))) : Finset (Fin (NN r s)) :=
  D.filter (fun z => z.val = 0 ∨ z.val = 2*r+1)

def spl (r s : ℕ) (D : Finset (Fin (NN r s))) : Finset (Fin (NN r s)) :=
  Finset.univ.filter (fun t : Fin (NN r s) =>
    ((0 < t.val ∧ t.val < 2*r+1 ∧ t.val % 2 = 1) ∨ (2*r+1 < t.val ∧ t.val % 2 = 0)) ∧
    ∃ y : Fin (NN r s), y.val = t.val + 1 ∧ ¬ (t ∈ D ↔ y ∈ D))

def cnt (r s : ℕ) (D : Finset (Fin (NN r s))) : ℕ := (sg r s D).card + (spl r s D).card

def DC (r s i j x : ℕ) (g : Fin (NN r s) → Fin (NN r s)) : Prop :=
  ∀ D : Finset (Fin (NN r s)), (∀ z ∈ D, S r s i j x z.val) → D.Nonempty →
    (∀ z, z ∈ D ↔ g z ∈ D) → 2 ≤ cnt r s D

theorem mem_spl {r s : ℕ} {D : Finset (Fin (NN r s))} (t : Fin (NN r s)) :
    t ∈ spl r s D ↔ isSt r t.val ∧ ∃ y : Fin (NN r s), y.val = t.val + 1 ∧ ¬ (t ∈ D ↔ y ∈ D) := by
  unfold spl isSt; simp

theorem mk_mem_spl {r s : ℕ} {D : Finset (Fin (NN r s))} (t u : ℕ) (ht : isSt r t) (hu : u = t + 1)
    (hun : u < NN r s) (h : ¬ (mk r s t ∈ D ↔ mk r s u ∈ D)) : mk r s t ∈ spl r s D := by
  rw [mem_spl, mk_val (by omega)]
  exact ⟨ht, mk r s u, by rw [mk_val hun, hu], h⟩

theorem xc {r s i j x : ℕ} (hv : Vd r s i j x) : x = 0 ∨ ∃ tx p, isSt r tx ∧
    ((tx = x ∧ p = tx+1) ∨ (tx = p ∧ x = tx+1)) ∧ p < NN r s ∧ ¬ S r s i j x p ∧
    tx ≠ 2*i+1 ∧ tx ≠ NN r s - 2*j - 2 ∧ ∀ t, isSt r t → (t = x ∨ t+1 = x) → t = tx := by
  have hN : NN r s = 2*(r+s+1) := rfl
  obtain ⟨hi, hj, hx⟩ := hv
  rcases hx with hx | ⟨hj0, hx⟩
  · by_cases hi0 : i = 0
    · left; omega
    · right
      refine ⟨2*i-1, 2*i-1, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      all_goals (try intro t ht htx)
      all_goals (try unfold isSt at *); all_goals (try unfold S at *); all_goals omega
  · right
    refine ⟨NN r s - 2*j, NN r s - 2*j + 1, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    all_goals (try intro t ht htx)
    all_goals (try unfold isSt at *); all_goals (try unfold S at *); all_goals omega

theorem DC_step {r s i j x i' j' x' y ty : ℕ} (g' : Fin (NN r s) → Fin (NN r s))
    (hx : x < NN r s) (hy : y < NN r s) (hxy : x ≠ y) (hSx : S r s i j x x) (hSy : S r s i j x y)
    (hS' : ∀ z, z < NN r s → (S r s i' j' x' z ↔ (S r s i j x z ∧ z ≠ x ∧ z ≠ y)))
    (hx'N : x' < NN r s) (hx'S : S r s i' j' x' x')
    (hty : isSt r ty) (hty2 : (ty = y ∧ x' = ty+1) ∨ (ty = x' ∧ y = ty+1))
    (hty3 : ∀ t, isSt r t → (t = y ∨ t+1 = y) → t = ty)
    (hxc : x = 0 ∨ ∃ tx p, isSt r tx ∧
      ((tx = x ∧ p = tx+1) ∨ (tx = p ∧ x = tx+1)) ∧ p < NN r s ∧ ¬ S r s i j x p ∧
      tx ≠ ty ∧ ∀ t, isSt r t → (t = x ∨ t+1 = x) → t = tx)
    (h12 : I12 r s i' j' x' g') (hdc : DC r s i' j' x' g') :
    DC r s i j x (swp (mk r s x) (mk r s y) g') := by
  intro D hDS hne hcl
  have hXY : mk r s x ≠ mk r s y := by rw [Ne, eq_mk_iff hy, mk_val hx]; exact hxy
  have g'X : g' (mk r s x) = mk r s x := h12.1 _ (by rw [hS' _ (by rw [mk_val hx]; exact hx), mk_val hx]; exact fun h => h.2.1 rfl)
  have g'Y : g' (mk r s y) = mk r s y := h12.1 _ (by rw [hS' _ (by rw [mk_val hy]; exact hy), mk_val hy]; exact fun h => h.2.2 rfl)
  have hoth : ∀ z : Fin (NN r s), z ≠ mk r s x → z ≠ mk r s y →
      g' z ≠ mk r s x ∧ g' z ≠ mk r s y := by
    intro z zx zy
    have := other_of g' hx hy (fun z hz h => ((hS' z hz).1 h).2) h12 z
      (fun h => zx ((eq_mk_iff hx _).2 h)) (fun h => zy ((eq_mk_iff hy _).2 h))
    exact ⟨fun h => this.1 ((eq_mk_iff hx _).1 h), fun h => this.2 ((eq_mk_iff hy _).1 h)⟩
  have hoth2 : ∀ z : Fin (NN r s), z ≠ mk r s x → z ≠ mk r s y →
      swp (mk r s x) (mk r s y) g' z = g' z := fun z zx zy => swp_o _ _ _ _ zx zy
  by_cases hXD : mk r s x ∈ D
  · have hYD : mk r s y ∈ D := by rw [hcl, swp_X] at hXD; exact hXD
    set D' := D.filter (fun z => z ≠ mk r s x ∧ z ≠ mk r s y) with hD'
    have hD'S : ∀ z ∈ D', S r s i' j' x' z.val := by
      intro z hz
      rw [hD', Finset.mem_filter] at hz
      rw [hS' _ z.isLt]
      exact ⟨hDS z hz.1, fun h => hz.2.1 ((eq_mk_iff hx _).2 h), fun h => hz.2.2 ((eq_mk_iff hy _).2 h)⟩
    have hD'cl : ∀ z, z ∈ D' ↔ g' z ∈ D' := by
      intro z
      by_cases zx : z = mk r s x
      · rw [zx, g'X]
      by_cases zy : z = mk r s y
      · rw [zy, g'Y]
      obtain ⟨o1, o2⟩ := hoth z zx zy
      rw [hD', Finset.mem_filter, Finset.mem_filter, hcl z, hoth2 z zx zy]
      exact ⟨fun h => ⟨h.1, o1, o2⟩, fun h => ⟨h.1, zx, zy⟩⟩
    have hyc : mk r s x' ∉ D' → mk r s ty ∈ spl r s D := by
      intro hx'D
      have hx'D2 : mk r s x' ∉ D := by
        intro hm; apply hx'D
        rw [hD', Finset.mem_filter]
        have := (hS' _ hx'N).1 hx'S
        refine ⟨hm, ?_, ?_⟩
        · rw [Ne, eq_mk_iff hx, mk_val hx'N]; exact this.2.1
        · rw [Ne, eq_mk_iff hy, mk_val hx'N]; exact this.2.2
      rcases hty2 with ⟨e1, e2⟩ | ⟨e1, e2⟩
      · apply mk_mem_spl ty x' hty e2 hx'N; rw [e1]; exact fun h => hx'D2 (h.1 hYD)
      · apply mk_mem_spl ty y hty e2 hy; rw [e1]; exact fun h => hx'D2 (h.2 hYD)
    by_cases hD'e : D'.Nonempty
    · have h2 := hdc D' hD'S hD'e hD'cl
      have hsg : sg r s D' ⊆ sg r s D := by
        intro z hz; unfold sg at *; rw [Finset.mem_filter] at *
        exact ⟨(Finset.mem_filter.1 hz.1).1, hz.2⟩
      have hsplit : ∀ t ∈ spl r s D', t.val = ty ∨ (t ∈ spl r s D ∧ t.val ≠ x ∧ t.val + 1 ≠ x) := by
        intro t ht
        by_cases htt : t.val = ty
        · left; exact htt
        right
        rw [mem_spl] at ht
        obtain ⟨ht1, u, hu, hsp⟩ := ht
        have ty1 : t.val ≠ y := fun h => htt (hty3 _ ht1 (Or.inl h))
        have ty2 : t.val + 1 ≠ y := fun h => htt (hty3 _ ht1 (Or.inr h))
        have tx12 : t.val ≠ x ∧ t.val + 1 ≠ x := by
          rcases hxc with h0 | ⟨tx, p, -, hp, hpN, hpS, -, htx⟩
          · unfold isSt at ht1; omega
          · by_contra hc
            have htx' : t.val = tx := htx _ ht1 (by omega)
            apply hsp
            have hpD : ∀ w : Fin (NN r s), w.val = p → w ∉ D' := by
              intro w hw hwD
              exact hpS (hw ▸ hDS w (Finset.mem_filter.1 hwD).1)
            have hxD : ∀ w : Fin (NN r s), w.val = x → w ∉ D' := by
              intro w hw hwD
              exact (Finset.mem_filter.1 hwD).2.1 ((eq_mk_iff hx w).2 hw)
            rcases hp with ⟨e1, e2⟩ | ⟨e1, e2⟩
            · exact iff_of_false (hxD t (by omega)) (hpD u (by omega))
            · exact iff_of_false (hpD t (by omega)) (hxD u (by omega))
        refine ⟨?_, tx12⟩
        rw [mem_spl]
        refine ⟨ht1, u, hu, ?_⟩
        have e1 : t ∈ D' ↔ t ∈ D := by
          rw [hD', Finset.mem_filter]
          have a1 : t ≠ mk r s x := fun h => tx12.1 ((eq_mk_iff hx _).1 h)
          have a2 : t ≠ mk r s y := fun h => ty1 ((eq_mk_iff hy _).1 h)
          exact ⟨fun h => h.1, fun h => ⟨h, a1, a2⟩⟩
        have e2 : u ∈ D' ↔ u ∈ D := by
          rw [hD', Finset.mem_filter]
          have a1 : u ≠ mk r s x := fun h => tx12.2 (by rw [← hu]; exact (eq_mk_iff hx _).1 h)
          have a2 : u ≠ mk r s y := fun h => ty2 (by rw [← hu]; exact (eq_mk_iff hy _).1 h)
          exact ⟨fun h => h.1, fun h => ⟨h, a1, a2⟩⟩
        rwa [← e1, ← e2]
      unfold cnt at h2 ⊢
      rcases hxc with h0 | ⟨tx, p, htxs, hp, hpN, hpS, htxy, htx⟩
      ·
        have hXsg : mk r s x ∈ sg r s D := by
          unfold sg; rw [Finset.mem_filter, mk_val hx]; exact ⟨hXD, Or.inl h0⟩
        have hsg2 : sg r s D' ⊆ (sg r s D).erase (mk r s x) := by
          intro z hz
          rw [Finset.mem_erase]
          refine ⟨?_, hsg hz⟩
          unfold sg at hz; rw [Finset.mem_filter, hD', Finset.mem_filter] at hz
          exact hz.1.2.1
        have hspl2 : spl r s D' ⊆ insert (mk r s ty) (spl r s D) := by
          intro z hz
          rw [Finset.mem_insert]
          rcases hsplit z hz with h | h
          · left; rw [eq_mk_iff (by omega)]; exact h
          · right; exact h.1
        have c1 := Finset.card_le_card hsg2
        have c2 := Finset.card_le_card hspl2
        rw [Finset.card_erase_of_mem hXsg] at c1
        have c3 := Finset.card_insert_le (mk r s ty) (spl r s D)
        have c4 : 0 < (sg r s D).card := Finset.card_pos.2 ⟨_, hXsg⟩
        omega
      · have htxN : tx < NN r s := by rcases hp with ⟨e1, e2⟩ | ⟨e1, e2⟩ <;> omega
        have hpD : mk r s p ∉ D := by
          intro h; apply hpS; rw [← mk_val hpN]; exact hDS _ h
        have htxD : mk r s tx ∈ spl r s D := by
          rcases hp with ⟨e1, e2⟩ | ⟨e1, e2⟩
          · apply mk_mem_spl tx p htxs e2 hpN; rw [e1]; exact fun h => hpD (h.1 hXD)
          · apply mk_mem_spl tx x htxs e2 hx; rw [e1]; exact fun h => hpD (h.2 hXD)
        have hspl2 : spl r s D' ⊆ insert (mk r s ty) ((spl r s D).erase (mk r s tx)) := by
          intro z hz
          rw [Finset.mem_insert, Finset.mem_erase]
          rcases hsplit z hz with h | ⟨h1, h2, h3⟩
          · left; rw [eq_mk_iff (by omega)]; exact h
          · right; refine ⟨?_, h1⟩
            rw [Ne, eq_mk_iff htxN]; intro he
            rcases hp with ⟨e1, e2⟩ | ⟨e1, e2⟩
            · exact h2 (by omega)
            · exact h3 (by omega)
        have c1 := Finset.card_le_card hsg
        have c2 := Finset.card_le_card hspl2
        have c3 := Finset.card_insert_le (mk r s ty) ((spl r s D).erase (mk r s tx))
        rw [Finset.card_erase_of_mem htxD] at c3
        have c4 : 0 < (spl r s D).card := Finset.card_pos.2 ⟨_, htxD⟩
        omega
    ·
      have hx'D : mk r s x' ∉ D' := fun h => hD'e ⟨_, h⟩
      have hyD := hyc hx'D
      unfold cnt
      rcases hxc with h0 | ⟨tx, p, htxs, hp, hpN, hpS, htxy, htx⟩
      · have hXsg : mk r s x ∈ sg r s D := by
          unfold sg; rw [Finset.mem_filter, mk_val hx]; exact ⟨hXD, Or.inl h0⟩
        have c4 : 0 < (sg r s D).card := Finset.card_pos.2 ⟨_, hXsg⟩
        have c5 : 0 < (spl r s D).card := Finset.card_pos.2 ⟨_, hyD⟩
        omega
      · have htxN : tx < NN r s := by rcases hp with ⟨e1, e2⟩ | ⟨e1, e2⟩ <;> omega
        have htyN : ty < NN r s := by rcases hty2 with ⟨e1, e2⟩ | ⟨e1, e2⟩ <;> omega
        have hpD : mk r s p ∉ D := by
          intro h; apply hpS; rw [← mk_val hpN]; exact hDS _ h
        have htxD : mk r s tx ∈ spl r s D := by
          rcases hp with ⟨e1, e2⟩ | ⟨e1, e2⟩
          · apply mk_mem_spl tx p htxs e2 hpN; rw [e1]; exact fun h => hpD (h.1 hXD)
          · apply mk_mem_spl tx x htxs e2 hx; rw [e1]; exact fun h => hpD (h.2 hXD)
        have hne2 : mk r s tx ≠ mk r s ty := by
          rw [Ne, eq_mk_iff htyN, mk_val htxN]; exact htxy
        have : ({mk r s tx, mk r s ty} : Finset _) ⊆ spl r s D := by
          intro z hz; rw [Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with rfl | rfl <;> assumption
        have c := Finset.card_le_card this
        rw [Finset.card_pair hne2] at c
        omega
  · have hYD : mk r s y ∉ D := by rw [hcl, swp_Y]; exact hXD
    apply hdc D
    · intro z hz
      rw [hS' _ z.isLt]
      refine ⟨hDS z hz, ?_, ?_⟩
      · intro h; apply hXD; rw [← (eq_mk_iff hx z).2 h]; exact hz
      · intro h; apply hYD; rw [← (eq_mk_iff hy z).2 h]; exact hz
    · exact hne
    · intro z
      by_cases zx : z = mk r s x
      · rw [zx, g'X]
      by_cases zy : z = mk r s y
      · rw [zy, g'Y]
      rw [hcl z, hoth2 z zx zy]

theorem DC_base {r s x : ℕ} (hv : Vd r s r s x) :
    DC r s r s x (swp (mk r s x) (mk r s (2*r+1)) id) := by
  have hN : NN r s = 2*(r+s+1) := rfl
  have hx : x < NN r s := by unfold Vd at hv; omega
  have hb : 2*r+1 < NN r s := by omega
  have hxb : x ≠ 2*r+1 := by unfold Vd at hv; omega
  intro D hDS hne hcl
  obtain ⟨z, hz⟩ := hne
  have hboth : mk r s x ∈ D ∧ mk r s (2*r+1) ∈ D := by
    have := hDS z hz
    unfold S at this
    by_cases h : z.val = x
    · have e : z = mk r s x := (eq_mk_iff hx _).2 h
      subst e
      refine ⟨hz, ?_⟩
      rw [hcl, swp_X] at hz; exact hz
    · have e : z = mk r s (2*r+1) := (eq_mk_iff hb _).2 (by omega)
      subst e
      refine ⟨?_, hz⟩
      rw [hcl, swp_Y] at hz; exact hz
  have hBsg : mk r s (2*r+1) ∈ sg r s D := by
    unfold sg; rw [Finset.mem_filter, mk_val hb]; exact ⟨hboth.2, Or.inr rfl⟩
  have hXB : mk r s x ≠ mk r s (2*r+1) := by rw [Ne, eq_mk_iff hb, mk_val hx]; exact hxb
  unfold cnt
  rcases xc hv with h0 | ⟨tx, p, htxs, hp, hpN, hpS, -, -, -⟩
  · have hXsg : mk r s x ∈ sg r s D := by
      unfold sg; rw [Finset.mem_filter, mk_val hx]; exact ⟨hboth.1, Or.inl h0⟩
    have : ({mk r s x, mk r s (2*r+1)} : Finset _) ⊆ sg r s D := by
      intro w hw; rw [Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw with rfl | rfl <;> assumption
    have c := Finset.card_le_card this
    rw [Finset.card_pair hXB] at c
    omega
  · have hpD : mk r s p ∉ D := by
      intro h; apply hpS; rw [← mk_val hpN]; exact hDS _ h
    have htxD : mk r s tx ∈ spl r s D := by
      rcases hp with ⟨e1, e2⟩ | ⟨e1, e2⟩
      · apply mk_mem_spl tx p htxs e2 hpN; rw [e1]; exact fun h => hpD (h.1 hboth.1)
      · apply mk_mem_spl tx x htxs e2 hx; rw [e1]; exact fun h => hpD (h.2 hboth.1)
    have c4 : 0 < (spl r s D).card := Finset.card_pos.2 ⟨_, htxD⟩
    have c5 : 0 < (sg r s D).card := Finset.card_pos.2 ⟨_, hBsg⟩
    omega

theorem DC_all (r s : ℕ) : ∀ k i j x, (r - i) + (s - j) = k → Vd r s i j x →
    ∀ g ∈ G r s i j x, DC r s i j x g := by
  have hN : NN r s = 2*(r+s+1) := rfl
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  intro i j x hk hv g hg
  have hv0 := hv
  obtain ⟨hi, hj, hx⟩ := hv
  rw [mem_G] at hg
  rcases hg with ⟨rfl, rfl, rfl⟩ | ⟨hne, ⟨hir, g', hg', rfl⟩ | ⟨hjs, g', hg', rfl⟩⟩
  · exact DC_base hv0
  · have hv' : Vd r s (i+1) j (2*i+2) := ⟨by omega, hj, by omega⟩
    apply DC_step (i' := i+1) (j' := j) (x' := 2*i+2) (ty := 2*i+1) g'
      (by omega) (by omega) (by omega) (by unfold S; omega) (by unfold S; omega)
    · intro z _; unfold S; omega
    · omega
    · unfold S; omega
    · unfold isSt; omega
    · omega
    · intro t ht h; unfold isSt at ht; omega
    · rcases xc hv0 with h | ⟨tx, p, a1, a2, a3, a4, a5, -, a7⟩
      · exact Or.inl h
      · exact Or.inr ⟨tx, p, a1, a2, a3, a4, a5, a7⟩
    · exact I12_all r s _ _ _ _ rfl hv' g' hg'
    · exact ih _ (by omega) _ _ _ rfl hv' g' hg'
  · have hv' : Vd r s i (j+1) (NN r s - 2*j - 2) := ⟨hi, by omega, by omega⟩
    apply DC_step (i' := i) (j' := j+1) (x' := NN r s - 2*j - 2) (ty := NN r s - 2*j - 2) g'
      (by omega) (by omega) (by omega) (by unfold S; omega) (by unfold S; omega)
    · intro z _; unfold S; omega
    · omega
    · unfold S; omega
    · unfold isSt; omega
    · omega
    · intro t ht h; unfold isSt at ht; omega
    · rcases xc hv0 with h | ⟨tx, p, a1, a2, a3, a4, -, a6, a7⟩
      · exact Or.inl h
      · exact Or.inr ⟨tx, p, a1, a2, a3, a4, a6, a7⟩
    · exact I12_all r s _ _ _ _ rfl hv' g' hg'
    · exact ih _ (by omega) _ _ _ rfl hv' g' hg'

def Lay (r s : ℕ) (g : Fin (NN r s) → Fin (NN r s)) : Prop :=
  (∀ z, g (g z) = z ∧ g z ≠ z) ∧ NC g ∧
  ∀ D : Finset (Fin (NN r s)), D.Nonempty → (∀ z, z ∈ D ↔ g z ∈ D) → 2 ≤ cnt r s D

theorem sep {m : ℕ} {g : Fin m → Fin m} (hinv : ∀ z, g (g z) = z) (hnc : NC g)
    (a c z : Fin m) (hac : g a = c) (h1 : a.val < z.val) (h2 : z.val < c.val)
    (h3 : (g z).val ≠ a.val) (h4 : (g z).val ≠ c.val) : a.val < (g z).val ∧ (g z).val < c.val := by
  by_contra hc
  rcases lt_or_gt_of_ne h4 with h5 | h5
  · have h6 : (g z).val < a.val := by omega
    exact hnc (g z) a z c (Fin.lt_def.2 h6) (Fin.lt_def.2 h1) (Fin.lt_def.2 h2) (hinv z) hac
  · exact hnc a z c (g z) (Fin.lt_def.2 h1) (Fin.lt_def.2 h2) (Fin.lt_def.2 h5) hac rfl

theorem interval_cnt {r s : ℕ} (lo hi : ℕ) (hlo : 0 < lo) (hb : ¬ (lo ≤ 2*r+1 ∧ 2*r+1 ≤ hi))
    (hst : ¬ isSt r (lo - 1) ∨ ¬ isSt r hi) :
    cnt r s (Finset.univ.filter (fun z : Fin (NN r s) => lo ≤ z.val ∧ z.val ≤ hi)) ≤ 1 := by
  unfold cnt
  have h1 : sg r s (Finset.univ.filter (fun z : Fin (NN r s) => lo ≤ z.val ∧ z.val ≤ hi)) = ∅ := by
    unfold sg; ext z; simp only [Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.notMem_empty, iff_false]; omega
  rw [h1, Finset.card_empty, zero_add]
  apply Finset.card_le_one.2
  intro a ha c hc
  rw [mem_spl] at ha hc
  obtain ⟨ha1, u, hu, ha2⟩ := ha
  obtain ⟨hc1, v, hv, hc2⟩ := hc
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha2 hc2
  apply Fin.ext
  have ea : a.val + 1 = lo ∨ a.val = hi := by omega
  have ec : c.val + 1 = lo ∨ c.val = hi := by omega
  rcases hst with h | h
  · have : ∀ w : ℕ, isSt r w → w + 1 = lo → False := fun w hw e => h (by rwa [show lo - 1 = w by omega])
    rcases ea with e1 | e1
    · exact (this _ ha1 e1).elim
    rcases ec with e2 | e2
    · exact (this _ hc1 e2).elim
    omega
  · have : ∀ w : ℕ, isSt r w → w = hi → False := fun w hw e => h (e ▸ hw)
    rcases ea with e1 | e1
    · rcases ec with e2 | e2
      · omega
      · exact (this _ hc1 e2).elim
    · exact (this _ ha1 e1).elim

theorem sep_iff {m : ℕ} {g : Fin m → Fin m} (hinv : ∀ z, g (g z) = z) (hnc : NC g)
    (a c z : Fin m) (hac : g a = c)
    (h1 : z.val ≠ a.val) (h2 : z.val ≠ c.val)
    (h3 : (g z).val ≠ a.val) (h4 : (g z).val ≠ c.val) :
    (a.val < z.val ∧ z.val < c.val) ↔ (a.val < (g z).val ∧ (g z).val < c.val) := by
  constructor
  · intro h; exact sep hinv hnc a c z hac h.1 h.2 h3 h4
  · intro h
    have := sep hinv hnc a c (g z) hac h.1 h.2 (by rw [hinv]; exact h1) (by rw [hinv]; exact h2)
    rwa [hinv] at this

theorem choose_y {r s i j x : ℕ} {g : Fin (NN r s) → Fin (NN r s)} (hL : Lay r s g)
    (hv : Vd r s i j x) (hcl : ∀ z : Fin (NN r s), S r s i j x z.val → S r s i j x (g z).val)
    (hnt : ¬ (i = r ∧ j = s)) :
    (i < r ∧ (g (mk r s x)).val = 2*i+1) ∨ (j < s ∧ (g (mk r s x)).val = NN r s - 2*j - 1) := by
  have hN : NN r s = 2*(r+s+1) := rfl
  obtain ⟨hinv, hnc, hdc⟩ := hL
  have hv0 := hv
  obtain ⟨hi, hj, hx⟩ := hv
  have hxN : x < NN r s := by omega
  set X := mk r s x with hX
  set Y := g X with hY
  have hXv : X.val = x := mk_val hxN
  have hSY : S r s i j x Y.val := hcl X (by rw [hXv]; unfold S; omega)
  have hYX : Y.val ≠ x := by
    intro h; apply (hinv X).2; exact Fin.ext (by rw [h, hXv])
  have hgY : g Y = X := (hinv X).1
  unfold S at hSY
  by_contra hc
  have hstat : ∀ z : Fin (NN r s), z.val ≠ x → z.val ≠ Y.val → (g z).val ≠ x → (g z).val ≠ Y.val →
      ((min x Y.val < z.val ∧ z.val < max x Y.val) ↔
        (min x Y.val < (g z).val ∧ (g z).val < max x Y.val)) := by
    intro z a1 a2 a3 a4
    rcases lt_or_gt_of_ne hYX with h | h
    · have e1 : min x Y.val = Y.val := by omega
      have e2 : max x Y.val = X.val := by omega
      rw [e1, e2]
      exact sep_iff (fun z => (hinv z).1) hnc Y X z hgY a2 (by rwa [hXv]) a4 (by rwa [hXv])
    · have e1 : min x Y.val = X.val := by omega
      have e2 : max x Y.val = Y.val := by omega
      rw [e1, e2]
      exact sep_iff (fun z => (hinv z).1) hnc X Y z rfl (by rwa [hXv]) a2 (by rwa [hXv]) a4
  have key : ∀ lo hi : ℕ, ∀ P : Prop, 0 < lo → ¬ (lo ≤ 2*r+1 ∧ 2*r+1 ≤ hi) →
      (¬ isSt r (lo - 1) ∨ ¬ isSt r hi) →
      lo ≤ hi → 2*i+1 ≤ lo → hi ≤ NN r s - 2*j - 1 →
      (hi < Y.val ∨ Y.val < lo) →
      (∀ z : ℕ, lo ≤ z → z ≤ hi → (P ↔ (min x Y.val < z ∧ z < max x Y.val))) →
      (∀ w : ℕ, 2*i+1 ≤ w → w ≤ NN r s - 2*j - 1 → w ≠ Y.val →
        (P ↔ (min x Y.val < w ∧ w < max x Y.val)) → lo ≤ w ∧ w ≤ hi) →
      False := by
    intro lo hi P h0 hb hst hlh hlo hhi hY0 hside hback
    set A := Finset.univ.filter (fun z : Fin (NN r s) => lo ≤ z.val ∧ z.val ≤ hi) with hA
    have hc1 : cnt r s A ≤ 1 := interval_cnt (s := s) lo hi h0 hb hst
    have hfwd : ∀ z ∈ A, g z ∈ A := by
      intro z hz
      rw [hA, Finset.mem_filter] at hz ⊢
      refine ⟨Finset.mem_univ _, ?_⟩
      obtain ⟨-, hz1, hz2⟩ := hz
      have hSz : S r s i j x z.val := by unfold S; omega
      have hSgz := hcl z hSz
      unfold S at hSgz
      have gzx : (g z).val ≠ x := by
        intro h
        have : g z = X := Fin.ext (by rw [h, hXv])
        have : z = Y := by rw [hY, ← this, (hinv z).1]
        rw [this] at hz1 hz2; omega
      have gzy : (g z).val ≠ Y.val := by
        intro h
        have : g z = Y := Fin.ext h
        have : z = X := by rw [← (hinv z).1, this, hgY]
        rw [this, hXv] at hz1 hz2; omega
      have zx : z.val ≠ x := by omega
      have zy : z.val ≠ Y.val := by omega
      apply hback _ (by omega) (by omega) gzy
      rw [hside _ hz1 hz2]
      exact hstat z zx zy gzx gzy
    have hne : A.Nonempty := ⟨⟨lo, by omega⟩, by rw [hA, Finset.mem_filter]; simp; omega⟩
    have h2 := hdc A hne (fun z => ⟨fun h => hfwd z h, fun h => by rw [← (hinv z).1]; exact hfwd _ h⟩)
    omega
  have hYU : 2*i+1 ≤ Y.val ∧ Y.val ≤ NN r s - 2*j - 1 := by omega
  by_cases hyb : 2*i+1 < Y.val ∧ Y.val ≤ 2*r+1
  · exact key (2*i+1) (Y.val - 1) (min x Y.val < 2*i+1 ∧ 2*i+1 < max x Y.val)
      (by omega) (by omega) (Or.inl (by unfold isSt; omega)) (by omega) le_rfl (by omega)
      (Or.inl (by omega)) (fun z h1 h2 => by omega) (fun w h1 h2 h3 h4 => by omega)
  · have hy2 : 2*r+1 ≤ Y.val ∧ Y.val < NN r s - 2*j - 1 := by
      by_cases hir : i < r
      · by_cases e : Y.val = 2*i+1
        · exact absurd (Or.inl ⟨hir, e⟩) hc
        · constructor
          · omega
          · rcases Nat.lt_or_ge Y.val (NN r s - 2*j - 1) with h | h
            · exact h
            · exfalso; apply hc; right; refine ⟨?_, ?_⟩ <;> omega
      · constructor
        · omega
        · rcases Nat.lt_or_ge Y.val (NN r s - 2*j - 1) with h | h
          · exact h
          · exfalso; apply hc; right; refine ⟨?_, ?_⟩ <;> omega
    exact key (Y.val + 1) (NN r s - 2*j - 1) (min x Y.val < NN r s - 2*j - 1 ∧ NN r s - 2*j - 1 < max x Y.val)
      (by omega) (by omega) (Or.inr (by unfold isSt; omega)) (by omega) (by omega) le_rfl
      (Or.inr (by omega)) (fun z h1 h2 => by omega) (fun w h1 h2 h3 h4 => by omega)

noncomputable def rst (r s i j x : ℕ) (g : Fin (NN r s) → Fin (NN r s)) : Fin (NN r s) → Fin (NN r s) := by
  classical exact fun z => if S r s i j x z.val then g z else z

theorem rst_pos {r s i j x : ℕ} {g : Fin (NN r s) → Fin (NN r s)} {z : Fin (NN r s)}
    (h : S r s i j x z.val) : rst r s i j x g z = g z := by
  unfold rst; exact if_pos h

theorem rst_neg {r s i j x : ℕ} {g : Fin (NN r s) → Fin (NN r s)} {z : Fin (NN r s)}
    (h : ¬ S r s i j x z.val) : rst r s i j x g z = z := by
  unfold rst; exact if_neg h

theorem rst_step {r s i j x i' j' x' y : ℕ} {g : Fin (NN r s) → Fin (NN r s)}
    (hinv : ∀ z, g (g z) = z) (hx : x < NN r s) (hy : y < NN r s)
    (hgx : g (mk r s x) = mk r s y) (hSx : S r s i j x x) (hSy : S r s i j x y)
    (hS' : ∀ z, z < NN r s → (S r s i' j' x' z ↔ (S r s i j x z ∧ z ≠ x ∧ z ≠ y))) :
    swp (mk r s x) (mk r s y) (rst r s i' j' x' g) = rst r s i j x g := by
  funext z
  by_cases zx : z = mk r s x
  · rw [zx, swp_X, rst_pos (by rw [mk_val hx]; exact hSx), hgx]
  by_cases zy : z = mk r s y
  · rw [zy, swp_Y, rst_pos (by rw [mk_val hy]; exact hSy), ← hgx, hinv]
  rw [swp_o _ _ _ _ zx zy]
  have zx' : z.val ≠ x := fun h => zx ((eq_mk_iff hx _).2 h)
  have zy' : z.val ≠ y := fun h => zy ((eq_mk_iff hy _).2 h)
  by_cases hs : S r s i j x z.val
  · rw [rst_pos hs, rst_pos ((hS' _ z.isLt).2 ⟨hs, zx', zy'⟩)]
  · rw [rst_neg hs, rst_neg (fun h => hs ((hS' _ z.isLt).1 h).1)]

theorem cl_step {r s i j x i' j' x' y : ℕ} {g : Fin (NN r s) → Fin (NN r s)}
    (hinv : ∀ z, g (g z) = z) (hx : x < NN r s) (hy : y < NN r s)
    (hgx : g (mk r s x) = mk r s y)
    (hcl : ∀ z : Fin (NN r s), S r s i j x z.val → S r s i j x (g z).val)
    (hS' : ∀ z, z < NN r s → (S r s i' j' x' z ↔ (S r s i j x z ∧ z ≠ x ∧ z ≠ y))) :
    ∀ z : Fin (NN r s), S r s i' j' x' z.val → S r s i' j' x' (g z).val := by
  intro z hz
  rw [hS' _ z.isLt] at hz
  rw [hS' _ (g z).isLt]
  refine ⟨hcl z hz.1, ?_, ?_⟩
  · intro h
    have e : g z = mk r s x := (eq_mk_iff hx _).2 h
    apply hz.2.2
    rw [← hinv z, e, hgx, mk_val hy]
  · intro h
    have e : g z = mk r s y := (eq_mk_iff hy _).2 h
    apply hz.2.1
    rw [← hinv z, e, ← hgx, hinv, mk_val hx]

theorem in_G (r s : ℕ) (g : Fin (NN r s) → Fin (NN r s)) (hL : Lay r s g) :
    ∀ k i j x, (r - i) + (s - j) = k → Vd r s i j x →
    (∀ z : Fin (NN r s), S r s i j x z.val → S r s i j x (g z).val) →
    rst r s i j x g ∈ G r s i j x := by
  have hN : NN r s = 2*(r+s+1) := rfl
  have hinv : ∀ z, g (g z) = z := fun z => (hL.1 z).1
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  intro i j x hk hv hcl
  have hv0 := hv
  obtain ⟨hi, hj, hx⟩ := hv
  have hxN : x < NN r s := by omega
  have hSx : S r s i j x x := by unfold S; omega
  have hSY := hcl _ (by rw [mk_val hxN]; exact hSx)
  have hYx : (g (mk r s x)).val ≠ x := by
    intro h; apply (hL.1 (mk r s x)).2; rw [eq_mk_iff hxN]; exact h
  have hYN := (g (mk r s x)).isLt
  rw [mem_G]
  by_cases hterm : i = r ∧ j = s
  · left
    obtain ⟨e1, e2⟩ := hterm
    refine ⟨e1, e2, ?_⟩
    have hY : g (mk r s x) = mk r s (2*r+1) := by
      rw [eq_mk_iff (by omega)]; unfold S at hSY; omega
    have := rst_step (i' := r+1) (j' := s) (x' := NN r s) hinv hxN (by omega) hY hSx
      (by unfold S; omega) (fun z hz => by unfold S; omega)
    rw [← this]
    congr 1
    funext z
    rw [rst_neg (by unfold S; have := z.isLt; omega)]
    rfl
  · right
    refine ⟨hterm, ?_⟩
    rcases choose_y hL hv0 hcl hterm with ⟨hir, hy⟩ | ⟨hjs, hy⟩
    · left
      refine ⟨hir, rst r s (i+1) j (2*i+2) g, ?_, ?_⟩
      · have hY : g (mk r s x) = mk r s (2*i+1) := by rw [eq_mk_iff (by omega)]; exact hy
        exact ih _ (by omega) _ _ _ rfl ⟨by omega, hj, by omega⟩
          (cl_step hinv hxN (by omega) hY hcl (fun z _ => by unfold S; omega))
      · have hY : g (mk r s x) = mk r s (2*i+1) := by rw [eq_mk_iff (by omega)]; exact hy
        exact rst_step hinv hxN (by omega) hY hSx (by unfold S; omega) (fun z _ => by unfold S; omega)
    · right
      refine ⟨hjs, rst r s i (j+1) (NN r s - 2*j - 2) g, ?_, ?_⟩
      · have hY : g (mk r s x) = mk r s (NN r s - 2*j - 1) := by rw [eq_mk_iff (by omega)]; exact hy
        exact ih _ (by omega) _ _ _ rfl ⟨hi, by omega, by omega⟩
          (cl_step hinv hxN (by omega) hY hcl (fun z _ => by unfold S; omega))
      · have hY : g (mk r s x) = mk r s (NN r s - 2*j - 1) := by rw [eq_mk_iff (by omega)]; exact hy
        exact rst_step hinv hxN (by omega) hY hSx (by unfold S; omega) (fun z _ => by unfold S; omega)

def wt {K : Type} [CommSemiring K] (W : ℕ × ℕ → K) {m : ℕ} (g : Fin m → Fin m) : K :=
  ∏ z ∈ Finset.univ.filter (fun z => z < g z), W (min z.val (g z).val, max z.val (g z).val)

theorem wt_id {K : Type} [CommSemiring K] (W : ℕ × ℕ → K) {m : ℕ} : wt W (id : Fin m → Fin m) = 1 := by
  unfold wt
  rw [Finset.prod_eq_one]
  intro z hz
  simp at hz

theorem wt_swp {K : Type} [CommSemiring K] (W : ℕ × ℕ → K) {m : ℕ} (X Y : Fin m) (g : Fin m → Fin m)
    (hXY : X ≠ Y) (hX : g X = X) (hY : g Y = Y) :
    wt W (swp X Y g) = W (min X.val Y.val, max X.val Y.val) * wt W g := by
  unfold wt
  rcases lt_or_gt_of_ne hXY with h | h
  · have e : Finset.univ.filter (fun z => z < swp X Y g z) =
        insert X (Finset.univ.filter (fun z => z < g z)) := by
      ext z
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
      by_cases zx : z = X
      · subst zx; rw [swp_X]; simp [h]
      by_cases zy : z = Y
      · subst zy; rw [swp_Y, hY]; simp [zx, le_of_lt h]
      rw [swp_o _ _ _ _ zx zy]; simp [zx]
    rw [e, Finset.prod_insert (by simp [hX]), swp_X]
    congr 1
    apply Finset.prod_congr rfl
    intro z hz
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz
    have zx : z ≠ X := by rintro rfl; rw [hX] at hz; exact lt_irrefl _ hz
    have zy : z ≠ Y := by rintro rfl; rw [hY] at hz; exact lt_irrefl _ hz
    rw [swp_o _ _ _ _ zx zy]
  · have e : Finset.univ.filter (fun z => z < swp X Y g z) =
        insert Y (Finset.univ.filter (fun z => z < g z)) := by
      ext z
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
      by_cases zx : z = X
      · subst zx; rw [swp_X, hX]; simp [hXY, le_of_lt h]
      by_cases zy : z = Y
      · subst zy; rw [swp_Y]; simp [h]
      rw [swp_o _ _ _ _ zx zy]; simp [zy]
    rw [e, Finset.prod_insert (by simp [hY]), swp_Y, min_comm, max_comm]
    congr 1
    apply Finset.prod_congr rfl
    intro z hz
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz
    have zx : z ≠ X := by rintro rfl; rw [hX] at hz; exact lt_irrefl _ hz
    have zy : z ≠ Y := by rintro rfl; rw [hY] at hz; exact lt_irrefl _ hz
    rw [swp_o _ _ _ _ zx zy]

theorem sum_img {K : Type} [CommSemiring K] (W : ℕ × ℕ → K) {r s i' j' x' x y : ℕ}
    (hx : x < NN r s) (hy : y < NN r s) (hxy : x ≠ y)
    (hv : Vd r s i' j' x') (hxS : ¬ S r s i' j' x' x) (hyS : ¬ S r s i' j' x' y) :
    ∑ g ∈ (G r s i' j' x').image (swp (mk r s x) (mk r s y)), wt W g =
      W (min x y, max x y) * ∑ g ∈ G r s i' j' x', wt W g := by
  have hfix : ∀ g ∈ G r s i' j' x', g (mk r s x) = mk r s x ∧ g (mk r s y) = mk r s y := by
    intro g hg
    have h := (I12_all r s _ _ _ _ rfl hv g hg).1
    exact ⟨h _ (by rwa [mk_val hx]), h _ (by rwa [mk_val hy])⟩
  have hXY : mk r s x ≠ mk r s y := by rw [Ne, eq_mk_iff hy, mk_val hx]; exact hxy
  rw [Finset.sum_image, Finset.mul_sum]
  · apply Finset.sum_congr rfl
    intro g hg
    rw [wt_swp W _ _ g hXY (hfix g hg).1 (hfix g hg).2, mk_val hx, mk_val hy]
  · intro g1 h1 g2 h2 e
    funext z
    by_cases zx : z = mk r s x
    · rw [zx, (hfix g1 h1).1, (hfix g2 h2).1]
    by_cases zy : z = mk r s y
    · rw [zy, (hfix g1 h1).2, (hfix g2 h2).2]
    have := congrFun e z
    rwa [swp_o _ _ _ _ zx zy, swp_o _ _ _ _ zx zy] at this

theorem sumG_term {K : Type} [CommSemiring K] (W : ℕ × ℕ → K) {r s x : ℕ} (hv : Vd r s r s x) :
    ∑ g ∈ G r s r s x, wt W g = W (min x (2*r+1), max x (2*r+1)) := by
  have hN : NN r s = 2*(r+s+1) := rfl
  have hx : x < NN r s := by unfold Vd at hv; omega
  have hxb : x ≠ 2*r+1 := by unfold Vd at hv; omega
  rw [G, if_pos ⟨rfl, rfl⟩, Finset.sum_singleton,
    wt_swp W _ _ _ (by rw [Ne, eq_mk_iff (by omega), mk_val hx]; exact hxb) rfl rfl, wt_id, mul_one,
    mk_val hx, mk_val (by omega)]

theorem sumG_step {K : Type} [CommSemiring K] (W : ℕ × ℕ → K) {r s i j x : ℕ} (hv : Vd r s i j x)
    (hnt : ¬ (i = r ∧ j = s)) :
    ∑ g ∈ G r s i j x, wt W g =
      (if i < r then W (min x (2*i+1), max x (2*i+1)) * ∑ g ∈ G r s (i+1) j (2*(i+1)), wt W g else 0) +
      (if j < s then W (min x (NN r s - 2*j - 1), max x (NN r s - 2*j - 1)) *
        ∑ g ∈ G r s i (j+1) (NN r s - 2*(j+1)), wt W g else 0) := by
  have hN : NN r s = 2*(r+s+1) := rfl
  obtain ⟨hi, hj, hx⟩ := hv
  have hxN : x < NN r s := by omega
  have e1 : 2*(i+1) = 2*i+2 := by ring
  have e2 : NN r s - 2*(j+1) = NN r s - 2*j - 2 := by omega
  rw [e1, e2, G, if_neg hnt]
  rw [Finset.sum_union]
  · congr 1
    · by_cases h1 : i < r
      · rw [dif_pos h1, if_pos h1]
        exact sum_img W hxN (by omega) (by omega) ⟨by omega, hj, by omega⟩ (by unfold S; omega)
          (by unfold S; omega)
      · rw [dif_neg h1, if_neg h1, Finset.sum_empty]
    · by_cases h2 : j < s
      · rw [dif_pos h2, if_pos h2]
        exact sum_img W hxN (by omega) (by omega) ⟨hi, by omega, by omega⟩ (by unfold S; omega)
          (by unfold S; omega)
      · rw [dif_neg h2, if_neg h2, Finset.sum_empty]
  · rw [Finset.disjoint_left]
    intro g ha hb
    by_cases h1 : i < r
    · by_cases h2 : j < s
      · rw [dif_pos h1, Finset.mem_image] at ha
        rw [dif_pos h2, Finset.mem_image] at hb
        obtain ⟨g1, -, rfl⟩ := ha
        obtain ⟨g2, -, e⟩ := hb
        have := congrFun e (mk r s x)
        rw [swp_X, swp_X, eq_mk_iff (by omega), mk_val (by omega)] at this
        omega
      · rw [dif_neg h2] at hb; simp at hb
    · rw [dif_neg h1] at ha; simp at ha

noncomputable def Lv {K : Type} [CommSemiring K] (W : ℕ × ℕ → K) (r s : ℕ) (i j : ℕ) : K :=
  ∑ g ∈ G r s i j (2*i), wt W g

noncomputable def Rv {K : Type} [CommSemiring K] (W : ℕ × ℕ → K) (r s : ℕ) (i j : ℕ) : K :=
  ∑ g ∈ G r s i j (NN r s - 2*j), wt W g

theorem G_iff (r s : ℕ) (g : Fin (NN r s) → Fin (NN r s)) : g ∈ G r s 0 0 0 ↔ Lay r s g := by
  have hN : NN r s = 2*(r+s+1) := rfl
  have hv : Vd r s 0 0 0 := ⟨Nat.zero_le _, Nat.zero_le _, Or.inl rfl⟩
  have hall : ∀ z : Fin (NN r s), S r s 0 0 0 z.val := by
    intro z; unfold S; have := z.isLt; omega
  constructor
  · intro hg
    refine ⟨fun z => ?_, NC_all r s _ 0 0 0 rfl hv g hg, fun D hne hcl => ?_⟩
    · have := (I12_all r s _ 0 0 0 rfl hv g hg).2 z (hall z)
      exact ⟨this.2.1, this.2.2⟩
    · exact DC_all r s _ 0 0 0 rfl hv g hg D (fun z _ => hall z) hne hcl
  · intro hL
    have := in_G r s g hL _ 0 0 0 rfl hv (fun z _ => hall _)
    have e : rst r s 0 0 0 g = g := by funext z; exact rst_pos (hall z)
    rwa [e] at this

theorem card_eq1 {r s : ℕ} (D A : Finset (Fin (NN r s)))
    (hA : ∀ z, z ∈ A ↔ z ∈ D ∧ (z.val = 0 ∨ z.val = 2*r+1)) : A.card = (sg r s D).card := by
  congr 1; ext z; rw [hA]; unfold sg; rw [Finset.mem_filter]

theorem card_eq2 {r s : ℕ} (D B : Finset (Fin (NN r s)))
    (hB : ∀ z, z ∈ B ↔ ((0 < z.val ∧ z.val < 2*r+1 ∧ z.val % 2 = 1) ∨ (2*r+1 < z.val ∧ z.val % 2 = 0)) ∧
      ∃ y : Fin (NN r s), y.val = z.val + 1 ∧ ¬ (z ∈ D ↔ y ∈ D)) : B.card = (spl r s D).card := by
  congr 1; ext z; rw [hB]; unfold spl; rw [Finset.mem_filter]; simp

theorem mem_filter' {α : Type} {p : α → Prop} (inst : DecidablePred p) (s : Finset α) (a : α) :
    a ∈ @Finset.filter α p inst s ↔ a ∈ s ∧ p a := Finset.mem_filter

theorem mem_inter' {α : Type} (inst : DecidableEq α) (s t : Finset α) (a : α) :
    haveI := inst; a ∈ s ∩ t ↔ a ∈ s ∧ a ∈ t := Finset.mem_inter

theorem bridge {r s : ℕ} (D A B : Finset (Fin (NN r s)))
    (hA : ∀ z, z ∈ A ↔ z ∈ D ∧ (z.val = 0 ∨ z.val = 2*r+1))
    (hB : ∀ z, z ∈ B ↔ ((0 < z.val ∧ z.val < 2*r+1 ∧ z.val % 2 = 1) ∨ (2*r+1 < z.val ∧ z.val % 2 = 0)) ∧
      ∃ y : Fin (NN r s), y.val = z.val + 1 ∧ ¬ (z ∈ D ↔ y ∈ D)) :
    (2 ≤ A.card + B.card) ↔ 2 ≤ cnt r s D := by
  rw [card_eq1 D A hA, card_eq2 D B hB]; rfl

theorem filt_eq {m : ℕ} (g : Fin m → Fin m) (A : Finset (Fin m)) (hA : ∀ z, z ∈ A ↔ z < g z) :
    A = Finset.univ.filter (fun z => z < g z) := by
  ext z; rw [hA, Finset.mem_filter]; simp

end PEqualNP.Outside.L_lib_1994

open PEqualNP.Outside.L_lib_1994

theorem PEqualNP.Outside.L_lib_1994 :
letI : ∀ p : Prop, Decidable p := Classical.propDecidable
∀ (r s : Nat) (K : Type) [CommSemiring K] (W : Nat × Nat → K),
  let n := 2*(r+s+1)
  let b := 2*r+1
  let sites := (Finset.univ : Finset (Fin n))
  let singles := sites.filter (fun x => x.val = 0 ∨ x.val = b)
  let starts := sites.filter (fun x =>
    (0 < x.val ∧ x.val < b ∧ x.val % 2 = 1) ∨ (b < x.val ∧ x.val % 2 = 0))
  let layouts := (Finset.univ : Finset (Fin n → Fin n)).filter (fun mate =>
    (∀ x, mate (mate x) = x ∧ mate x ≠ x) ∧
    (∀ i j k l, i < j → j < k → k < l → mate i = k → mate j ≠ l) ∧
    ∀ D : Finset (Fin n), D.Nonempty → (∀ x, x ∈ D ↔ mate x ∈ D) →
      2 ≤ (D ∩ singles).card + (starts.filter (fun x => ∃ y : Fin n,
        y.val = x.val+1 ∧ ¬ (x ∈ D ↔ y ∈ D))).card)
  let edge := fun x y : Nat => (min x y, max x y)
  let Z : K :=
    ∑ mate ∈ layouts, ∏ x ∈ sites.filter (fun x => x < mate x), W (edge x.val (mate x).val)
  let value := fun (L R : Nat → Nat → K) (i j x : Nat) =>
    if i = r ∧ j = s then W (edge x b) else
      (if i < r then W (edge x (2*i+1)) * L (i+1) j else 0) +
      (if j < s then W (edge x (n-2*j-1)) * R i (j+1) else 0)
  let spec := fun L R : Nat → Nat → K => ∀ i j, i ≤ r → j ≤ s →
    ((0 < i ∨ j = 0) → L i j = value L R i j (2*i)) ∧
    (0 < j → R i j = value L R i j (n-2*j))
  (∃ L R, spec L R) ∧ (∀ L R, spec L R → L 0 0 = Z) := by
  intro r s K _ W n b sites singles starts layouts edge Z value spec
  have hN : NN r s = 2*(r+s+1) := rfl
  have hval : ∀ i j x, Vd r s i j x →
      ∑ g ∈ G r s i j x, wt W g = value (Lv W r s) (Rv W r s) i j x := by
    intro i j x hv
    simp only [value]
    by_cases ht : i = r ∧ j = s
    · rw [if_pos ht]; obtain ⟨rfl, rfl⟩ := ht; exact sumG_term W hv
    · rw [if_neg ht, sumG_step W hv ht]
      by_cases h1 : i < r <;> by_cases h2 : j < s <;> simp [h1, h2, Lv, Rv, edge] <;> rfl
  have hcong : ∀ (L R L' R' : ℕ → ℕ → K) i j x, (i < r → L (i+1) j = L' (i+1) j) →
      (j < s → R i (j+1) = R' i (j+1)) → value L R i j x = value L' R' i j x := by
    intro L R L' R' i j x h1 h2
    simp only [value]
    by_cases ht : i = r ∧ j = s
    · rw [if_pos ht, if_pos ht]
    · rw [if_neg ht, if_neg ht]
      by_cases hi : i < r <;> by_cases hj : j < s <;> simp [hi, hj, h1, h2]
  have hlay : layouts = G r s 0 0 0 := by
    ext mate
    simp only [layouts, Finset.mem_filter, Finset.mem_univ, true_and]
    refine Iff.trans ?_ (G_iff r s mate).symm
    unfold Lay NC
    apply and_congr Iff.rfl
    apply and_congr Iff.rfl
    apply forall_congr'; intro D
    apply imp_congr Iff.rfl
    apply imp_congr Iff.rfl
    exact bridge D _ _
      (fun z => (mem_inter' _ _ _ _).trans (and_congr Iff.rfl
        ((mem_filter' _ _ _).trans (and_iff_right (Finset.mem_univ _)))))
      (fun z => (mem_filter' _ _ _).trans (and_congr
        ((mem_filter' _ _ _).trans (and_iff_right (Finset.mem_univ _))) Iff.rfl))
  have hZ : Z = ∑ g ∈ G r s 0 0 0, wt W g := by
    simp only [Z]
    rw [hlay]
    apply Finset.sum_congr rfl
    intro g _
    unfold wt
    exact Finset.prod_congr (filt_eq g _ (fun z =>
      (mem_filter' _ _ _).trans (and_iff_right (Finset.mem_univ _)))) (fun _ _ => rfl)
  constructor
  · refine ⟨Lv W r s, Rv W r s, fun i j hi hj => ⟨fun _ => ?_, fun hj0 => ?_⟩⟩
    · exact hval i j (2*i) ⟨hi, hj, Or.inl rfl⟩
    · exact hval i j (n - 2*j) ⟨hi, hj, Or.inr ⟨hj0, rfl⟩⟩
  · intro L R hspec
    have huniq : ∀ k i j, (r - i) + (s - j) = k → i ≤ r → j ≤ s →
        ((0 < i ∨ j = 0) → L i j = Lv W r s i j) ∧ (0 < j → R i j = Rv W r s i j) := by
      intro k
      induction k using Nat.strong_induction_on with
      | _ k ih =>
      intro i j hk hi hj
      have c1 : i < r → L (i+1) j = Lv W r s (i+1) j :=
        fun h => (ih _ (by omega) (i+1) j rfl (by omega) hj).1 (Or.inl (by omega))
      have c2 : j < s → R i (j+1) = Rv W r s i (j+1) :=
        fun h => (ih _ (by omega) i (j+1) rfl hi (by omega)).2 (by omega)
      constructor
      · intro h0
        rw [(hspec i j hi hj).1 h0, hcong L R (Lv W r s) (Rv W r s) i j _ c1 c2]
        exact (hval i j (2*i) ⟨hi, hj, Or.inl rfl⟩).symm
      · intro h0
        rw [(hspec i j hi hj).2 h0, hcong L R (Lv W r s) (Rv W r s) i j _ c1 c2]
        exact (hval i j (n - 2*j) ⟨hi, hj, Or.inr ⟨h0, rfl⟩⟩).symm
    rw [(huniq _ 0 0 rfl (Nat.zero_le _) (Nat.zero_le _)).1 (Or.inr rfl), hZ]
    rfl

