import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_2418

noncomputable def st (u v : Fin 3) : ℤ := @ite _ ((u.val+1)%3 = v.val) (Classical.propDecidable _) 1 (-1)

noncomputable def pth (g : ℕ → Fin 3) (x t : ℕ) : ℤ :=
  ∑ k ∈ Finset.range t, st (g (x+k)) (g (x+k+1))

theorem st_eq (u v : Fin 3) : st u v = if (u.val+1)%3 = v.val then 1 else -1 := by
  by_cases h : (u.val+1)%3 = v.val <;> simp [st, h]

theorem st_pm (u v : Fin 3) : st u v = 1 ∨ st u v = -1 := by
  rw [st_eq]; split_ifs <;> simp

theorem pth_add (g : ℕ → Fin 3) (x a b : ℕ) : pth g x (a+b) = pth g x a + pth g (x+a) b := by
  simp only [pth, Finset.sum_range_add, Nat.add_assoc]

theorem pth_zero (g : ℕ → Fin 3) (x : ℕ) : pth g x 0 = 0 := by simp [pth]

theorem pth_succ (g : ℕ → Fin 3) (x t : ℕ) :
    pth g x (t+1) = pth g x t + st (g (x+t)) (g (x+t+1)) := by
  rw [pth_add]; simp [pth]

theorem pth_bound (g : ℕ → Fin 3) (x t : ℕ) : -(t:ℤ) ≤ pth g x t ∧ pth g x t ≤ t := by
  induction t with
  | zero => simp [pth_zero]
  | succ t ih => rw [pth_succ]; rcases st_pm (g (x+t)) (g (x+t+1)) with h | h <;> rw [h] <;> push_cast <;> omega

theorem pth_par (g : ℕ → Fin 3) (x t : ℕ) : (pth g x t - t) % 2 = 0 := by
  induction t with
  | zero => simp [pth_zero]
  | succ t ih => rw [pth_succ]; rcases st_pm (g (x+t)) (g (x+t+1)) with h | h <;> rw [h] <;> push_cast <;> omega

theorem pth_congr {g g' : ℕ → Fin 3} {x t : ℕ} (e : ∀ k ≤ t, g (x+k) = g' (x+k)) :
    pth g x t = pth g' x t := by
  unfold pth
  apply Finset.sum_congr rfl
  intro k hk
  have hk := Finset.mem_range.mp hk
  rw [e k hk.le, show x+k+1 = x+(k+1) by omega, e (k+1) (by omega)]

def col (z : ℤ) : Fin 3 := ⟨(z % 3).toNat, by omega⟩

theorem col_val (z : ℤ) : ((col z).val : ℤ) = z % 3 := by
  simp only [col]; omega

theorem col_iff (z : ℤ) (u : Fin 3) : col z = u ↔ z % 3 = u.val := by
  constructor
  · intro h; rw [← h, col_val]
  · intro h; apply Fin.ext; simp only [col]; omega

theorem col_add6 (a k : ℤ) : col (a + 6*k) = col a := by
  rw [col_iff, col_val]; omega

theorem col_st {a : ℤ} {u v : Fin 3} (h : col a = u) (ne : u ≠ v) : col (a + st u v) = v := by
  rw [col_iff] at *
  have hv := v.isLt
  have hu := u.isLt
  have ne' : u.val ≠ v.val := fun e => ne (Fin.ext e)
  rw [st_eq]; split_ifs with hc <;> omega

theorem col_pth {a : ℤ} {g : ℕ → Fin 3} {x t : ℕ} (h : col a = g x)
    (pr : ∀ k < t, g (x+k) ≠ g (x+k+1)) : col (a + pth g x t) = g (x+t) := by
  induction t with
  | zero => simpa [pth_zero] using h
  | succ t ih =>
    rw [pth_succ, ← add_assoc, show x+(t+1) = x+t+1 by omega]
    exact col_st (ih (fun k hk => pr k (by omega))) (pr t (by omega))

def U (a b : ℤ) : Prop := b - a = 1 ∨ b - a = -1

theorem st_col {a b : ℤ} (h : U a b) : st (col a) (col b) = b - a := by
  rw [st_eq]
  have ha := col_val a
  have hb := col_val b
  unfold U at h
  split_ifs with hc <;> omega

theorem col_ne {a b : ℤ} (h : U a b) : col a ≠ col b := by
  intro e
  have ha := col_val a
  have hb := col_val b
  rw [e] at ha
  unfold U at h
  omega

theorem pth_col {g : ℕ → Fin 3} {u : ℕ → ℤ} {x t : ℕ}
    (hu : ∀ k < t, U (u (x+k)) (u (x+k+1))) (hg : ∀ k ≤ t, g (x+k) = col (u (x+k))) :
    pth g x t = u (x+t) - u x := by
  induction t with
  | zero => simp [pth_zero]
  | succ t ih =>
    rw [pth_succ, ih (fun k hk => hu k (by omega)) (fun k hk => hg k (by omega)),
      hg t (by omega), show x+t+1 = x+(t+1) by omega, hg (t+1) le_rfl,
      st_col (by have := hu t (by omega); rwa [show x+t+1 = x+(t+1) by omega] at this)]
    ring

theorem square : ∀ a b c d : Fin 3, a ≠ b → b ≠ c → d ≠ c → a ≠ d →
    st a b + st b c - st d c - st a d = 0 := by
  simp only [st_eq]; decide

theorem strip (f : ℕ → ℕ → Fin 3) (x0 y0 : ℕ) : ∀ a : ℕ,
    (∀ x', x0 ≤ x' → x' ≤ x0 + a → f x' y0 ≠ f x' (y0+1)) →
    (∀ x', x0 ≤ x' → x' < x0 + a → f x' y0 ≠ f (x'+1) y0 ∧ f x' (y0+1) ≠ f (x'+1) (y0+1)) →
    pth (fun s => f s y0) x0 a + st (f (x0+a) y0) (f (x0+a) (y0+1)) =
      st (f x0 y0) (f x0 (y0+1)) + pth (fun s => f s (y0+1)) x0 a := by
  intro a
  induction a with
  | zero => intros; simp [pth_zero]
  | succ a ih =>
    intro hv hh
    rw [pth_succ, pth_succ]
    have e1 := ih (fun x' h1 h2 => hv x' h1 (by omega)) (fun x' h1 h2 => hh x' h1 (by omega))
    have sq := square (f (x0+a) y0) (f (x0+a+1) y0) (f (x0+a+1) (y0+1)) (f (x0+a) (y0+1))
      (hh _ (by omega) (by omega)).1 (hv _ (by omega) (by omega)) (hh _ (by omega) (by omega)).2
      (hv _ (by omega) (by omega))
    rw [show x0 + (a+1) = x0+a+1 by omega]
    linarith

theorem rect (f : ℕ → ℕ → Fin 3) (x0 y0 a : ℕ) : ∀ b : ℕ,
    (∀ x' y', x0 ≤ x' → x' ≤ x0 + a → y0 ≤ y' → y' ≤ y0 + b →
      (x' < x0 + a → f x' y' ≠ f (x'+1) y') ∧ (y' < y0 + b → f x' y' ≠ f x' (y'+1))) →
    pth (fun s => f s y0) x0 a + pth (f (x0+a)) y0 b =
      pth (f x0) y0 b + pth (fun s => f s (y0+b)) x0 a := by
  intro b
  induction b with
  | zero => intros; simp [pth_zero]
  | succ b ih =>
    intro hp
    have e1 := ih (fun x' y' h1 h2 h3 h4 => ⟨fun h => (hp x' y' h1 h2 h3 (by omega)).1 h,
      fun h => (hp x' y' h1 h2 h3 (by omega)).2 (by omega)⟩)
    have e2 := strip f x0 (y0+b) a (fun x' h1 h2 => (hp x' (y0+b) h1 h2 (by omega) (by omega)).2 (by omega))
      (fun x' h1 h2 => ⟨(hp x' (y0+b) h1 h2.le (by omega) (by omega)).1 h2,
        (hp x' (y0+b+1) h1 h2.le (by omega) (by omega)).1 h2⟩)
    rw [pth_succ, pth_succ, show y0 + (b+1) = y0+b+1 by omega]
    linarith


theorem pth_split (g : ℕ → Fin 3) (x : ℕ) {a b : ℕ} (h : a ≤ b) :
    pth g x b = pth g x a + pth g (x+a) (b - a) := by
  rw [← pth_add]; congr 1; omega

theorem mono_le {X : ℕ → ℕ} {n : ℕ} (hX : ∀ i < n, X i < X (i+1)) {i k : ℕ} (hik : i ≤ k)
    (hk : k ≤ n) : X i ≤ X k := by
  induction k with
  | zero => have : i = 0 := by omega
            subst this; rfl
  | succ k ih =>
    rcases Nat.lt_or_eq_of_le hik with h | h
    · have := ih (by omega) (by omega); have := hX k (by omega); omega
    · subst h; rfl

theorem mono_lt {X : ℕ → ℕ} {n : ℕ} (hX : ∀ i < n, X i < X (i+1)) {i k : ℕ} (hik : i < k)
    (hk : k ≤ n) : X i < X k := by
  have := hX i (by omega); have := mono_le hX (show i+1 ≤ k by omega) hk; omega

theorem idx_spec {X : ℕ → ℕ} {n x : ℕ} (h0 : X 0 = 0) :
    X (Nat.findGreatest (fun i => X i ≤ x) n) ≤ x :=
  Nat.findGreatest_spec (P := fun i => X i ≤ x) (m := 0) (Nat.zero_le _) (by show X 0 ≤ x; omega)

theorem idx_lt {X : ℕ → ℕ} {n x : ℕ} (hl : Nat.findGreatest (fun i => X i ≤ x) n < n) :
    x < X (Nat.findGreatest (fun i => X i ≤ x) n + 1) := by
  have := Nat.findGreatest_is_greatest (P := fun i => X i ≤ x) (n := n)
    (k := Nat.findGreatest (fun i => X i ≤ x) n + 1) (Nat.lt_succ_self _) (by omega)
  exact Nat.lt_of_not_le this

theorem idx_eq {X : ℕ → ℕ} {n x i : ℕ} (hX : ∀ i < n, X i < X (i+1)) (h1 : X i ≤ x) (h2 : i ≤ n)
    (h3 : i < n → x < X (i+1)) : Nat.findGreatest (fun i => X i ≤ x) n = i := by
  rw [Nat.findGreatest_eq_iff]
  refine ⟨h2, fun _ => h1, ?_⟩
  intro k hk hkn
  have := mono_le hX (show i+1 ≤ k by omega) hkn
  have := h3 (by omega)
  simp only [not_le]; omega

theorem idx_at {X : ℕ → ℕ} {n a : ℕ} (hX : ∀ i < n, X i < X (i+1)) (ha : a ≤ n) :
    Nat.findGreatest (fun i => X i ≤ X a) n = a :=
  idx_eq hX le_rfl ha (fun h => hX a h)

structure Dat where
  m : ℕ
  h : ℕ
  X : ℕ → ℕ
  Y : ℕ → ℕ
  S : Finset (Fin m × Fin h)
  R : ℕ → ℕ → Fin 3
  w : Fin m × Fin h → ℤ

namespace Dat
variable (D : Dat)

noncomputable def hs (i j : ℕ) : ℤ :=
  ∑ z ∈ D.S, @ite _ (z.1.val < i ∧ z.2.val = j) (Classical.propDecidable _) (D.w z) 0
def W : ℕ := D.X D.m
def d (j : ℕ) : ℕ := D.Y (j+1) - D.Y j
noncomputable def V (i j : ℕ) : ℤ :=
  pth (D.R 0) (D.Y j) (D.d j) + pth (fun s => D.R s (D.Y (j+1))) 0 (D.X i) -
    pth (fun s => D.R s (D.Y j)) 0 (D.X i) + 6 * D.hs i j

def mesh (x y : ℕ) : Prop := ∀ z ∈ D.S,
  ¬(D.X z.1.val < x ∧ x < D.X (z.1.val+1) ∧ D.Y z.2.val < y ∧ y < D.Y (z.2.val+1))
def legal (f : ℕ → ℕ → Fin 3) : Prop := ∀ x ≤ D.W, ∀ y ≤ D.Y D.h, D.mesh x y →
    (x < D.W → D.mesh (x+1) y → f x y ≠ f (x+1) y) ∧
    (y < D.Y D.h → D.mesh x (y+1) → f x y ≠ f x (y+1))
noncomputable def curl (f : ℕ → ℕ → Fin 3) (z : Fin D.m × Fin D.h) : ℤ :=
  pth (fun s => f s (D.Y z.2.val)) (D.X z.1.val) (D.X (z.1.val+1) - D.X z.1.val) +
    pth (f (D.X (z.1.val+1))) (D.Y z.2.val) (D.d z.2.val) -
    pth (fun s => f s (D.Y (z.2.val+1))) (D.X z.1.val) (D.X (z.1.val+1) - D.X z.1.val) -
    pth (f (D.X z.1.val)) (D.Y z.2.val) (D.d z.2.val)
def Fill (f : ℕ → ℕ → Fin 3) : Prop := D.legal f ∧ (∀ j ≤ D.h, ∀ x ≤ D.W, f x (D.Y j) = D.R x (D.Y j)) ∧
    (∀ y ≤ D.Y D.h, f 0 y = D.R 0 y ∧ f D.W y = D.R D.W y) ∧ ∀ z ∈ D.S, D.curl f z = 6 * D.w z
def Crit : Prop :=
  (∀ j < D.h, (∀ i ≤ D.m, (D.V i j).natAbs ≤ D.d j) ∧ D.V D.m j = pth (D.R D.W) (D.Y j) (D.d j) ∧
    ((∀ z ∈ D.S, z.2.val ≠ j) → ∀ t ≤ D.d j,
      (pth (fun s => D.R s (D.Y j)) 0 D.W + pth (D.R D.W) (D.Y j) t - pth (D.R 0) (D.Y j) t).natAbs ≤ D.W)) ∧
  (∀ z : Fin D.m × Fin D.h, z ∉ D.S → ∀ t ≤ D.X (z.1.val+1) - D.X z.1.val,
    (D.V z.1.val z.2.val + pth (fun s => D.R s (D.Y (z.2.val+1))) (D.X z.1.val) t -
      pth (fun s => D.R s (D.Y z.2.val)) (D.X z.1.val) t).natAbs ≤ D.d z.2.val)

structure Hyp : Prop where
  X0 : D.X 0 = 0
  Y0 : D.Y 0 = 0
  Xi : ∀ i < D.m, D.X i < D.X (i+1)
  Yi : ∀ j < D.h, D.Y j < D.Y (j+1)
  good : ∀ z ∈ D.S, 2 ≤ D.X (z.1.val+1) - D.X z.1.val ∧ 2 ≤ D.Y (z.2.val+1) - D.Y z.2.val
  rail : ∀ j ≤ D.h, ∀ x < D.W, D.R x (D.Y j) ≠ D.R (x+1) (D.Y j)
  side : ∀ y < D.Y D.h, D.R 0 y ≠ D.R 0 (y+1) ∧ D.R D.W y ≠ D.R D.W (y+1)

theorem hs_zero (j : ℕ) : D.hs 0 j = 0 := by
  unfold hs; apply Finset.sum_eq_zero; intro z _; rw [if_neg (by omega)]

theorem hs_succ {i j : ℕ} (hi : i < D.m) (hj : j < D.h) :
    D.hs (i+1) j = D.hs i j + ∑ z ∈ D.S,
      (if z = ((⟨i,hi⟩, ⟨j,hj⟩) : Fin D.m × Fin D.h) then D.w z else 0) := by
  unfold hs
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro z _
  obtain ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ := z
  simp only [Prod.mk.injEq, Fin.mk.injEq]
  split_ifs <;> first | rfl | (exfalso; omega) | simp

theorem hs_le_band {i j : ℕ} (hz : ∀ z ∈ D.S, z.2.val = j → i ≤ z.1.val) : D.hs i j = 0 := by
  unfold hs; apply Finset.sum_eq_zero; intro z hzS
  rw [if_neg]; intro ⟨a, b⟩; have := hz z hzS b; omega

theorem hs_eq_band {i k j : ℕ} (hz : ∀ z ∈ D.S, z.2.val = j → (z.1.val < i ↔ z.1.val < k)) :
    D.hs i j = D.hs k j := by
  unfold hs; apply Finset.sum_congr rfl; intro z hzS
  by_cases b : z.2.val = j
  · have := hz z hzS b
    by_cases a : z.1.val < i
    · rw [if_pos ⟨a, b⟩, if_pos ⟨this.mp a, b⟩]
    · rw [if_neg (fun e => a e.1), if_neg (fun e => a (this.mpr e.1))]
  · rw [if_neg (fun e => b e.2), if_neg (fun e => b e.2)]

variable {D}

theorem mesh_tile (H : D.Hyp) {i j : ℕ} (hi : i < D.m) (hj : j < D.h)
    (hz : ((⟨i,hi⟩, ⟨j,hj⟩) : Fin D.m × Fin D.h) ∉ D.S) {x y : ℕ}
    (h1 : D.X i ≤ x) (h2 : x ≤ D.X (i+1)) (h3 : D.Y j ≤ y) (h4 : y ≤ D.Y (j+1)) : D.mesh x y := by
  intro z hzS ⟨a, b, c, e⟩
  have hz1 : z.1.val = i := by
    by_contra ne
    rcases Nat.lt_or_gt_of_ne ne with l | l
    · have := mono_le H.Xi (show z.1.val+1 ≤ i by omega) hi.le; omega
    · have := mono_le H.Xi (show i+1 ≤ z.1.val by omega) z.1.isLt.le; omega
  have hz2 : z.2.val = j := by
    by_contra ne
    rcases Nat.lt_or_gt_of_ne ne with l | l
    · have := mono_le H.Yi (show z.2.val+1 ≤ j by omega) hj.le; omega
    · have := mono_le H.Yi (show j+1 ≤ z.2.val by omega) z.2.isLt.le; omega
  apply hz
  have : z = ((⟨i,hi⟩, ⟨j,hj⟩) : Fin D.m × Fin D.h) := by
    obtain ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ := z
    simp only at hz1 hz2; subst hz1; subst hz2; rfl
  rwa [← this]

theorem mesh_band (H : D.Hyp) {j : ℕ} (hj : j < D.h) (no : ∀ z ∈ D.S, z.2.val ≠ j) {x y : ℕ}
    (h3 : D.Y j ≤ y) (h4 : y ≤ D.Y (j+1)) : D.mesh x y := by
  intro z hzS ⟨_, _, c, e⟩
  apply no z hzS
  by_contra ne
  rcases Nat.lt_or_gt_of_ne ne with l | l
  · have := mono_le H.Yi (show z.2.val+1 ≤ j by omega) hj.le; omega
  · have := mono_le H.Yi (show j+1 ≤ z.2.val by omega) z.2.isLt.le; omega

theorem rect_mesh (H : D.Hyp) {f : ℕ → ℕ → Fin 3} (hl : D.legal f) {x0 y0 a b : ℕ}
    (hx : x0 + a ≤ D.W) (hy : y0 + b ≤ D.Y D.h)
    (hm : ∀ x y, x0 ≤ x → x ≤ x0 + a → y0 ≤ y → y ≤ y0 + b → D.mesh x y) :
    pth (fun s => f s y0) x0 a + pth (f (x0+a)) y0 b =
      pth (f x0) y0 b + pth (fun s => f s (y0+b)) x0 a := by
  apply rect f x0 y0 a b
  intro x' y' h1 h2 h3 h4
  have := hl x' (by omega) y' (by omega) (hm x' y' h1 h2 h3 h4)
  exact ⟨fun l => this.1 (by omega) (hm _ _ (by omega) (by omega) h3 h4),
    fun l => this.2 (by omega) (hm _ _ h1 h2 (by omega) (by omega))⟩

theorem north_V (H : D.Hyp) {f : ℕ → ℕ → Fin 3} (hf : D.Fill f) {j : ℕ} (hj : j < D.h) :
    ∀ i ≤ D.m, pth (f (D.X i)) (D.Y j) (D.d j) = D.V i j := by
  obtain ⟨hl, hr, hsd, hc⟩ := hf
  have hW : D.W = D.X D.m := rfl
  have hYj := mono_le H.Yi (show j+1 ≤ D.h by omega) le_rfl
  have hYj' := H.Yi j hj
  have rail_eq : ∀ j' ≤ D.h, ∀ x0 t, x0 + t ≤ D.W →
      pth (fun s => f s (D.Y j')) x0 t = pth (fun s => D.R s (D.Y j')) x0 t := by
    intro j' hj' x0 t ht; apply pth_congr; intro k hk; exact hr j' hj' _ (by omega)
  intro i
  induction i with
  | zero =>
    intro _
    simp only [V, H.X0, pth_zero, hs_zero]
    rw [pth_congr (g' := D.R 0) (fun k hk => (hsd _ (by unfold d at hk; omega)).1)]; ring
  | succ i ih =>
    intro hi
    have hi' : i < D.m := by omega
    have hXi := H.Xi i hi'
    have hXW := mono_le H.Xi (show i+1 ≤ D.m by omega) le_rfl
    have ih := ih hi'.le
    have split : ∀ j', pth (fun s => D.R s (D.Y j')) 0 (D.X (i+1)) =
        pth (fun s => D.R s (D.Y j')) 0 (D.X i) + pth (fun s => D.R s (D.Y j')) (D.X i) (D.X (i+1) - D.X i) := by
      intro j'; rw [pth_split _ 0 hXi.le, zero_add]
    have key : pth (f (D.X (i+1))) (D.Y j) (D.d j) = pth (f (D.X i)) (D.Y j) (D.d j) +
        pth (fun s => D.R s (D.Y (j+1))) (D.X i) (D.X (i+1) - D.X i) -
        pth (fun s => D.R s (D.Y j)) (D.X i) (D.X (i+1) - D.X i) +
        6 * (if ((⟨i,hi'⟩, ⟨j,hj⟩) : Fin D.m × Fin D.h) ∈ D.S then D.w (⟨i,hi'⟩, ⟨j,hj⟩) else 0) := by
      by_cases hz : ((⟨i,hi'⟩, ⟨j,hj⟩) : Fin D.m × Fin D.h) ∈ D.S
      · rw [if_pos hz]
        have := hc _ hz
        simp only [curl] at this
        rw [rail_eq j hj.le _ _ (by omega), rail_eq (j+1) (by omega) _ _ (by omega)] at this
        linarith
      · rw [if_neg hz]
        have := rect_mesh H hl (x0 := D.X i) (y0 := D.Y j) (a := D.X (i+1) - D.X i) (b := D.d j)
          (by omega) (by unfold d; omega)
          (fun x y h1 h2 h3 h4 => mesh_tile H hi' hj hz h1 (by omega) h3 (by unfold d at h4; omega))
        rw [show D.X i + (D.X (i+1) - D.X i) = D.X (i+1) by omega,
          show D.Y j + D.d j = D.Y (j+1) by unfold d; omega,
          rail_eq j hj.le _ _ (by omega), rail_eq (j+1) (by omega) _ _ (by omega)] at this
        linarith
    rw [key, ih]
    simp only [V]
    rw [D.hs_succ hi' hj, Finset.sum_ite_eq', split, split]
    ring

theorem fwd (H : D.Hyp) {f : ℕ → ℕ → Fin 3} (hf : D.Fill f) : D.Crit := by
  have nV := fun j hj => north_V H hf (j := j) hj
  obtain ⟨hl, hr, hsd, hc⟩ := hf
  have hW : D.W = D.X D.m := rfl
  have rail_eq : ∀ j' ≤ D.h, ∀ x0 t, x0 + t ≤ D.W →
      pth (fun s => f s (D.Y j')) x0 t = pth (fun s => D.R s (D.Y j')) x0 t := by
    intro j' hj' x0 t ht; apply pth_congr; intro k hk; exact hr j' hj' _ (by omega)
  refine ⟨fun j hj => ⟨?_, ?_, ?_⟩, ?_⟩
  · intro i hi
    rw [← nV j hj i hi]
    have := pth_bound (f (D.X i)) (D.Y j) (D.d j); omega
  · rw [← nV j hj D.m le_rfl]
    have hYj := mono_le H.Yi (show j+1 ≤ D.h by omega) le_rfl
    have hYj' := H.Yi j hj
    apply pth_congr; intro k hk; exact (hsd _ (by unfold d at hk; omega)).2
  · intro no t ht
    have hYj := mono_le H.Yi (show j+1 ≤ D.h by omega) le_rfl
    have hYj' := H.Yi j hj
    have := rect_mesh H hl (x0 := 0) (y0 := D.Y j) (a := D.W) (b := t) (by omega) (by unfold d at ht; omega)
      (fun x y h1 h2 h3 h4 => mesh_band H hj no h3 (by unfold d at ht; omega))
    rw [zero_add, rail_eq j hj.le _ _ (by omega),
      pth_congr (g' := D.R D.W) (fun k hk => (hsd _ (by unfold d at ht; omega)).2),
      pth_congr (g' := D.R 0) (fun k hk => (hsd _ (by unfold d at ht; omega)).1)] at this
    have b := pth_bound (fun s => f s (D.Y j + t)) 0 D.W
    omega
  · intro z hz t ht
    obtain ⟨⟨i, hi⟩, ⟨j, hj⟩⟩ := z
    simp only at ht ⊢
    have hXi := H.Xi i hi
    have hXW := mono_le H.Xi (show i+1 ≤ D.m by omega) le_rfl
    have hYj := mono_le H.Yi (show j+1 ≤ D.h by omega) le_rfl
    have hYj' := H.Yi j hj
    have := rect_mesh H hl (x0 := D.X i) (y0 := D.Y j) (a := t) (b := D.d j) (by omega) (by unfold d; omega)
      (fun x y h1 h2 h3 h4 => mesh_tile H hi hj hz h1 (by omega) h3 (by unfold d at h4; omega))
    rw [show D.Y j + D.d j = D.Y (j+1) by unfold d; omega,
      rail_eq j hj.le _ _ (by omega), rail_eq (j+1) (by omega) _ _ (by omega), nV j hj i hi.le] at this
    have b := pth_bound (f (D.X i + t)) (D.Y j) (D.d j)
    omega


end Dat

theorem pth_step (g : ℕ → Fin 3) (x t : ℕ) : pth g x (t+1) - pth g x t = 1 ∨ pth g x (t+1) - pth g x t = -1 := by
  rw [pth_succ]; rcases st_pm (g (x+t)) (g (x+t+1)) with e | e <;> rw [e] <;> simp

theorem col_base (u : Fin 3) : col (u.val : ℤ) = u := by
  rw [col_iff]; have := u.isLt; omega

theorem min4U (a1 a2 a3 a4 b1 b2 b3 b4 p q : ℤ)
    (h1 : |a1 - b1| ≤ 1) (h2 : |a2 - b2| ≤ 1) (h3 : |a3 - b3| ≤ 1) (h4 : |a4 - b4| ≤ 1)
    (p1 : (a1 - p) % 2 = 0) (p2 : (a2 - p) % 2 = 0) (p3 : (a3 - p) % 2 = 0) (p4 : (a4 - p) % 2 = 0)
    (q1 : (b1 - q) % 2 = 0) (q2 : (b2 - q) % 2 = 0) (q3 : (b3 - q) % 2 = 0) (q4 : (b4 - q) % 2 = 0)
    (pq : (p - q) % 2 = 1) :
    U (min (min a1 a2) (min a3 a4)) (min (min b1 b2) (min b3 b4)) := by
  unfold U; rw [abs_le] at h1 h2 h3 h4; omega

namespace Dat
variable (D : Dat)

noncomputable def ix (x : ℕ) : ℕ := Nat.findGreatest (fun i => D.X i ≤ x) D.m
noncomputable def iy (y : ℕ) : ℕ := Nat.findGreatest (fun j => D.Y j ≤ y) D.h
noncomputable def bb (j x : ℕ) : ℤ := (D.R 0 (D.Y j)).val + pth (fun s => D.R s (D.Y j)) 0 x
noncomputable def TT (j x : ℕ) : ℤ := (D.R 0 (D.Y j)).val + pth (D.R 0) (D.Y j) (D.d j) +
  pth (fun s => D.R s (D.Y (j+1))) 0 x + 6 * D.hs (D.ix x) j
noncomputable def LL (j y : ℕ) : ℤ := (D.R 0 (D.Y j)).val + pth (D.R 0) (D.Y j) (y - D.Y j)
noncomputable def RR (j y : ℕ) : ℤ := D.bb j D.W + pth (D.R D.W) (D.Y j) (y - D.Y j)
def lok (j x : ℕ) : Prop := ∀ z ∈ D.S, z.2.val = j → x ≤ D.X z.1.val
def rok (j x : ℕ) : Prop := ∀ z ∈ D.S, z.2.val = j → D.X (z.1.val+1) ≤ x
def CG (j x : ℕ) : Prop := ∀ z ∈ D.S, z.2.val = j → ¬(D.X z.1.val < x ∧ x < D.X (z.1.val+1))
noncomputable def t3 (j x y : ℕ) : ℤ :=
  @ite _ (D.lok j x) (Classical.propDecidable _) (D.LL j y + x) (D.bb j x + ((y:ℤ) - D.Y j))
noncomputable def t4 (j x y : ℕ) : ℤ :=
  @ite _ (D.rok j x) (Classical.propDecidable _) (D.RR j y + ((D.W:ℤ) - x)) (D.bb j x + ((y:ℤ) - D.Y j))
noncomputable def hg (j x y : ℕ) : ℤ :=
  min (min (D.bb j x + ((y:ℤ) - D.Y j)) (D.TT j x + ((D.Y (j+1):ℤ) - y))) (min (D.t3 j x y) (D.t4 j x y))
noncomputable def F (x y : ℕ) : Fin 3 :=
  @ite _ ((∃ j ≤ D.h, D.Y j = y) ∨ x = 0 ∨ x = D.W) (Classical.propDecidable _) (D.R x y)
    (col (D.hg (D.iy y) x y))

variable {D}

theorem ix_le (x : ℕ) : D.ix x ≤ D.m := Nat.findGreatest_le _
theorem ix_spec (H : D.Hyp) (x : ℕ) : D.X (D.ix x) ≤ x := idx_spec H.X0
theorem ix_lt (H : D.Hyp) {x : ℕ} (hx : x < D.W) : D.ix x < D.m ∧ x < D.X (D.ix x + 1) := by
  have := ix_spec H x
  have hl : D.ix x < D.m := by
    by_contra c
    have e : D.ix x = D.m := le_antisymm (ix_le (D := D) x) (by omega)
    have := ix_spec H x; rw [e] at this; unfold W at hx; omega
  exact ⟨hl, idx_lt hl⟩
theorem ix_at (H : D.Hyp) {a : ℕ} (ha : a ≤ D.m) : D.ix (D.X a) = a := idx_at H.Xi ha

theorem r_formula (H : D.Hyp) (j x : ℕ) :
    D.TT j x - D.bb j x = D.V (D.ix x) j +
      pth (fun s => D.R s (D.Y (j+1))) (D.X (D.ix x)) (x - D.X (D.ix x)) -
      pth (fun s => D.R s (D.Y j)) (D.X (D.ix x)) (x - D.X (D.ix x)) := by
  have := ix_spec H x
  unfold TT bb V
  rw [pth_split (fun s => D.R s (D.Y (j+1))) 0 this, pth_split (fun s => D.R s (D.Y j)) 0 this, zero_add]
  ring

theorem rbound (H : D.Hyp) (C : D.Crit) {j x : ℕ} (hj : j < D.h) (cg : D.CG j x) (hx : x ≤ D.W) :
    -(D.d j : ℤ) ≤ D.TT j x - D.bb j x ∧ D.TT j x - D.bb j x ≤ D.d j := by
  rw [r_formula H]
  have hs := ix_spec H x
  rcases Nat.lt_or_eq_of_le hx with hx | hx
  · obtain ⟨hl, hlt⟩ := ix_lt H hx
    by_cases hz : ((⟨D.ix x, hl⟩, ⟨j, hj⟩) : Fin D.m × Fin D.h) ∈ D.S
    · have := cg _ hz rfl
      simp only at this
      have e : x = D.X (D.ix x) := by omega
      rw [← e, Nat.sub_self, pth_zero, pth_zero]
      have := (C.1 j hj).1 _ (ix_le (D := D) x); omega
    · have := C.2 _ hz (x - D.X (D.ix x)) (by simp only; omega)
      simp only at this; omega
  · subst hx
    have e : D.ix D.W = D.m := ix_at H le_rfl
    rw [e]; unfold W; rw [Nat.sub_self, pth_zero, pth_zero]
    have := (C.1 j hj).1 _ le_rfl; omega

theorem TT_W (H : D.Hyp) (C : D.Crit) {j : ℕ} (hj : j < D.h) :
    D.TT j D.W - D.bb j D.W = pth (D.R D.W) (D.Y j) (D.d j) := by
  rw [r_formula H]
  have e : D.ix D.W = D.m := ix_at H le_rfl
  rw [e]; unfold W; rw [Nat.sub_self, pth_zero, pth_zero]
  have := (C.1 j hj).2.1; unfold W at this; rw [this]; ring

theorem TT_sub {j x x' : ℕ} (hxx : x ≤ x') (e : D.hs (D.ix x) j = D.hs (D.ix x') j) :
    D.TT j x' - D.TT j x = pth (fun s => D.R s (D.Y (j+1))) x (x' - x) := by
  unfold TT
  rw [pth_split (fun s => D.R s (D.Y (j+1))) 0 hxx, zero_add, e]; ring

theorem lok_hs (H : D.Hyp) {j x : ℕ} (hl : D.lok j x) : D.hs (D.ix x) j = 0 := by
  apply hs_le_band
  intro z hz hzj
  by_contra c
  have := hl z hz hzj
  have := mono_le H.Xi (show z.1.val + 1 ≤ D.ix x by omega) (ix_le (D := D) x)
  have := ix_spec H x
  have := H.Xi _ z.1.isLt
  omega

theorem rok_hs (H : D.Hyp) {j x : ℕ} (hx : x ≤ D.W) (hr : D.rok j x) : D.hs (D.ix x) j = D.hs D.m j := by
  apply hs_eq_band
  intro z hz hzj
  have := hr z hz hzj
  have := ix_le (D := D) x
  constructor
  · intro; exact z.1.isLt
  · intro _
    by_contra c
    rcases Nat.lt_or_eq_of_le hx with hx | hx
    · obtain ⟨hl, hlt⟩ := ix_lt H hx
      have := mono_le H.Xi (show D.ix x + 1 ≤ z.1.val + 1 by omega) z.1.isLt
      omega
    · subst hx; rw [show D.ix D.W = D.m from ix_at H le_rfl] at c; exact c z.1.isLt

theorem hs_ix_succ (H : D.Hyp) {j x : ℕ} (hj : j < D.h) (hx : x < D.W) (cg : D.CG j x) :
    D.hs (D.ix (x+1)) j = D.hs (D.ix x) j := by
  obtain ⟨hl, hlt⟩ := ix_lt H hx
  have hs := ix_spec H x
  rcases Nat.lt_or_eq_of_le (show x + 1 ≤ D.X (D.ix x + 1) by omega) with h1 | h1
  · rw [show D.ix (x+1) = D.ix x from idx_eq H.Xi (by omega) (ix_le (D := D) x) (fun _ => h1)]
  · rw [h1, ix_at H (by omega), hs_succ D hl hj, Finset.sum_ite_eq']
    rw [if_neg]; · ring
    intro hz
    have k1 := cg _ hz rfl
    have k2 := (H.good _ hz).1
    change ¬(D.X (D.ix x) < x ∧ x < D.X (D.ix x + 1)) at k1
    change 2 ≤ D.X (D.ix x + 1) - D.X (D.ix x) at k2
    omega

theorem col_bb (H : D.Hyp) {j x : ℕ} (hj : j ≤ D.h) (hx : x ≤ D.W) : col (D.bb j x) = D.R x (D.Y j) := by
  unfold bb
  have := col_pth (a := ((D.R 0 (D.Y j)).val : ℤ)) (g := fun s => D.R s (D.Y j)) (x := 0) (t := x)
    (col_base _) (fun k hk => by simp only [zero_add]; exact H.rail j hj k (by omega))
  simpa using this

theorem col_side0 (H : D.Hyp) {y t : ℕ} (hy : y + t ≤ D.Y D.h) :
    col ((D.R 0 y).val + pth (D.R 0) y t) = D.R 0 (y+t) :=
  col_pth (col_base _) (fun k hk => (H.side _ (by omega)).1)

theorem col_TT (H : D.Hyp) {j x : ℕ} (hj : j < D.h) (hx : x ≤ D.W) :
    col (D.TT j x) = D.R x (D.Y (j+1)) := by
  have hY := mono_le H.Yi (show j+1 ≤ D.h by omega) le_rfl
  have hY' := H.Yi j hj
  have e1 := col_side0 H (y := D.Y j) (t := D.d j) (by unfold d; omega)
  rw [show D.Y j + D.d j = D.Y (j+1) by unfold d; omega] at e1
  have e2 := col_pth (g := fun s => D.R s (D.Y (j+1))) (x := 0) (t := x) e1
    (fun k hk => by simp only [zero_add]; exact H.rail (j+1) (by omega) k (by omega))
  simp only [zero_add] at e2
  unfold TT; rw [col_add6]; exact e2

theorem col_LL (H : D.Hyp) {j y : ℕ} (hj : j < D.h) (h1 : D.Y j ≤ y) (h2 : y ≤ D.Y (j+1)) :
    col (D.LL j y) = D.R 0 y := by
  have hY := mono_le H.Yi (show j+1 ≤ D.h by omega) le_rfl
  have := col_side0 H (y := D.Y j) (t := y - D.Y j) (by omega)
  rwa [show D.Y j + (y - D.Y j) = y by omega] at this

theorem col_RR (H : D.Hyp) {j y : ℕ} (hj : j < D.h) (h1 : D.Y j ≤ y) (h2 : y ≤ D.Y (j+1)) :
    col (D.RR j y) = D.R D.W y := by
  have hY := mono_le H.Yi (show j+1 ≤ D.h by omega) le_rfl
  have e := col_pth (g := D.R D.W) (x := D.Y j) (t := y - D.Y j) (col_bb H hj.le le_rfl)
    (fun k hk => (H.side _ (by omega)).2)
  rwa [show D.Y j + (y - D.Y j) = y by omega] at e


theorem bb_sub {j x x' : ℕ} (hxx : x ≤ x') :
    D.bb j x' - D.bb j x = pth (fun s => D.R s (D.Y j)) x (x' - x) := by
  unfold bb; rw [pth_split (fun s => D.R s (D.Y j)) 0 hxx, zero_add]; ring

theorem TT_sub' {j x x' : ℕ} (hxx : x ≤ x') :
    D.TT j x' - D.TT j x = pth (fun s => D.R s (D.Y (j+1))) x (x' - x) +
      6 * (D.hs (D.ix x') j - D.hs (D.ix x) j) := by
  unfold TT
  rw [pth_split (fun s => D.R s (D.Y (j+1))) 0 hxx, zero_add]; ring

theorem ix_zero (H : D.Hyp) : D.ix 0 = 0 := by
  have := ix_at H (a := 0) (Nat.zero_le _); rwa [H.X0] at this

theorem nohole_of_rok0 (H : D.Hyp) {j : ℕ} (hr : D.rok j 0) : ∀ z ∈ D.S, z.2.val ≠ j := by
  intro z hz e; have := hr z hz e; have := H.Xi _ z.1.isLt; omega

theorem nohole_of_lokW (H : D.Hyp) {j : ℕ} (hl : D.lok j D.W) : ∀ z ∈ D.S, z.2.val ≠ j := by
  intro z hz e; have := hl z hz e; have := H.Xi _ z.1.isLt
  have := mono_le H.Xi (show z.1.val + 1 ≤ D.m from z.1.isLt) le_rfl
  have hw : D.W = D.X D.m := rfl
  omega

theorem rokW (H : D.Hyp) (j : ℕ) : D.rok j D.W := by
  intro z _ _; exact mono_le H.Xi (show z.1.val + 1 ≤ D.m from z.1.isLt) le_rfl

theorem lok0 (j : ℕ) : D.lok j 0 := by intro z _ _; omega

theorem hg_bot (H : D.Hyp) (C : D.Crit) {j x : ℕ} (hj : j < D.h) (cg : D.CG j x) (hx : x ≤ D.W) :
    D.hg j x (D.Y j) = D.bb j x := by
  have rb := rbound H C hj cg hx
  have hY := H.Yi j hj
  have b1 := pth_bound (fun s => D.R s (D.Y j)) 0 x
  have b2 := pth_bound (fun s => D.R s (D.Y j)) x (D.W - x)
  have e2 := bb_sub (D := D) (j := j) hx
  have t3v : D.bb j x ≤ D.t3 j x (D.Y j) := by
    unfold t3; by_cases hl : D.lok j x
    · rw [if_pos hl]; unfold LL; rw [Nat.sub_self, pth_zero]; unfold bb at *; omega
    · rw [if_neg hl]; omega
  have t4v : D.bb j x ≤ D.t4 j x (D.Y j) := by
    unfold t4; by_cases hl : D.rok j x
    · rw [if_pos hl]; unfold RR; rw [Nat.sub_self, pth_zero]; omega
    · rw [if_neg hl]; omega
  unfold hg; unfold d at rb; push_cast [hY.le] at rb ⊢; omega

theorem hg_top (H : D.Hyp) (C : D.Crit) {j x : ℕ} (hj : j < D.h) (cg : D.CG j x) (hx : x ≤ D.W) :
    D.hg j x (D.Y (j+1)) = D.TT j x := by
  have rb := rbound H C hj cg hx
  have hY := H.Yi j hj
  have t3v : D.TT j x ≤ D.t3 j x (D.Y (j+1)) := by
    unfold t3; by_cases hl : D.lok j x
    · rw [if_pos hl]
      have e := lok_hs H hl
      have b1 := pth_bound (fun s => D.R s (D.Y (j+1))) 0 x
      unfold LL TT; rw [e]; unfold d; omega
    · rw [if_neg hl]; unfold d at rb; push_cast [hY.le] at rb ⊢; omega
  have t4v : D.TT j x ≤ D.t4 j x (D.Y (j+1)) := by
    unfold t4; by_cases hl : D.rok j x
    · rw [if_pos hl]
      have e := TT_sub (D := D) (j := j) hx
        (by rw [rok_hs H hx hl, rok_hs H le_rfl (rokW H j)])
      have e2 := TT_W H C hj
      have b1 := pth_bound (fun s => D.R s (D.Y (j+1))) x (D.W - x)
      unfold RR; unfold d at e2; omega
    · rw [if_neg hl]; unfold d at rb; push_cast [hY.le] at rb ⊢; omega
  unfold hg; unfold d at rb; push_cast [hY.le] at rb ⊢; omega

theorem hg_left (H : D.Hyp) (C : D.Crit) {j y : ℕ} (hj : j < D.h) (h1 : D.Y j ≤ y) (h2 : y ≤ D.Y (j+1)) :
    D.hg j 0 y = D.LL j y := by
  have hY := H.Yi j hj
  have b1 := pth_bound (D.R 0) (D.Y j) (y - D.Y j)
  have sp := pth_split (D.R 0) (D.Y j) (show y - D.Y j ≤ D.d j by unfold d; omega)
  have b2 := pth_bound (D.R 0) (D.Y j + (y - D.Y j)) (D.d j - (y - D.Y j))
  have hn : ((y - D.Y j : ℕ) : ℤ) = (y:ℤ) - D.Y j := by push_cast [h1]; ring
  have hn2 : ((D.d j - (y - D.Y j) : ℕ) : ℤ) = (D.Y (j+1):ℤ) - y := by
    unfold d; rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; ring
  have bb0 : D.bb j 0 = (D.R 0 (D.Y j)).val := by unfold bb; rw [pth_zero]; ring
  have TT0 : D.TT j 0 = (D.R 0 (D.Y j)).val + pth (D.R 0) (D.Y j) (D.d j) := by
    unfold TT; rw [pth_zero, ix_zero H, hs_zero]; ring
  have hLL : D.LL j y = (D.R 0 (D.Y j)).val + pth (D.R 0) (D.Y j) (y - D.Y j) := rfl
  have t3v : D.t3 j 0 y = D.LL j y := by unfold t3; rw [if_pos (lok0 j)]; simp
  have t4v : D.LL j y ≤ D.t4 j 0 y := by
    unfold t4; by_cases hl : D.rok j 0
    · rw [if_pos hl]
      have := (C.1 j hj).2.2 (nohole_of_rok0 H hl) (y - D.Y j) (by unfold d; omega)
      unfold RR LL bb; push_cast; omega
    · rw [if_neg hl, bb0, hLL]; omega
  unfold hg; rw [t3v, bb0, TT0, hLL] at *; omega

theorem hg_right (H : D.Hyp) (C : D.Crit) {j y : ℕ} (hj : j < D.h) (h1 : D.Y j ≤ y) (h2 : y ≤ D.Y (j+1)) :
    D.hg j D.W y = D.RR j y := by
  have hY := H.Yi j hj
  have b1 := pth_bound (D.R D.W) (D.Y j) (y - D.Y j)
  have sp := pth_split (D.R D.W) (D.Y j) (show y - D.Y j ≤ D.d j by unfold d; omega)
  have b2 := pth_bound (D.R D.W) (D.Y j + (y - D.Y j)) (D.d j - (y - D.Y j))
  have hn : ((y - D.Y j : ℕ) : ℤ) = (y:ℤ) - D.Y j := by push_cast [h1]; ring
  have hn2 : ((D.d j - (y - D.Y j) : ℕ) : ℤ) = (D.Y (j+1):ℤ) - y := by
    unfold d; rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; ring
  have e2 := TT_W H C hj
  have hRR : D.RR j y = D.bb j D.W + pth (D.R D.W) (D.Y j) (y - D.Y j) := rfl
  have t4v : D.t4 j D.W y = D.RR j y := by unfold t4; rw [if_pos (rokW H j)]; simp
  have t3v : D.RR j y ≤ D.t3 j D.W y := by
    unfold t3; by_cases hl : D.lok j D.W
    · rw [if_pos hl]
      have := (C.1 j hj).2.2 (nohole_of_lokW H hl) (y - D.Y j) (by unfold d; omega)
      unfold RR LL bb; push_cast; omega
    · rw [if_neg hl, hRR]; omega
  unfold hg; rw [t4v, hRR] at *; omega

theorem par_all {j x y : ℕ} (hj : D.Y j ≤ D.Y (j+1)) (h1 : D.Y j ≤ y) :
    let p : ℤ := (D.R 0 (D.Y j)).val + x + ((y:ℤ) - D.Y j)
    (D.bb j x + ((y:ℤ) - D.Y j) - p) % 2 = 0 ∧ (D.TT j x + ((D.Y (j+1):ℤ) - y) - p) % 2 = 0 ∧
    (D.t3 j x y - p) % 2 = 0 ∧ (D.t4 j x y - p) % 2 = 0 := by
  intro p
  have q1 := pth_par (fun s => D.R s (D.Y j)) 0 x
  have q2 := pth_par (D.R 0) (D.Y j) (D.d j)
  have q3 := pth_par (fun s => D.R s (D.Y (j+1))) 0 x
  have q4 := pth_par (D.R 0) (D.Y j) (y - D.Y j)
  have q5 := pth_par (fun s => D.R s (D.Y j)) 0 D.W
  have q6 := pth_par (D.R D.W) (D.Y j) (y - D.Y j)
  have hd : ((D.d j : ℕ) : ℤ) = (D.Y (j+1) : ℤ) - D.Y j := by unfold d; push_cast [hj]; ring
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold bb; omega
  · unfold TT; omega
  · unfold t3; by_cases hl : D.lok j x
    · rw [if_pos hl]; unfold LL; omega
    · rw [if_neg hl]; unfold bb; omega
  · unfold t4; by_cases hl : D.rok j x
    · rw [if_pos hl]; unfold RR bb; omega
    · rw [if_neg hl]; unfold bb; omega

theorem U_vert {j x y : ℕ} (hj : D.Y j ≤ D.Y (j+1)) (h1 : D.Y j ≤ y) : U (D.hg j x y) (D.hg j x (y+1)) := by
  obtain ⟨p1, p2, p3, p4⟩ := par_all (D := D) (x := x) hj h1
  obtain ⟨q1, q2, q3, q4⟩ := par_all (D := D) (x := x) (y := y+1) hj (by omega)
  have l1 := pth_step (D.R 0) (D.Y j) (y - D.Y j)
  have l2 := pth_step (D.R D.W) (D.Y j) (y - D.Y j)
  rw [show y - D.Y j + 1 = y + 1 - D.Y j by omega] at l1 l2
  have d3 : |D.t3 j x y - D.t3 j x (y+1)| ≤ 1 := by
    unfold t3; by_cases hl : D.lok j x
    · rw [if_pos hl, if_pos hl]; unfold LL; rw [abs_le]; omega
    · rw [if_neg hl, if_neg hl]; rw [abs_le]; push_cast; omega
  have d4 : |D.t4 j x y - D.t4 j x (y+1)| ≤ 1 := by
    unfold t4; by_cases hl : D.rok j x
    · rw [if_pos hl, if_pos hl]; unfold RR; rw [abs_le]; omega
    · rw [if_neg hl, if_neg hl]; rw [abs_le]; push_cast; omega
  unfold hg
  refine min4U _ _ _ _ _ _ _ _ _ _ (by rw [abs_le]; push_cast; omega) (by rw [abs_le]; push_cast; omega)
    d3 d4 p1 p2 p3 p4 q1 q2 q3 q4 (by push_cast; omega)

theorem U_horiz (H : D.Hyp) {j x y : ℕ} (hj : j < D.h) (hx : x < D.W) (cg : D.CG j x)
    (cg' : D.CG j (x+1)) (h1 : D.Y j ≤ y) : U (D.hg j x y) (D.hg j (x+1) y) := by
  have hY := H.Yi j hj
  obtain ⟨p1, p2, p3, p4⟩ := par_all (D := D) (x := x) hY.le h1
  obtain ⟨q1, q2, q3, q4⟩ := par_all (D := D) (x := x+1) hY.le h1
  have lb := pth_step (fun s => D.R s (D.Y j)) 0 x
  have lt := pth_step (fun s => D.R s (D.Y (j+1))) 0 x
  have ehs := hs_ix_succ H hj hx cg
  have dbb : |D.bb j x - D.bb j (x+1)| ≤ 1 := by unfold bb; rw [abs_le]; omega
  have d3 : |D.t3 j x y - D.t3 j (x+1) y| ≤ 1 := by
    unfold t3
    by_cases hl : D.lok j x <;> by_cases hl' : D.lok j (x+1)
    · rw [if_pos hl, if_pos hl']; rw [abs_le]; push_cast; omega
    · exfalso; apply hl'; intro z hz e
      have a1 := hl z hz e
      by_contra c
      have k2 := (H.good z hz).1
      exact cg' z hz e ⟨by omega, by omega⟩
    · exfalso; apply hl; intro z hz e; have := hl' z hz e; omega
    · rw [if_neg hl, if_neg hl']; rw [abs_le] at dbb ⊢; omega
  have d4 : |D.t4 j x y - D.t4 j (x+1) y| ≤ 1 := by
    unfold t4
    by_cases hl : D.rok j x <;> by_cases hl' : D.rok j (x+1)
    · rw [if_pos hl, if_pos hl']; rw [abs_le]; push_cast; omega
    · exfalso; apply hl'; intro z hz e; have := hl z hz e; omega
    · exfalso; apply hl; intro z hz e
      have a1 := hl' z hz e
      by_contra c
      have k2 := (H.good z hz).1
      exact cg z hz e ⟨by omega, by omega⟩
    · rw [if_neg hl, if_neg hl']; rw [abs_le] at dbb ⊢; omega
  have dT : |D.TT j x - D.TT j (x+1)| ≤ 1 := by unfold TT; rw [ehs, abs_le]; omega
  unfold hg
  refine min4U _ _ _ _ _ _ _ _ _ _ (by rw [abs_le] at dbb ⊢; omega) (by rw [abs_le] at dT ⊢; omega)
    d3 d4 p1 p2 p3 p4 q1 q2 q3 q4 (by push_cast; omega)

theorem band_of (H : D.Hyp) {y : ℕ} (hy : y < D.Y D.h) :
    D.iy y < D.h ∧ D.Y (D.iy y) ≤ y ∧ y < D.Y (D.iy y + 1) := by
  have s := idx_spec (X := D.Y) (n := D.h) (x := y) H.Y0
  have l : D.iy y < D.h := by
    by_contra c
    have e : D.iy y = D.h := le_antisymm (Nat.findGreatest_le _) (by omega)
    unfold iy at e; rw [e] at s; omega
  exact ⟨l, s, idx_lt l⟩

theorem F_cons (H : D.Hyp) (C : D.Crit) {j x y : ℕ} (hj : j < D.h) (cg : D.CG j x) (hx : x ≤ D.W)
    (h1 : D.Y j ≤ y) (h2 : y ≤ D.Y (j+1)) : D.F x y = col (D.hg j x y) := by
  have hY := H.Yi j hj
  by_cases hr : ∃ j' ≤ D.h, D.Y j' = y
  · unfold F; rw [if_pos (Or.inl hr)]
    obtain ⟨j', hj', e⟩ := hr
    by_cases c : j' ≤ j
    · have := mono_le H.Yi c hj.le
      have ey : y = D.Y j := by omega
      subst ey; rw [hg_bot H C hj cg hx, col_bb H hj.le hx]
    · have := mono_le H.Yi (show j+1 ≤ j' by omega) hj'
      have ey : y = D.Y (j+1) := by omega
      subst ey; rw [hg_top H C hj cg hx, col_TT H hj hx]
  · have n0 : y ≠ D.Y j := fun e => hr ⟨j, hj.le, e.symm⟩
    have n1 : y ≠ D.Y (j+1) := fun e => hr ⟨j+1, hj, e.symm⟩
    by_cases x0 : x = 0
    · subst x0; unfold F; rw [if_pos (Or.inr (Or.inl rfl)), hg_left H C hj h1 h2, col_LL H hj h1 h2]
    by_cases xW : x = D.W
    · subst xW; unfold F; rw [if_pos (Or.inr (Or.inr rfl)), hg_right H C hj h1 h2, col_RR H hj h1 h2]
    unfold F; rw [if_neg (fun h' => by rcases h' with h' | h' | h' <;> contradiction)]
    have : D.iy y = j := idx_eq H.Yi h1 hj.le (fun _ => by omega)
    rw [this]

theorem col_eq_of_cg (H : D.Hyp) {j a : ℕ} (hj : j < D.h) (ha : a ≤ D.m) : D.CG j (D.X a) := by
  intro z _ _ ⟨c1, c2⟩
  rcases Nat.lt_or_ge z.1.val a with l | l
  · have := mono_le H.Xi (show z.1.val + 1 ≤ a by omega) ha; omega
  · have := mono_le H.Xi l z.1.isLt.le; omega

theorem north_F (H : D.Hyp) (C : D.Crit) {j x : ℕ} (hj : j < D.h) (cg : D.CG j x) (hx : x ≤ D.W) :
    pth (D.F x) (D.Y j) (D.d j) = D.TT j x - D.bb j x := by
  have hY := H.Yi j hj
  rw [pth_col (u := fun y => D.hg j x y) (fun k _ => U_vert hY.le (by omega))
    (fun k hk => F_cons H C hj cg hx (by omega) (by unfold d at hk; omega))]
  rw [show D.Y j + D.d j = D.Y (j+1) by unfold d; omega, hg_top H C hj cg hx, hg_bot H C hj cg hx]

theorem bwd (H : D.Hyp) (C : D.Crit) : D.Fill D.F := by
  have hW : D.W = D.X D.m := rfl
  have railF : ∀ j ≤ D.h, ∀ x, D.F x (D.Y j) = D.R x (D.Y j) := by
    intro j hj x; unfold F; rw [if_pos (Or.inl ⟨j, hj, rfl⟩)]
  refine ⟨?_, fun j hj x _ => railF j hj x, fun y _ => ⟨?_, ?_⟩, ?_⟩
  · intro x hx y hy hm
    constructor
    · intro hxW hm'
      by_cases hr : ∃ j' ≤ D.h, D.Y j' = y
      · obtain ⟨j', hj', e⟩ := hr; subst e
        rw [railF j' hj', railF j' hj']; exact H.rail j' hj' x hxW
      · have hyH : y < D.Y D.h := by
          rcases Nat.lt_or_eq_of_le hy with l | l
          · exact l
          · exact absurd ⟨D.h, le_rfl, l.symm⟩ hr
        obtain ⟨hj, s1, s2⟩ := band_of H hyH
        have n0 : y ≠ D.Y (D.iy y) := fun e => hr ⟨_, hj.le, e.symm⟩
        have cgx : ∀ x', D.mesh x' y → D.CG (D.iy y) x' := by
          intro x' hm z hz e ⟨c1, c2⟩
          apply hm z hz; rw [e]; exact ⟨c1, c2, by omega, s2⟩
        rw [F_cons H C hj (cgx x hm) hx s1 s2.le, F_cons H C hj (cgx (x+1) hm') hxW s1 s2.le]
        exact col_ne (U_horiz H hj hxW (cgx x hm) (cgx (x+1) hm') s1)
    · intro hyH hm'
      obtain ⟨hj, s1, s2⟩ := band_of H hyH
      have cg : D.CG (D.iy y) x := by
        intro z hz e ⟨c1, c2⟩
        have k2 := (H.good z hz).2
        rw [e] at k2
        rcases Nat.lt_or_eq_of_le s1 with l | l
        · exact hm z hz ⟨c1, c2, by rw [e]; exact l, by rw [e]; exact s2⟩
        · exact hm' z hz ⟨c1, c2, by rw [e]; omega, by rw [e]; omega⟩
      rw [F_cons H C hj cg hx s1 s2.le, F_cons H C hj cg hx (by omega) s2]
      exact col_ne (U_vert (H.Yi _ hj).le s1)
  · unfold F; rw [if_pos (Or.inr (Or.inl rfl))]
  · unfold F; rw [if_pos (Or.inr (Or.inr rfl))]
  · intro z hz
    obtain ⟨⟨a, ha⟩, ⟨j, hj⟩⟩ := z
    have hXa := H.Xi a ha
    have hXW := mono_le H.Xi (show a+1 ≤ D.m by omega) le_rfl
    have hYj := mono_le H.Yi (show j+1 ≤ D.h by omega) le_rfl
    unfold curl; simp only
    have rail_eq : ∀ j' ≤ D.h, ∀ x0 t, pth (fun s => D.F s (D.Y j')) x0 t = pth (fun s => D.R s (D.Y j')) x0 t := by
      intro j' hj' x0 t; apply pth_congr; intro k _; exact railF j' hj' _
    rw [rail_eq j hj.le, rail_eq (j+1) hj,
      north_F H C hj (col_eq_of_cg H hj (by omega)) (by omega),
      north_F H C hj (col_eq_of_cg H hj (by omega)) (by omega)]
    have e1 := bb_sub (D := D) (j := j) hXa.le
    have e2 := TT_sub' (D := D) (j := j) hXa.le
    rw [ix_at H (by omega), ix_at H (by omega)] at e2
    have e3 := hs_succ D ha hj
    rw [Finset.sum_ite_eq', if_pos hz] at e3
    rw [e3] at e2
    linarith

end Dat
end PEqualNP.Outside.L_lib_2418

theorem PEqualNP.Outside.L_lib_2418 :
letI : ∀ P : Prop, Decidable P := Classical.propDecidable
∀ m h : Nat, 0 < m → 0 < h → ∀ X Y : Nat → Nat,
  X 0 = 0 → Y 0 = 0 → (∀ i < m, X i < X (i+1)) → (∀ j < h, Y j < Y (j+1)) →
  let W := X m
  let H := Y h
  let cols := fun i => X (i+1) - X i
  let rows := fun j => Y (j+1) - Y j
  let I := Fin m × Fin h
  let good := fun (S : Finset I) => ∀ z ∈ S, 2 ≤ cols z.1.val ∧ 2 ≤ rows z.2.val
  let mesh := fun (S : Finset I) (x y : Nat) => ∀ z ∈ S,
    ¬(X z.1.val < x ∧ x < X (z.1.val+1) ∧ Y z.2.val < y ∧ y < Y (z.2.val+1))
  let C := Nat → Nat → Fin 3
  let step := fun (u v : Fin 3) => if (u.val+1) % 3 = v.val then (1 : Int) else -1
  let east := fun (f : C) (x y t : Nat) => ∑ k ∈ Finset.range t, step (f (x+k) y) (f (x+k+1) y)
  let north := fun (f : C) (x y t : Nat) => ∑ k ∈ Finset.range t, step (f x (y+k)) (f x (y+k+1))
  let curl := fun (f : C) (z : I) =>
    east f (X z.1.val) (Y z.2.val) (cols z.1.val) + north f (X (z.1.val+1)) (Y z.2.val) (rows z.2.val) -
    east f (X z.1.val) (Y (z.2.val+1)) (cols z.1.val) - north f (X z.1.val) (Y z.2.val) (rows z.2.val)
  let legal := fun (S : Finset I) (f : C) => ∀ x ≤ W, ∀ y ≤ H, mesh S x y →
    (x < W → mesh S (x+1) y → f x y ≠ f (x+1) y) ∧
    (y < H → mesh S x (y+1) → f x y ≠ f x (y+1))
  ∀ (S : Finset I) (R : C) (w : I → Int), good S →
    (∀ j ≤ h, ∀ x < W, R x (Y j) ≠ R (x+1) (Y j)) →
    (∀ y < H, R 0 y ≠ R 0 (y+1) ∧ R W y ≠ R W (y+1)) →
    let V := fun (i j : Nat) => north R 0 (Y j) (rows j) +
      east R 0 (Y (j+1)) (X i) - east R 0 (Y j) (X i) +
      6*(∑ z ∈ S, if z.1.val < i ∧ z.2.val = j then w z else 0)
    ((∃ f : C, legal S f ∧ (∀ j ≤ h, ∀ x ≤ W, f x (Y j) = R x (Y j)) ∧
      (∀ y ≤ H, f 0 y = R 0 y ∧ f W y = R W y) ∧ ∀ z ∈ S, curl f z = 6*w z) ↔
     (∀ j < h, (∀ i ≤ m, (V i j).natAbs ≤ rows j) ∧ V m j = north R W (Y j) (rows j) ∧
       ((∀ z ∈ S, z.2.val ≠ j) → ∀ t ≤ rows j,
         (east R 0 (Y j) W + north R W (Y j) t - north R 0 (Y j) t).natAbs ≤ W)) ∧
     (∀ z : I, z ∉ S → ∀ t ≤ cols z.1.val,
       (V z.1.val z.2.val + east R (X z.1.val) (Y (z.2.val+1)) t -
        east R (X z.1.val) (Y z.2.val) t).natAbs ≤ rows z.2.val)) := by
  intro m h _hm _hh X Y hX0 hY0 hXi hYi W H cols rows I good mesh C step east north curl legal
    S R w hgood hrail hside V
  let D : PEqualNP.Outside.L_lib_2418.Dat := ⟨m, h, X, Y, S, R, w⟩
  have HD : D.Hyp := ⟨hX0, hY0, hXi, hYi, hgood, hrail, hside⟩
  constructor
  · rintro ⟨f, hf⟩
    exact PEqualNP.Outside.L_lib_2418.Dat.fwd HD (f := f) hf
  · intro hc
    exact ⟨D.F, PEqualNP.Outside.L_lib_2418.Dat.bwd HD hc⟩
