import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_2253

theorem expand {M : Fin 3 → Fin 3 → ℕ} {R C : Fin 3 → ℕ}
    (h : ∀ c, M c c = 0 ∧ (∑ b, M c b) = R c ∧ (∑ a, M a c) = C c) :
    R 0 = M 0 1 + M 0 2 ∧ R 1 = M 1 0 + M 1 2 ∧ R 2 = M 2 0 + M 2 1 ∧
    C 0 = M 1 0 + M 2 0 ∧ C 1 = M 0 1 + M 2 1 ∧ C 2 = M 0 2 + M 1 2 := by
  obtain ⟨d0, r0, c0⟩ := h 0
  obtain ⟨d1, r1, c1⟩ := h 1
  obtain ⟨d2, r2, c2⟩ := h 2
  simp only [Fin.sum_univ_three] at *
  omega

section
variable {M : Fin 3 → Fin 3 → ℕ} {R C : Fin 3 → ℕ}
  (h : ∀ c, M c c = 0 ∧ (∑ b, M c b) = R c ∧ (∑ a, M a c) = C c)
include h

theorem pass0 (hz : R 2 = 0) : C 1 ≤ R 0 := by
  have := expand h; omega
theorem pass1 (hz : R 0 = 0) : C 2 ≤ R 1 := by
  have := expand h; omega
theorem pass2 (hz : R 1 = 0) : C 0 ≤ R 2 := by
  have := expand h; omega
theorem cen0 : C 0 ≤ R 1 + R 2 := by
  have := expand h; omega
theorem cen1 : C 1 ≤ R 0 + R 2 := by
  have := expand h; omega
theorem cen2 : C 2 ≤ R 0 + R 1 := by
  have := expand h; omega
theorem zc2 (hz : C 2 = 0) : M 0 2 = 0 := by
  have := expand h; omega
theorem zr2 (hz : R 2 = 0) : M 2 0 = 0 := by
  have := expand h; omega
theorem zr0 (hz : R 0 = 0) : M 0 2 = 0 := by
  have := expand h; omega
theorem e20 (hz : R 1 = 0) : M 2 0 = C 0 := by
  have := expand h; omega
theorem e20' (hz : C 1 = 0) : M 2 0 = R 2 := by
  have := expand h; omega
theorem e02 (hz : C 1 = R 0 + R 2) : M 0 2 = 0 := by
  have := expand h; omega
end

def lenF (j : Fin 3) : ℕ := if j = 0 then 4 else 6

def off (j : Fin 3) (h : ℕ) : ℕ :=
  if h = 0 then 1 else if h = lenF j then (if j = 2 then 15 else 0)
  else (if j = 0 then 2 else if j = 1 then 5 else 10) + (h - 1)

theorem stage (k : ℕ) (Q : ℕ → Fin 3 → ℕ) (N : Fin 3 → ℕ → Fin 3 → Fin 3 → ℕ)
    (hN : ∀ j h, h < lenF j → ∀ c, N j h c c = 0 ∧ (∑ b, N j h c b) = Q (off j h) c ∧
      (∑ a, N j h a c) = Q (off j (h+1)) c)
    (hZ : ∀ j h (c : Fin 3), 0 < h → h < lenF j → c.val ≠ (j.val+h-1)%3 →
      c.val ≠ (j.val+h)%3 → Q (off j h) c = 0)
    (h0 : Q 0 2 = 0) (s0 : ∑ c, Q 0 c = k) (s1 : ∑ c, Q 1 c = k)
    (s5 : ∑ c, Q 5 c = k) :
    Q 15 1 ≤ 2 * Q 0 1 ∧ (Q 15 1 = 2 * Q 0 1 →
      (N 0 0 0 2 : ℤ) - N 0 1 2 0 + N 0 2 0 2 - N 0 3 2 0
        - ((N 1 0 0 2 : ℤ) - N 1 1 2 0 + N 1 2 0 2 - N 1 3 2 0 + N 1 4 0 2 - N 1 5 2 0)
        = Q 0 1) := by
  simp only [Fin.sum_univ_three] at s0 s1
  have z02 : Q 2 2 = 0 := hZ 0 1 2 (by decide) (by decide) (by decide) (by decide)
  have z03 : Q 3 0 = 0 := hZ 0 2 0 (by decide) (by decide) (by decide) (by decide)
  have z04 : Q 4 1 = 0 := hZ 0 3 1 (by decide) (by decide) (by decide) (by decide)
  have z15 : Q 5 0 = 0 := hZ 1 1 0 (by decide) (by decide) (by decide) (by decide)
  have z16 : Q 6 1 = 0 := hZ 1 2 1 (by decide) (by decide) (by decide) (by decide)
  have z17 : Q 7 2 = 0 := hZ 1 3 2 (by decide) (by decide) (by decide) (by decide)
  have z18 : Q 8 0 = 0 := hZ 1 4 0 (by decide) (by decide) (by decide) (by decide)
  have z19 : Q 9 1 = 0 := hZ 1 5 1 (by decide) (by decide) (by decide) (by decide)
  have z20 : Q 10 1 = 0 := hZ 2 1 1 (by decide) (by decide) (by decide) (by decide)
  have z21 : Q 11 2 = 0 := hZ 2 2 2 (by decide) (by decide) (by decide) (by decide)
  have z22 : Q 12 0 = 0 := hZ 2 3 0 (by decide) (by decide) (by decide) (by decide)
  have z23 : Q 13 1 = 0 := hZ 2 4 1 (by decide) (by decide) (by decide) (by decide)
  have z24 : Q 14 2 = 0 := hZ 2 5 2 (by decide) (by decide) (by decide) (by decide)
  have h00 := hN 0 0 (by decide); have h01 := hN 0 1 (by decide)
  have h02 := hN 0 2 (by decide); have h03 := hN 0 3 (by decide)
  have h10 := hN 1 0 (by decide); have h11 := hN 1 1 (by decide)
  have h12 := hN 1 2 (by decide); have h13 := hN 1 3 (by decide)
  have h14 := hN 1 4 (by decide); have h15 := hN 1 5 (by decide)
  have h20 := hN 2 0 (by decide); have h21 := hN 2 1 (by decide)
  have h22 := hN 2 2 (by decide); have h23 := hN 2 3 (by decide)
  have h24 := hN 2 4 (by decide); have h25 := hN 2 5 (by decide)
  have x1 := pass2 (R := Q 4) (C := Q 0) h03 z04
  have x2 := pass1 (R := Q 3) (C := Q 4) h02 z03
  have x3 := pass0 (R := Q 2) (C := Q 3) h01 z02
  have x4 := cen0 (R := Q 1) (C := Q 2) h00
  have y1 := pass2 (R := Q 9) (C := Q 0) h15 z19
  have y2 := pass1 (R := Q 8) (C := Q 9) h14 z18
  have y3 := pass0 (R := Q 7) (C := Q 8) h13 z17
  have y4 := pass2 (R := Q 6) (C := Q 7) h12 z16
  have y5 := pass1 (R := Q 5) (C := Q 6) h11 z15
  have y6 := cen1 (R := Q 1) (C := Q 5) h10
  have w1 := pass0 (R := Q 14) (C := Q 15) h25 z24
  have w2 := pass2 (R := Q 13) (C := Q 14) h24 z23
  have w3 := pass1 (R := Q 12) (C := Q 13) h23 z22
  have w4 := pass0 (R := Q 11) (C := Q 12) h22 z21
  have w5 := pass2 (R := Q 10) (C := Q 11) h21 z20
  have w6 := cen2 (R := Q 1) (C := Q 10) h20
  constructor
  · omega
  · intro hq
    have q5 : Q 5 1 = Q 0 0 := by omega
    have m1 := zc2 (R := Q 1) (C := Q 2) h00 z02
    have m2 := zr2 (R := Q 2) (C := Q 3) h01 z02
    have m3 := zr0 (R := Q 3) (C := Q 4) h02 z03
    have m4 := e20 (R := Q 4) (C := Q 0) h03 z04
    have m5 := e02 (R := Q 1) (C := Q 5) h10 (by omega)
    have m6 := e20' (R := Q 5) (C := Q 6) h11 z16
    have m7 := zc2 (R := Q 6) (C := Q 7) h12 z17
    have m8 := zr2 (R := Q 7) (C := Q 8) h13 z17
    have m9 := zr0 (R := Q 8) (C := Q 9) h14 z18
    have m10 := e20 (R := Q 9) (C := Q 0) h15 z19
    clear h00 h01 h02 h03 h10 h11 h12 h13 h14 h15 h20 h21 h22 h23 h24 h25 hN hZ
    simp only [Fin.sum_univ_three] at s5
    omega

theorem off_le (j : Fin 3) (h : ℕ) (hh : h ≤ lenF j) : off j h ≤ 15 := by
  unfold off lenF at *
  split_ifs at * <;> omega

theorem powdvd (a b : ℕ) : ((2 : ℤ) ^ a ∣ (2 : ℤ) ^ b) ↔ a ≤ b := by
  constructor
  · intro hd
    have : (2 : ℕ) ^ a ∣ 2 ^ b := by exact_mod_cast hd
    exact (Nat.pow_dvd_pow_iff_le_right (by norm_num)).1 this
  · intro hab
    exact pow_dvd_pow 2 hab

theorem dbl (n : ℕ) (B : ℕ → ℕ) (hs : ∀ t < n, B (t+1) ≤ 2 * B t) (h0 : B 0 = 1)
    (hn : B n = 2 ^ n) : ∀ t ≤ n, B t = 2 ^ t := by
  have up : ∀ t ≤ n, B t ≤ 2 ^ t := by
    intro t
    induction t with
    | zero => intro _; simp [h0]
    | succ t ih =>
      intro ht
      have := hs t (by omega)
      have := ih (by omega)
      rw [pow_succ]; omega
  have down : ∀ s ≤ n, 2 ^ n ≤ 2 ^ s * B (n - s) := by
    intro s
    induction s with
    | zero => intro _; simp [hn]
    | succ s ih =>
      intro hs'
      have h1 := ih (by omega)
      have h2 := hs (n - (s+1)) (by omega)
      have e : n - (s+1) + 1 = n - s := by omega
      rw [e] at h2
      calc 2 ^ n ≤ 2 ^ s * B (n - s) := h1
        _ ≤ 2 ^ s * (2 * B (n - (s+1))) := Nat.mul_le_mul_left _ h2
        _ = 2 ^ (s+1) * B (n - (s+1)) := by ring
  intro t ht
  have h1 := down (n - t) (by omega)
  have e : n - (n - t) = t := by omega
  rw [e] at h1
  have h2 : 2 ^ n = 2 ^ (n - t) * 2 ^ t := by rw [← pow_add]; congr 1; omega
  rw [h2] at h1
  have h3 := Nat.le_of_mul_le_mul_left h1 (by positivity)
  exact le_antisymm (up t ht) h3

end PEqualNP.Outside.L_lib_2253

theorem PEqualNP.Outside.L_lib_2253 :
letI : ∀ P : Prop, Decidable P := Classical.propDecidable
∀ n : Nat, 0 < n →
  let len := fun (j : Fin 3) => if j = 0 then 4 else 6
  let site := fun (i : Fin n) (j : Fin 3) (h : Nat) =>
    if h = 0 then 15*i.val+1 else if h = len j then 15*(i.val+(if j = 2 then 1 else 0))
    else 15*i.val+(if j = 0 then 2 else if j = 1 then 5 else 10)+(h-1)
  let allowed := fun (x : Nat) (c : Fin 3) =>
    (x % 15 = 0 → c ≠ 2) ∧
    ∀ (i : Fin n) (j : Fin 3) (h : Nat), 0 < h → h < len j → x = site i j h →
      (c.val = (j.val+h-1) % 3 ∨ c.val = (j.val+h) % 3)
  let k := 2^n
  ∀ (P : Nat → Fin 3 → Nat) (M : Fin n → Fin 3 → Nat → Fin 3 → Fin 3 → Nat),
    (∀ x ≤ 15*n, (∑ c, P x c) = k ∧ ∀ c, 0 < P x c → allowed x c) →
    (∀ i j h, h < len j → ∀ c, M i j h c c = 0 ∧
       (∑ b, M i j h c b) = P (site i j h) c ∧
       (∑ a, M i j h a c) = P (site i j (h+1)) c) →
    P 0 1 = 1 → P (15*n) 1 = k →
    let pathMark := fun (i : Fin n) (j : Fin 3) =>
      ∑ h ∈ Finset.range (len j),
        (if h % 2 = 0 then (M i j h 0 2 : Int) else -(M i j h 2 0 : Int))
    let cycleMark := fun (i : Fin n) => pathMark i 0 - pathMark i 1
    ∀ r : Fin n, ∃! i : Fin n,
      ((2 : Int)^r.val ∣ cycleMark i) ∧ ¬ ((2 : Int)^(r.val+1) ∣ cycleMark i)
:= by
  open PEqualNP.Outside.L_lib_2253 in
  intro n hn len site allowed k P M hP hM hP0 hPn pathMark cycleMark
  have hlen : ∀ j, len j = lenF j := by
    intro j; simp only [len, lenF]; split_ifs <;> rfl
  have hsite : ∀ (i : Fin n) j h, site i j h = 15 * i.val + off j h := by
    intro i j h
    simp only [site, off, len, lenF]
    split_ifs <;> omega
  have hle : ∀ (i : Fin n) j h, h ≤ lenF j → 15 * i.val + off j h ≤ 15 * n := by
    intro i j h hh
    have := off_le j h hh
    have := i.isLt
    omega
  have st : ∀ i : Fin n, P (15 * i.val + 15) 1 ≤ 2 * P (15 * i.val + 0) 1 ∧
      (P (15 * i.val + 15) 1 = 2 * P (15 * i.val + 0) 1 →
      (M i 0 0 0 2 : ℤ) - M i 0 1 2 0 + M i 0 2 0 2 - M i 0 3 2 0
        - ((M i 1 0 0 2 : ℤ) - M i 1 1 2 0 + M i 1 2 0 2 - M i 1 3 2 0 + M i 1 4 0 2
          - M i 1 5 2 0) = P (15 * i.val + 0) 1) := by
    intro i
    have hi := i.isLt
    refine stage k (fun t c => P (15 * i.val + t) c) (M i) ?_ ?_ ?_ ?_ ?_ ?_
    · intro j h hh c
      have := hM i j h (by rw [hlen]; exact hh) c
      rw [hsite, hsite] at this
      exact this
    · intro j h c hpos hh hc1 hc2
      by_contra hne
      have hpos' : 0 < P (site i j h) c := by rw [hsite]; omega
      have hal := (hP (site i j h) (by rw [hsite]; exact hle i j h hh.le)).2 c hpos'
      exact (hal.2 i j h hpos (by rw [hlen]; exact hh) rfl).elim hc1 hc2
    · by_contra hne
      have hal := (hP (15 * i.val + 0) (by omega)).2 2 (by omega)
      exact hal.1 (by omega) rfl
    · exact (hP _ (by omega)).1
    · exact (hP _ (by omega)).1
    · exact (hP _ (by omega)).1
  let B : ℕ → ℕ := fun t => P (15 * t) 1
  have hB : ∀ t ≤ n, B t = 2 ^ t := by
    refine dbl n B ?_ hP0 hPn
    intro t ht
    have := (st ⟨t, ht⟩).1
    simp only [B]
    rw [show 15 * (t + 1) = 15 * t + 15 by ring]
    simpa using this
  have hc : ∀ i : Fin n, cycleMark i = 2 ^ i.val := by
    intro i
    have h1 := hB i.val i.isLt.le
    have h2 := hB (i.val + 1) i.isLt
    simp only [B] at h1 h2
    rw [show 15 * (i.val + 1) = 15 * i.val + 15 by ring] at h2
    have := (st i).2 (by simp only [add_zero]; rw [h1, h2]; ring)
    simp only [add_zero, h1] at this
    simp only [cycleMark, pathMark, len]
    simp [Finset.sum_range_succ]
    push_cast at this
    linarith
  intro r
  refine ⟨r, ?_, ?_⟩
  · beta_reduce
    rw [hc, powdvd, powdvd]
    omega
  · intro i hi
    rw [hc, powdvd, powdvd] at hi
    ext
    omega
