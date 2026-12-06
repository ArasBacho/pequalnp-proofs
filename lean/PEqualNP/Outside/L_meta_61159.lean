import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_61159

open MvPolynomial

def deg {h : ℕ} (μ : Fin h →₀ ℕ) : ℕ := ∑ j, μ j

theorem deg_add {h : ℕ} (μ ν : Fin h →₀ ℕ) : deg (μ + ν) = deg μ + deg ν := by
  simp [deg, Finset.sum_add_distrib]

theorem deg_smul {h : ℕ} (c : ℕ) (μ : Fin h →₀ ℕ) : deg (c • μ) = c * deg μ := by
  simp [deg, Finset.mul_sum]

def High {K : Type*} [CommRing K] {h : ℕ} (n : ℕ) (P : MvPolynomial (Fin h) K) : Prop :=
  ∀ μ, deg μ < n → P.coeff μ = 0

section high
variable {K : Type*} [CommRing K] {h : ℕ}

theorem high_mul {a b : ℕ} {P Q : MvPolynomial (Fin h) K} (hP : High a P) (hQ : High b Q) :
    High (a + b) (P * Q) := by
  intro μ hμ
  rw [MvPolynomial.coeff_mul]
  apply Finset.sum_eq_zero
  intro z hz
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at hz
  have hd := deg_add z.1 z.2
  rw [hz] at hd
  by_cases h1 : deg z.1 < a
  · rw [hP _ h1, zero_mul]
  · rw [hQ _ (by omega), mul_zero]

theorem high_add {a : ℕ} {P Q : MvPolynomial (Fin h) K} (hP : High a P) (hQ : High a Q) :
    High a (P + Q) := by
  intro μ hμ
  rw [MvPolynomial.coeff_add, hP μ hμ, hQ μ hμ, add_zero]

theorem high_sub {a : ℕ} {P Q : MvPolynomial (Fin h) K} (hP : High a P) (hQ : High a Q) :
    High a (P - Q) := by
  intro μ hμ
  rw [coeff_sub, hP μ hμ, hQ μ hμ, sub_zero]

theorem high_mono {a b : ℕ} {P : MvPolynomial (Fin h) K} (hab : a ≤ b) (hP : High b P) :
    High a P := fun μ hμ => hP μ (by omega)

theorem high_zero_any (P : MvPolynomial (Fin h) K) : High 0 P := fun μ hμ => absurd hμ (by omega)

theorem high_zero (a : ℕ) : High a (0 : MvPolynomial (Fin h) K) := fun μ _ => by simp

theorem high_monomial {a : ℕ} (w : Fin h →₀ ℕ) (c : K) (hw : a ≤ deg w) :
    High a (monomial w c) := by
  intro μ hμ
  rw [coeff_monomial]
  split_ifs with he
  · subst he; omega
  · rfl

theorem high_prod_sub_one {ι : Type*} [DecidableEq ι] {D : ℕ} (S : Finset ι)
    (P : ι → MvPolynomial (Fin h) K) (hS : ∀ s ∈ S, High D (P s - 1)) :
    High D (∏ s ∈ S, P s - 1) := by
  induction S using Finset.induction_on with
  | empty => simp [high_zero]
  | insert a S ha ih =>
    rw [Finset.prod_insert ha]
    have e : P a * ∏ s ∈ S, P s - 1 =
        (P a - 1) * (∏ s ∈ S, P s - 1) + ((P a - 1) + (∏ s ∈ S, P s - 1)) := by ring
    rw [e]
    have h1 := hS a (Finset.mem_insert_self a S)
    have h2 := ih (fun s hs => hS s (Finset.mem_insert_of_mem hs))
    exact high_add (high_mono (by omega) (high_mul h1 h2)) (high_add h1 h2)

theorem coeff_prod_low {ι : Type*} [DecidableEq ι] {D : ℕ} (S : Finset ι)
    (P : ι → MvPolynomial (Fin h) K) (hS : ∀ s ∈ S, High D (P s - 1))
    (μ : Fin h →₀ ℕ) (hμ : deg μ < D + D) :
    (∏ s ∈ S, P s - 1).coeff μ = ∑ s ∈ S, (P s - 1).coeff μ := by
  induction S using Finset.induction_on with
  | empty => simp
  | insert a S ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    have e : P a * ∏ s ∈ S, P s - 1 =
        (P a - 1) * (∏ s ∈ S, P s - 1) + ((P a - 1) + (∏ s ∈ S, P s - 1)) := by ring
    have h1 := hS a (Finset.mem_insert_self a S)
    have h2 := high_prod_sub_one S P (fun s hs => hS s (Finset.mem_insert_of_mem hs))
    rw [e, MvPolynomial.coeff_add, MvPolynomial.coeff_add, high_mul h1 h2 μ hμ, zero_add,
      ih (fun s hs => hS s (Finset.mem_insert_of_mem hs))]

end high

theorem binom {R : Type*} [CommRing R] (n : ℕ) (Y : R) :
    ∃ q, (1 + Y) ^ n = 1 + (n : R) * Y + Y * Y * q := by
  induction n with
  | zero => exact ⟨0, by simp⟩
  | succ n ih =>
    obtain ⟨q, hq⟩ := ih
    refine ⟨(n : R) + q + q * Y, ?_⟩
    rw [pow_succ, hq]
    push_cast
    ring

noncomputable abbrev Qp (p : ℕ) {h : ℕ} (w : Fin h →₀ ℕ) : MvPolynomial (Fin h) (ZMod p) :=
  1 + monomial w (1 : ZMod p)

theorem frob {p : ℕ} [Fact p.Prime] {h : ℕ} (w : Fin h →₀ ℕ) (j : ℕ) :
    Qp p w ^ (p ^ j) = Qp p (p ^ j • w) := by
  unfold Qp
  rw [add_pow_char_pow, one_pow, monomial_pow, one_pow]

theorem atom {p : ℕ} (hp : p.Prime) {h : ℕ} {a b : ℕ} {w w' : Fin h →₀ ℕ}
    (hw : ∃ j, ¬ p ∣ w j) (hw' : ∃ j, ¬ p ∣ w' j) (he : p ^ a • w = p ^ b • w') :
    a = b ∧ w = w' := by
  have key : ∀ {a b : ℕ} {w w' : Fin h →₀ ℕ}, (∃ j, ¬ p ∣ w j) → a ≤ b →
      p ^ a • w = p ^ b • w' → a = b ∧ w = w' := by
    intro a b w w' hw hab he
    obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le hab
    have hj : ∀ j, w j = p ^ c * w' j := by
      intro j
      have e := congrArg (fun f => f j) he
      simp only [Finsupp.smul_apply, smul_eq_mul, pow_add, mul_assoc] at e
      exact Nat.eq_of_mul_eq_mul_left (pow_pos hp.pos a) e
    rcases Nat.eq_zero_or_pos c with hc | hc
    · subst hc
      refine ⟨rfl, ?_⟩
      ext j
      simp [hj j]
    · obtain ⟨j, hj'⟩ := hw
      exact absurd (hj j ▸ Dvd.dvd.mul_right (dvd_pow_self p hc.ne') _) hj'
  rcases le_total a b with hab | hab
  · exact key hw hab he
  · obtain ⟨h1, h2⟩ := key hw' hab he.symm
    exact ⟨h1.symm, h2.symm⟩

theorem deg_pos {p h : ℕ} {w : Fin h →₀ ℕ} (hw : ∃ j, ¬ p ∣ w j) : 1 ≤ deg w := by
  obtain ⟨j, hj⟩ := hw
  have h0 : w j ≠ 0 := fun e => hj (e ▸ dvd_zero p)
  have : w j ≤ deg w := Finset.single_le_sum (fun i _ => Nat.zero_le (w i)) (Finset.mem_univ j)
  omega

theorem core {p : ℕ} [hp : Fact p.Prime] {t h : ℕ} (w : Fin t → (Fin h →₀ ℕ))
    (hw : Function.Injective w) (hprim : ∀ s, ∃ j, ¬ p ∣ w s j) (T T' U : Fin t → ℕ)
    (hT : ∀ s, T s ≤ U s) (hT' : ∀ s, T' s ≤ U s)
    (hc : ∀ s j, p ^ j ≤ U s → (∏ s, Qp p (w s) ^ T s).coeff (p ^ j • w s) =
      (∏ s, Qp p (w s) ^ T' s).coeff (p ^ j • w s)) : T = T' := by
  classical
  by_contra hne
  set S := Finset.univ.filter (fun s => T s ≠ T' s) with hSdef
  have memS : ∀ s, s ∈ S ↔ T s ≠ T' s := fun s => by simp [hSdef]
  have hS : S.Nonempty := by
    obtain ⟨s, hs⟩ := Function.ne_iff.mp hne
    exact ⟨s, (memS s).2 hs⟩
  let f : Fin t → ℕ := fun s => (T s - T' s) + (T' s - T s)
  let v : Fin t → ℕ := fun s => (f s).factorization p
  let n : Fin t → ℕ := fun s => f s / p ^ v s
  have hfn : ∀ s, p ^ (v s) * n s = f s := fun s => Nat.ordProj_mul_ordCompl_eq_self _ _
  have hn : ∀ s ∈ S, ¬ p ∣ n s := by
    intro s hs
    have := (memS s).1 hs
    exact Nat.not_dvd_ordCompl hp.out (by simp only [f]; omega)
  let δ : Fin t → ℕ := fun s => p ^ (v s) * deg (w s)
  obtain ⟨s0, hs0, hmin⟩ := S.exists_min_image δ hS
  set μ := p ^ (v s0) • w s0 with hμdef
  have hdegμ : deg μ = δ s0 := deg_smul _ _
  have hδpos : ∀ s, 1 ≤ δ s := fun s =>
    Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (pow_pos hp.out.pos _).ne'
      (Nat.one_le_iff_ne_zero.mp (deg_pos (hprim s))))
  have hfac : ∀ s ∈ S, ∃ R, Qp p (w s) ^ f s =
      1 + monomial (p ^ (v s) • w s) (n s : ZMod p) + R ∧ High (δ s + δ s) R := by
    intro s _
    obtain ⟨q, hq⟩ := binom (n s) (monomial (p ^ (v s) • w s) (1 : ZMod p))
    refine ⟨monomial (p ^ (v s) • w s) (1 : ZMod p) * monomial (p ^ (v s) • w s) (1 : ZMod p) * q,
      ?_, ?_⟩
    · rw [← hfn s, pow_mul, frob, Qp, hq]
      congr 2
      rw [← map_natCast (C : ZMod p →+* MvPolynomial (Fin h) (ZMod p)), C_mul_monomial, mul_one]
    · have h1 : High (δ s) (monomial (p ^ (v s) • w s) (1 : ZMod p)) :=
        high_monomial _ _ (by rw [deg_smul])
      have := high_mul (high_mul h1 h1) (high_zero_any q)
      simpa using this
  have hfactor : ∀ g : Fin t → ℕ, (∀ s, g s ≠ 0 → g s = f s ∧ s ∈ S) →
      High (δ s0) (∏ s, Qp p (w s) ^ g s - 1) ∧
      (∏ s, Qp p (w s) ^ g s - 1).coeff μ = if g s0 ≠ 0 then (n s0 : ZMod p) else 0 := by
    intro g hg
    have hP : ∀ s ∈ (Finset.univ : Finset (Fin t)), High (δ s0) (Qp p (w s) ^ g s - 1) ∧
        (Qp p (w s) ^ g s - 1).coeff μ = if s = s0 ∧ g s ≠ 0 then (n s0 : ZMod p) else 0 := by
      intro s _
      by_cases hgs : g s = 0
      · rw [hgs, pow_zero, sub_self]
        exact ⟨high_zero _, by simp [hgs]⟩
      · obtain ⟨hgf, hsS⟩ := hg s hgs
        obtain ⟨R, hR, hRh⟩ := hfac s hsS
        have hle : δ s0 ≤ δ s := hmin s hsS
        have e : Qp p (w s) ^ g s - 1 = monomial (p ^ (v s) • w s) (n s : ZMod p) + R := by
          rw [hgf, hR]; ring
        rw [e]
        refine ⟨high_add (high_monomial _ _ (by rw [deg_smul]; exact hle))
          (high_mono (by omega) hRh), ?_⟩
        rw [MvPolynomial.coeff_add, hRh μ (by have := hδpos s; omega), add_zero, coeff_monomial]
        by_cases heq : p ^ (v s) • w s = μ
        · obtain ⟨h1, h2⟩ := atom hp.out (hprim s) (hprim s0) heq
          have hss : s = s0 := hw h2
          subst hss
          rw [if_pos heq, if_pos ⟨rfl, hgs⟩]
        · rw [if_neg heq, if_neg]
          rintro ⟨rfl, _⟩
          exact heq rfl
    refine ⟨high_prod_sub_one _ _ (fun s hs => (hP s hs).1), ?_⟩
    rw [coeff_prod_low _ _ (fun s hs => (hP s hs).1) μ (by have := hδpos s0; omega)]
    rw [Finset.sum_congr rfl (fun s hs => (hP s hs).2)]
    rw [Finset.sum_eq_single s0]
    · simp
    · intro s _ hs; simp [hs]
    · intro hh; exact absurd (Finset.mem_univ s0) hh
  have hA := hfactor (fun s => T s - T' s) (fun s hs => ⟨by simp only [f]; omega,
    (memS s).2 (by omega)⟩)
  have hB := hfactor (fun s => T' s - T s) (fun s hs => ⟨by simp only [f]; omega,
    (memS s).2 (by omega)⟩)
  set C := ∏ s, Qp p (w s) ^ (min (T s) (T' s)) with hCdef
  have hC : High 1 (C - 1) := by
    apply high_prod_sub_one
    intro s _
    rw [Finset.pow_eq_prod_const]
    apply high_prod_sub_one
    intro _ _
    rw [Qp, add_sub_cancel_left]
    exact high_monomial _ _ (deg_pos (hprim s))
  have hsplit : ∀ T1 T2 : Fin t → ℕ, (∀ s, T1 s = min (T s) (T' s) + T2 s) →
      ∏ s, Qp p (w s) ^ T1 s = C * ∏ s, Qp p (w s) ^ T2 s := by
    intro T1 T2 hT12
    rw [hCdef, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl (fun s _ => by rw [hT12 s, pow_add])
  have hU : p ^ (v s0) ≤ U s0 := by
    have h1 := hfn s0
    have h2 : 1 ≤ n s0 := Nat.one_le_iff_ne_zero.mpr (fun e => hn s0 hs0 (e ▸ dvd_zero p))
    have h3 := hT s0
    have h4 := hT' s0
    have h5 : p ^ (v s0) ≤ p ^ (v s0) * n s0 := Nat.le_mul_of_pos_right _ h2
    simp only [f] at h1
    omega
  have hcs := hc s0 (v s0) hU
  rw [hsplit T (fun s => T s - T' s) (fun s => by omega),
    hsplit T' (fun s => T' s - T s) (fun s => by omega)] at hcs
  set A := ∏ s, Qp p (w s) ^ (T s - T' s)
  set B := ∏ s, Qp p (w s) ^ (T' s - T s)
  have e : C * A - C * B = (A - 1) - (B - 1) + (C - 1) * ((A - 1) - (B - 1)) := by ring
  have hz : (C * A - C * B).coeff μ = 0 := by rw [coeff_sub, hcs, sub_self]
  rw [e, MvPolynomial.coeff_add, high_mul hC (high_sub hA.1 hB.1) μ (by omega), add_zero, coeff_sub,
    hA.2, hB.2] at hz
  have hnz : (n s0 : ZMod p) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]; exact hn s0 hs0
  have hne0 := (memS s0).1 hs0
  rcases Nat.lt_or_gt_of_ne hne0 with hlt | hlt
  · rw [if_neg (by omega), if_pos (by omega), zero_sub, neg_eq_zero] at hz
    exact hnz hz
  · rw [if_pos (by omega), if_neg (by omega), sub_zero] at hz
    exact hnz hz

theorem expand {ι K : Type*} [CommRing K] {h : ℕ} (x : Finset ι) (E : ι → Fin h →₀ ℕ) :
    ∏ i ∈ x, (1 + monomial (E i) (1 : K)) = ∑ x' ∈ x.powerset, monomial (∑ i ∈ x', E i) 1 := by
  rw [Finset.prod_one_add]
  exact Finset.sum_congr rfl (fun t _ => (monomial_sum_one t E).symm)

theorem card_coeff {ι κ K : Type*} [CommRing K] {h : ℕ} (x : Finset ι) (y : Finset κ)
    (E : ι → Fin h →₀ ℕ) (V : κ → Fin h →₀ ℕ) (β : Fin h →₀ ℕ)
    (P : Finset ι × Finset κ → Prop) (inst : DecidablePred P)
    (hP : ∀ z, P z ↔ ∑ i ∈ z.1, E i + ∑ i ∈ z.2, V i = β) :
    ((@Finset.filter _ P inst (x.powerset ×ˢ y.powerset)).card : K) =
      ((∏ i ∈ x, (1 + monomial (E i) (1 : K))) * ∏ i ∈ y, (1 + monomial (V i) (1 : K))).coeff β := by
  classical
  rw [expand, expand, Finset.sum_mul_sum, ← Finset.sum_product', coeff_sum]
  simp_rw [monomial_mul, one_mul, coeff_monomial]
  rw [Finset.sum_boole]
  congr 2
  ext z
  simp only [Finset.mem_filter, hP]

theorem count_iff {ι κ : Type*} {p h : ℕ} (x x' : Finset ι) (y : Finset κ)
    (E : ι → Fin h →₀ ℕ) (V : κ → Fin h →₀ ℕ) (β : Fin h →₀ ℕ)
    (P : Finset ι × Finset κ → Prop) (inst : DecidablePred P)
    (hP : ∀ z, P z ↔ ∑ i ∈ z.1, E i + ∑ i ∈ z.2, V i = β) :
    (@Finset.filter _ P inst (x.powerset ×ˢ y.powerset)).card % p =
      (@Finset.filter _ P inst (x'.powerset ×ˢ y.powerset)).card % p ↔
    ((∏ i ∈ x, (1 + monomial (E i) (1 : ZMod p))) *
        ∏ i ∈ y, (1 + monomial (V i) (1 : ZMod p))).coeff β =
      ((∏ i ∈ x', (1 + monomial (E i) (1 : ZMod p))) *
        ∏ i ∈ y, (1 + monomial (V i) (1 : ZMod p))).coeff β := by
  rw [← ZMod.natCast_eq_natCast_iff', card_coeff x y E V β P inst hP,
    card_coeff x' y E V β P inst hP]

theorem mobius {κ K : Type*} [CommRing K] {h : ℕ} (D : MvPolynomial (Fin h) K)
    (V : κ → Fin h →₀ ℕ) (β : Fin h →₀ ℕ)
    (hD : ∀ y : Finset κ, (D * ∏ i ∈ y, (1 + monomial (V i) (1 : K))).coeff β = 0)
    (y : Finset κ) : (D * monomial (∑ i ∈ y, V i) (1 : K)).coeff β = 0 := by
  classical
  have e : monomial (∑ i ∈ y, V i) (1 : K) = ∑ t ∈ y.powerset,
      (∏ i ∈ t, (1 + monomial (V i) (1 : K))) * ∏ i ∈ y \ t, (-1 : MvPolynomial (Fin h) K) := by
    rw [monomial_sum_one, ← Finset.prod_add]
    exact Finset.prod_congr rfl (fun i _ => by ring)
  rw [e, Finset.mul_sum, coeff_sum]
  apply Finset.sum_eq_zero
  intro t _
  rw [Finset.prod_const]
  rcases neg_one_pow_eq_or (MvPolynomial (Fin h) K) (y \ t).card with hh | hh <;> rw [hh]
  · rw [mul_one, hD]
  · rw [mul_neg_one, mul_neg, coeff_neg, hD, neg_zero]

theorem frobF {p : ℕ} [Fact p.Prime] {m t h : ℕ} (u : Fin t → Fin h →₀ ℕ) (a : Fin m → Fin t)
    (k : Fin m → ℕ) (x : Finset (Fin m)) (inst : ∀ s, DecidablePred (fun i => a i = s)) :
    ∏ i ∈ x, (1 + monomial (p ^ (k i) • u (a i)) (1 : ZMod p)) =
      ∏ s, Qp p (u s) ^ (∑ i ∈ @Finset.filter _ (fun i => a i = s) (inst s) x, p ^ (k i)) := by
  rw [← Finset.prod_fiberwise_of_maps_to (g := a) (t := Finset.univ)
    (fun i _ => Finset.mem_univ _)]
  apply Finset.prod_congr rfl
  intro s _
  rw [← Finset.prod_pow_eq_pow_sum, Finset.filter_congr_decidable]
  apply Finset.prod_congr rfl
  intro i hi
  rw [frob, ← (Finset.mem_filter.1 hi).2]

end PEqualNP.Outside.L_meta_61159

theorem PEqualNP.Outside.L_meta_61159 :
letI : ∀ P : Prop, Decidable P := Classical.propDecidable
∀ (p h t m r : Nat), p.Prime →
  ∀ (u : Fin t → Fin h → Nat) (a : Fin m → Fin t) (k : Fin m → Nat)
    (v : Fin r → Fin h → Nat) (b : Fin h → Nat),
  Function.Injective u → (∀ s, ∃ j, ¬p ∣ u s j) →
  let X := Finset (Fin m)
  let Y := Finset (Fin r)
  let total := fun (x : X) (s : Fin t) => ∑ i ∈ x.filter (fun i => a i = s), p^(k i)
  let right := fun (y : Y) (j : Fin h) => ∑ i ∈ y, v i j
  let hit := fun (x : X) (y : Y) => ∀ j,
    (∑ i ∈ x, p^(k i) * u (a i) j) + right y j = b j
  let count := fun (x : X) (y : Y) => (((x.powerset ×ˢ y.powerset).filter
    (fun z => hit z.1 z.2)).card % p)
  let states := ∏ s : Fin t, (((Finset.univ : X).powerset).image (fun x => total x s)).card
  (∀ (s : Fin t) (j : Nat), p^j ≤ total Finset.univ s →
    ∃ y : Y, ∀ l, p^j * u s l + right y l = b l) →
  (∀ x x' : X, (∀ y : Y, count x y = count x' y) ↔ total x = total x') ∧
  (∀ d : Nat, (∃ enc : X → Fin d, ∃ dec : Fin d → Y → Nat,
    ∀ x y, dec (enc x) y = count x y) ↔ states ≤ d) := by
  intro p h t m r hp u a k v b hu hprim X Y total right hit count states hcat
  letI : ∀ P : Prop, Decidable P := Classical.propDecidable
  haveI : Fact p.Prime := ⟨hp⟩
  let wv : Fin t → Fin h →₀ ℕ := fun s => Finsupp.equivFunOnFinite.symm (u s)
  let Vv : Fin r → Fin h →₀ ℕ := fun i => Finsupp.equivFunOnFinite.symm (v i)
  let β : Fin h →₀ ℕ := Finsupp.equivFunOnFinite.symm b
  let E : Fin m → Fin h →₀ ℕ := fun i => p ^ (k i) • wv (a i)
  let F : X → MvPolynomial (Fin h) (ZMod p) := fun x =>
    ∏ i ∈ x, (1 + MvPolynomial.monomial (E i) (1 : ZMod p))
  let G : Y → MvPolynomial (Fin h) (ZMod p) := fun y =>
    ∏ i ∈ y, (1 + MvPolynomial.monomial (Vv i) (1 : ZMod p))
  have hP : ∀ z : X × Y, hit z.1 z.2 ↔ ∑ i ∈ z.1, E i + ∑ i ∈ z.2, Vv i = β := by
    intro z
    simp only [hit, right, E, wv, Vv, β, Finsupp.ext_iff, Finsupp.add_apply,
      Finset.sum_apply', Finsupp.smul_apply, smul_eq_mul,
      Finsupp.coe_equivFunOnFinite_symm]
  have hcnt : ∀ x x' y, count x y = count x' y ↔
      (F x * G y).coeff β = (F x' * G y).coeff β := fun x x' y =>
    PEqualNP.Outside.L_meta_61159.count_iff x x' y E Vv β (fun z => hit z.1 z.2) _ hP
  have hF : ∀ x, F x = ∏ s, PEqualNP.Outside.L_meta_61159.Qp p (wv s) ^ total x s :=
    fun x => PEqualNP.Outside.L_meta_61159.frobF wv a k x _
  have part1 : ∀ x x' : X, (∀ y : Y, count x y = count x' y) ↔ total x = total x' := by
    intro x x'
    constructor
    · intro hxy
      have h1 : ∀ y : Y, ((F x - F x') * G y).coeff β = 0 := fun y => by
        rw [sub_mul, MvPolynomial.coeff_sub, sub_eq_zero]
        exact (hcnt x x' y).1 (hxy y)
      have h2 := PEqualNP.Outside.L_meta_61159.mobius (F x - F x') Vv β h1
      have hle : ∀ x : X, ∀ s, total x s ≤ total Finset.univ s := fun x s =>
        Finset.sum_le_sum_of_subset (Finset.filter_subset_filter _ (Finset.subset_univ x))
      apply PEqualNP.Outside.L_meta_61159.core wv (fun s s' e => hu (Finsupp.equivFunOnFinite.symm.injective e))
        (fun s => hprim s) (total x) (total x') (total Finset.univ) (hle x) (hle x')
      intro s j hj
      obtain ⟨y, hy⟩ := hcat s j hj
      have hyβ : p ^ j • wv s + ∑ i ∈ y, Vv i = β := by
        ext l
        simp only [wv, Vv, β, Finsupp.add_apply, Finset.sum_apply', Finsupp.smul_apply,
          smul_eq_mul, Finsupp.coe_equivFunOnFinite_symm]
        exact hy l
      have h3 := h2 y
      rw [sub_mul, MvPolynomial.coeff_sub, sub_eq_zero, MvPolynomial.coeff_mul_monomial',
        MvPolynomial.coeff_mul_monomial', ← hyβ, if_pos le_add_self, if_pos le_add_self, add_tsub_cancel_right,
        mul_one, mul_one, hF, hF] at h3
      exact h3
    · intro hT y
      exact (hcnt x x' y).2 (by rw [hF x, hF x', hT])
  refine ⟨part1, ?_⟩
  intro d
  have hImg : ((Finset.univ : Finset X).image total).card = states := by
    show _ = ∏ s : Fin t, (((Finset.univ : X).powerset).image (fun x => total x s)).card
    rw [← Fintype.card_piFinset]
    congr 1
    ext g
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Fintype.mem_piFinset,
      Finset.powerset_univ]
    constructor
    · rintro ⟨x, rfl⟩ s
      exact ⟨x, rfl⟩
    · intro hg
      choose xs hxs using hg
      refine ⟨Finset.univ.filter (fun i => i ∈ xs (a i)), ?_⟩
      funext s
      rw [← hxs s]
      show ∑ i ∈ (Finset.univ.filter (fun i => i ∈ xs (a i))).filter (fun i => a i = s), p ^ (k i)
        = ∑ i ∈ (xs s).filter (fun i => a i = s), p ^ (k i)
      congr 1
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨h1, rfl⟩; exact ⟨h1, rfl⟩
      · rintro ⟨h1, rfl⟩; exact ⟨h1, rfl⟩
  constructor
  · rintro ⟨enc, dec, hed⟩
    rw [← hImg]
    have hsame : ∀ x x', enc x = enc x' → total x = total x' := fun x x' he =>
      (part1 x x').1 (fun y => by rw [← hed x y, ← hed x' y, he])
    let Gm : Fin d → (Fin t → ℕ) := fun c =>
      if hc : ∃ x, enc x = c then total hc.choose else fun _ => 0
    have hGE : ∀ x, Gm (enc x) = total x := by
      intro x
      have hc : ∃ x', enc x' = enc x := ⟨x, rfl⟩
      simp only [Gm, dif_pos hc]
      exact hsame _ _ hc.choose_spec
    calc ((Finset.univ : Finset X).image total).card
        = (((Finset.univ : Finset X).image enc).image Gm).card := by
          rw [Finset.image_image]
          congr 1
          ext g
          simp only [Finset.mem_image, Finset.mem_univ, true_and, Function.comp, hGE]
      _ ≤ ((Finset.univ : Finset X).image enc).card := Finset.card_image_le
      _ ≤ (Finset.univ : Finset (Fin d)).card := Finset.card_le_univ _
      _ = d := Finset.card_fin d
  · intro hd
    rw [← hImg] at hd
    let eqv := ((Finset.univ : Finset X).image total).equivFin
    let enc : X → Fin d := fun x =>
      Fin.castLE hd (eqv ⟨total x, Finset.mem_image_of_mem _ (Finset.mem_univ x)⟩)
    refine ⟨enc, fun c y => if hc : ∃ x, enc x = c then count hc.choose y else 0, ?_⟩
    intro x y
    have hc : ∃ x', enc x' = enc x := ⟨x, rfl⟩
    simp only [dif_pos hc]
    have h1 := eqv.injective (Fin.castLE_injective hd hc.choose_spec)
    have ht : total hc.choose = total x := congrArg Subtype.val h1
    exact (part1 _ _).2 ht y
