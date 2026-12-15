module

public import Mathlib

@[expose] public section

/-!
# Difference-of-squares fibres

`rootPairs B D` is the set of `(a, b) ∈ [1, B]²` with `a² - b² = D`. For `D ≠ 0` the map
`(a, b) ↦ |a - b|` injects it into the divisors of `|D|` (the sign of `D` fixes the sign of `a - b`,
and cancelling `a - b ≠ 0` recovers `a + b`). An elementary bound `τ(n)^4 ≤ 256^16 * n`, from the
factorisation, then gives `card ≤ 2^32 * T` whenever `|D| ≤ T^4`.
-/

namespace Alweiss

/-- Ordered pairs `(a, b) ∈ [1, B]²` with `a² - b² = D`. -/
def rootPairs (B : ℕ) (D : ℤ) : Finset (ℕ × ℕ) :=
  ((Finset.Icc 1 B) ×ˢ (Finset.Icc 1 B)).filter (fun p => (p.1 : ℤ) ^ 2 - (p.2 : ℤ) ^ 2 = D)

theorem mem_rootPairs {B : ℕ} {D : ℤ} {a b : ℕ} :
    (a, b) ∈ rootPairs B D ↔
      ((1 ≤ a ∧ a ≤ B) ∧ (1 ≤ b ∧ b ≤ B)) ∧ (a : ℤ) ^ 2 - (b : ℤ) ^ 2 = D := by
  simp only [rootPairs, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]

/-- Step 1: for `D ≠ 0`, `(a, b) ↦ |a - b|` injects `rootPairs B D` into the divisors of `|D|`.
Everything is done in `ℤ`; no natural subtraction occurs. -/
theorem rootPairs_card_le_divisors (B : ℕ) (D : ℤ) (hD : D ≠ 0) :
    (rootPairs B D).card ≤ D.natAbs.divisors.card := by
  apply Finset.card_le_card_of_injOn (fun p : ℕ × ℕ => ((p.1 : ℤ) - (p.2 : ℤ)).natAbs)
  · intro p hp
    obtain ⟨a, b⟩ := p
    have hp' := mem_rootPairs.mp (Finset.mem_coe.mp hp)
    rw [Finset.mem_coe, Nat.mem_divisors]
    refine ⟨?_, Int.natAbs_ne_zero.mpr hD⟩
    exact Int.natAbs_dvd_natAbs.mpr ⟨(a : ℤ) + b, by rw [← hp'.2]; ring⟩
  · intro p hp q hq hpq
    obtain ⟨a, b⟩ := p
    obtain ⟨c, d⟩ := q
    have hp' := mem_rootPairs.mp (Finset.mem_coe.mp hp)
    have hq' := mem_rootPairs.mp (Finset.mem_coe.mp hq)
    have hpD := hp'.2
    have hqD := hq'.2
    have ha : (1 : ℤ) ≤ a := by exact_mod_cast hp'.1.1.1
    have hb : (1 : ℤ) ≤ b := by exact_mod_cast hp'.1.2.1
    have hc : (1 : ℤ) ≤ c := by exact_mod_cast hq'.1.1.1
    have hd : (1 : ℤ) ≤ d := by exact_mod_cast hq'.1.2.1
    simp only at hpq
    rcases Int.natAbs_eq_natAbs_iff.mp hpq with h | h
    · -- same sign: cancel the nonzero factor `a - b` to recover the sum
      have hx : (a : ℤ) - b ≠ 0 := by
        intro h0
        apply hD
        rw [← hpD]
        linear_combination ((a : ℤ) + b) * h0
      have hm : ((a : ℤ) - b) * (a + b) = ((a : ℤ) - b) * (c + d) := by
        linear_combination hpD - hqD - ((c : ℤ) + d) * h
      have hs := mul_left_cancel₀ hx hm
      have hac : (a : ℤ) = c := by linarith
      have hbd : (b : ℤ) = d := by linarith
      have hac' : a = c := by exact_mod_cast hac
      have hbd' : b = d := by exact_mod_cast hbd
      rw [hac', hbd']
    · -- opposite signs force `D = 0`, since `a + b + c + d > 0`
      exfalso
      have hm : ((a : ℤ) - b) * (a + b + c + d) = 0 := by
        linear_combination hpD - hqD + ((c : ℤ) + d) * h
      rcases mul_eq_zero.mp hm with h0 | h0
      · apply hD
        rw [← hpD]
        linear_combination ((a : ℤ) + b) * h0
      · linarith

/-- `D = 0` is rightly excluded: the diagonal makes the zero fibre grow with `B`. -/
theorem rootPairs_zero_card (B : ℕ) : B ≤ (rootPairs B 0).card := by
  have h := Finset.card_le_card_of_injOn (fun a : ℕ => (a, a)) (s := Finset.Icc 1 B)
    (t := rootPairs B 0) (by
      intro a ha
      have ha' := Finset.mem_Icc.mp (Finset.mem_coe.mp ha)
      rw [Finset.mem_coe, mem_rootPairs]
      exact ⟨⟨ha', ha'⟩, by ring⟩) (by
      intro a _ b _ hab
      exact (Prod.mk.inj hab).1)
  simpa using h

theorem zero_fibre_unbounded (K T : ℕ) : ∃ B, K * T < (rootPairs B 0).card :=
  ⟨K * T + 1, Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (rootPairs_zero_card _)⟩

/-! Step 2: a crude divisor bound `τ(n)^4 ≤ 256^16 * n`. -/

theorem succ_pow_four_le_sixteen_pow (e : ℕ) : (e + 1) ^ 4 ≤ 16 ^ e := by
  induction e with
  | zero => norm_num
  | succ k ih =>
    have h1 : (k + 1 + 1) ^ 4 ≤ 16 * (k + 1) ^ 4 :=
      Nat.le.intro (by ring : (k + 1 + 1) ^ 4 + (15 * k ^ 4 + 56 * k ^ 3 + 72 * k ^ 2 + 32 * k)
        = 16 * (k + 1) ^ 4)
    calc (k + 1 + 1) ^ 4 ≤ 16 * (k + 1) ^ 4 := h1
      _ ≤ 16 * 16 ^ k := Nat.mul_le_mul_left _ ih
      _ = 16 ^ (k + 1) := by ring

theorem six_add_pow_four_le (m : ℕ) : (m + 6) ^ 4 ≤ 256 * 2 ^ (m + 5) := by
  induction m with
  | zero => norm_num
  | succ m ih =>
    have h1 : (m + 1 + 6) ^ 4 ≤ 2 * (m + 6) ^ 4 :=
      Nat.le.intro (by ring : (m + 1 + 6) ^ 4 + (m ^ 4 + 20 * m ^ 3 + 138 * m ^ 2 + 356 * m + 191)
        = 2 * (m + 6) ^ 4)
    calc (m + 1 + 6) ^ 4 ≤ 2 * (m + 6) ^ 4 := h1
      _ ≤ 2 * (256 * 2 ^ (m + 5)) := Nat.mul_le_mul_left _ ih
      _ = 256 * 2 ^ (m + 1 + 5) := by ring

theorem succ_pow_four_le_two_pow (e : ℕ) : (e + 1) ^ 4 ≤ 256 * 2 ^ e := by
  rcases Nat.lt_or_ge e 5 with h | h
  · interval_cases e <;> norm_num
  · obtain ⟨m, rfl⟩ : ∃ m, e = m + 5 := ⟨e - 5, by omega⟩
    calc (m + 5 + 1) ^ 4 = (m + 6) ^ 4 := by ring
      _ ≤ 256 * 2 ^ (m + 5) := six_add_pow_four_le m

/-- Prime-power estimate: `(e+1)^4 ≤ c_p * p^e`, with `c_p = 256` for `p < 16` and `1` otherwise. -/
theorem prime_pow_estimate (p e : ℕ) (hp : 2 ≤ p) :
    (e + 1) ^ 4 ≤ (if p < 16 then 256 else 1) * p ^ e := by
  split_ifs with h
  · calc (e + 1) ^ 4 ≤ 256 * 2 ^ e := succ_pow_four_le_two_pow e
      _ ≤ 256 * p ^ e := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hp e)
  · rw [one_mul]
    calc (e + 1) ^ 4 ≤ 16 ^ e := succ_pow_four_le_sixteen_pow e
      _ ≤ p ^ e := Nat.pow_le_pow_left (by omega) e

theorem divisors_card_pow_four_le (n : ℕ) (hn : n ≠ 0) :
    n.divisors.card ^ 4 ≤ 256 ^ 16 * n := by
  rw [Nat.card_divisors hn, ← Finset.prod_pow]
  have hpr : ∀ p ∈ n.factorization.support, p.Prime := fun p hp =>
    Nat.prime_of_mem_primeFactors (by rwa [Nat.support_factorization] at hp)
  have hprod : n.factorization.prod (fun p e => p ^ e) = n := by
    apply Nat.eq_of_factorization_eq
    · rw [Finsupp.prod]
      exact Finset.prod_ne_zero_iff.mpr (fun p hp => pow_ne_zero _ (hpr p hp).ne_zero)
    · exact hn
    · intro p
      rw [Nat.prod_pow_factorization_eq_self hpr]
  have hself : ∏ p ∈ n.primeFactors, p ^ n.factorization p = n := by
    conv_rhs => rw [← hprod]
    rw [Finsupp.prod, Nat.support_factorization]
  have hsmall : ∏ p ∈ n.primeFactors, (if p < 16 then 256 else 1) ≤ 256 ^ 16 := by
    rw [← Finset.prod_filter, Finset.prod_const]
    have hsub : n.primeFactors.filter (fun p => p < 16) ⊆ Finset.range 16 :=
      fun p hp => Finset.mem_range.mpr (Finset.mem_filter.mp hp).2
    exact Nat.pow_le_pow_right (by norm_num)
      ((Finset.card_le_card hsub).trans (Finset.card_range 16).le)
  calc ∏ p ∈ n.primeFactors, (n.factorization p + 1) ^ 4
      ≤ ∏ p ∈ n.primeFactors, ((if p < 16 then 256 else 1) * p ^ n.factorization p) := by
        have hloc : ∀ p ∈ n.primeFactors, (n.factorization p + 1) ^ 4
            ≤ (if p < 16 then 256 else 1) * p ^ n.factorization p :=
          fun p hp => prime_pow_estimate p _ (Nat.prime_of_mem_primeFactors hp).two_le
        exact Finset.prod_le_prod hloc
    _ = (∏ p ∈ n.primeFactors, (if p < 16 then 256 else 1)) * n := by
        rw [Finset.prod_mul_distrib, hself]
    _ ≤ 256 ^ 16 * n := Nat.mul_le_mul_right _ hsmall

/-- Reusable divisor bound: `0 < n ≤ T^4` gives `τ(n) ≤ 2^32 * T`. -/
theorem divisors_card_le (n T : ℕ) (hn : n ≠ 0) (hT : n ≤ T ^ 4) :
    n.divisors.card ≤ 2 ^ 32 * T := by
  by_contra hc
  rw [not_le] at hc
  have h1 : (2 ^ 32 * T) ^ 4 < n.divisors.card ^ 4 := Nat.pow_lt_pow_left hc (by norm_num)
  have h2 : n.divisors.card ^ 4 ≤ 256 ^ 16 * T ^ 4 :=
    (divisors_card_pow_four_le n hn).trans (Nat.mul_le_mul_left _ hT)
  have h3 : (2 ^ 32 * T) ^ 4 = 256 ^ 16 * T ^ 4 := by ring
  rw [h3] at h1
  exact absurd (h1.trans_le h2) (lt_irrefl _)

/-- Main result. -/
theorem square_fibre_bound :
    ∃ K : ℕ, 0 < K ∧ ∀ (T B : ℕ) (D : ℤ), D ≠ 0 →
      D.natAbs ≤ T ^ 4 → (rootPairs B D).card ≤ K * T :=
  ⟨2 ^ 32, by norm_num, fun T B D hD hT =>
    (rootPairs_card_le_divisors B D hD).trans
      (divisors_card_le D.natAbs T (Int.natAbs_ne_zero.mpr hD) hT)⟩

end Alweiss
