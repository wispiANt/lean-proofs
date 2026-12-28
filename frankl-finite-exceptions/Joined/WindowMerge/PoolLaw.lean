module

public import Mathlib.Data.Nat.Choose.Cast
public import Mathlib.Tactic.Positivity
public import Joined.WindowMerge.Poisson

@[expose] public section

open scoped BigOperators

namespace WindowMerge

noncomputable section

private theorem poisson_factorial_mass (l : ℝ) (k j : ℕ) :
    ((k+j).descFactorial k : ℝ) * poissonMass l (k+j) = l^k * poissonMass l j := by
  have hj : (k+j) - k = j := by omega
  have h := Nat.factorial_mul_descFactorial (Nat.le_add_right k j)
  rw [hj] at h
  have hc : (j.factorial : ℝ) * ((k+j).descFactorial k : ℝ) =
      ((k+j).factorial : ℝ) := by exact_mod_cast h
  have hjne : (j.factorial : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero j
  have hkne : ((k+j).factorial : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero (k+j)
  rw [poissonMass, poissonMass, pow_add, ← hc]
  field_simp

/-- The positive-degree falling factorial coefficient after mapping large counts to zero.
The cutoff `B` is an arbitrary natural number, including `⌊2*l⌋₊`. -/
theorem poisson_truncated_factorial_moment (l : ℝ) (B k : ℕ) :
    (∑ n ∈ Finset.range (B+1), (n.descFactorial k : ℝ) * poissonMass l n) =
      l^k * ∑ j ∈ Finset.range (B+1-k), poissonMass l j := by
  by_cases h : k ≤ B+1
  · let f (n : ℕ) := (n.descFactorial k : ℝ) * poissonMass l n
    change ∑ n ∈ Finset.range (B+1), f n = _
    have hcut : k + (B+1-k) = B+1 := by omega
    rw [← hcut, Finset.sum_range_add]
    have hzero : ∑ n ∈ Finset.range k, f n = 0 := by
      apply Finset.sum_eq_zero
      intro n hn
      simp [f, Nat.descFactorial_of_lt (Finset.mem_range.mp hn)]
    rw [hzero, zero_add, Finset.mul_sum, hcut]
    apply Finset.sum_congr rfl
    intro j _
    exact poisson_factorial_mass l k j
  · have hcut : B+1-k = 0 := by omega
    rw [hcut, Finset.range_zero, Finset.sum_empty, mul_zero]
    apply Finset.sum_eq_zero
    intro n hn
    have hn' := Finset.mem_range.mp hn
    simp [Nat.descFactorial_of_lt (show n < k by omega)]

theorem poisson_weighted_hasSum (l q : ℝ) :
    HasSum (fun n : ℕ => poissonMass l n * q^n) (Real.exp ((q-1)*l)) := by
  have h := (NormedSpace.expSeries_div_hasSum_exp (q*l)).mul_left (Real.exp (-l))
  convert h using 1
  · funext n
    rw [poissonMass, mul_pow]
    ring
  · rw [← Real.exp_eq_exp_ℝ, ← Real.exp_add]
    congr 1
    ring

/-- Chernoff controls the deficit of degree `k` after truncation.
The factor `(3/2)^k` can be summed against the exponential series. -/
theorem poisson_shifted_tail (l : ℝ) (hl : 0 ≤ l) (k : ℕ) :
    let tail := ∑' n : ℕ, if 2*l < (n : ℝ) + k then poissonMass l n else 0
    0 ≤ tail ∧ tail ≤ (3/2 : ℝ)^k * Real.exp (-l/6) := by
  dsimp only
  let q : ℝ := 3/2
  let f (n : ℕ) := if 2*l < (n : ℝ) + k then poissonMass l n else 0
  have hm (n : ℕ) : 0 ≤ poissonMass l n := by unfold poissonMass; positivity
  have hq : 0 < q := by norm_num [q]
  have hlog : (1/3 : ℝ) ≤ Real.log q := by
    have h := Real.one_sub_inv_le_log_of_pos hq
    norm_num [q] at h ⊢
    exact h
  have hnonneg (n : ℕ) : 0 ≤ f n := by
    dsimp [f]
    split <;> first | exact hm n | exact le_rfl
  have hbound (n : ℕ) :
      f n ≤ (q^k * Real.exp (-(2*l/3))) * (poissonMass l n * q^n) := by
    have hnon : 0 ≤ (q^k * Real.exp (-(2*l/3))) * (poissonMass l n * q^n) := by
      exact mul_nonneg (mul_nonneg (pow_nonneg hq.le _) (Real.exp_nonneg _))
        (mul_nonneg (hm n) (pow_nonneg hq.le _))
    dsimp only [f]
    split
    · rename_i hn
      have he : Real.exp (2*l/3) ≤ q^(n+k) := by
        rw [← Real.exp_log hq, ← Real.exp_nat_mul, Nat.cast_add]
        apply Real.exp_le_exp.mpr
        have h := mul_le_mul_of_nonneg_left hlog
          (add_nonneg (Nat.cast_nonneg n) (Nat.cast_nonneg k))
        linarith
      have hf := mul_le_mul_of_nonneg_left he (Real.exp_nonneg (-(2*l/3)))
      rw [← Real.exp_add, neg_add_cancel, Real.exp_zero, pow_add] at hf
      calc
        poissonMass l n = poissonMass l n * 1 := by ring
        _ ≤ poissonMass l n * (Real.exp (-(2*l/3)) * (q^n * q^k)) :=
          mul_le_mul_of_nonneg_left hf (hm n)
        _ = _ := by ring
    · exact hnon
  have hw := (poisson_weighted_hasSum l q).mul_left (q^k * Real.exp (-(2*l/3)))
  have hs := Summable.of_nonneg_of_le hnonneg hbound hw.summable
  refine ⟨tsum_nonneg hnonneg, ?_⟩
  calc
    ∑' n, f n ≤ ∑' n, (q^k * Real.exp (-(2*l/3))) * (poissonMass l n * q^n) :=
      hs.tsum_le_tsum hbound hw.summable
    _ = q^k * Real.exp (-l/6) := by
      rw [hw.tsum_eq, mul_assoc, ← Real.exp_add]
      congr 2
      dsimp [q]
      ring

/-- The finite Poisson mass in the surviving degree after truncation, written
as one minus the shifted tail. -/
theorem poisson_surviving_mass (l : ℝ) (hl : 0 ≤ l) (k : ℕ) :
    (∑ n ∈ Finset.range (⌊2*l⌋₊ + 1-k), poissonMass l n) =
      1 - ∑' n : ℕ, if 2*l < (n : ℝ) + k then poissonMass l n else 0 := by
  let B := ⌊2*l⌋₊ + 1-k
  let small (n : ℕ) := if n < B then poissonMass l n else 0
  let large (n : ℕ) := if 2*l < (n : ℝ) + k then poissonMass l n else 0
  have htest (n : ℕ) : n < B ↔ (n : ℝ) + k ≤ 2*l := by
    have hcast := Nat.le_floor_iff (n := n+k) (show 0 ≤ 2*l by positivity)
    rw [Nat.cast_add] at hcast
    dsimp [B]
    rw [← hcast]
    omega
  have hm (n : ℕ) : 0 ≤ poissonMass l n := by unfold poissonMass; positivity
  have hsum : HasSum (poissonMass l) 1 := by
    simpa using poisson_weighted_hasSum l 1
  have hs : Summable small := Summable.of_nonneg_of_le
    (fun n => by dsimp [small]; split <;> first | exact hm n | exact le_rfl)
    (fun n => by dsimp [small]; split <;> first | exact hm n | exact le_rfl)
    hsum.summable
  have ht : Summable large := Summable.of_nonneg_of_le
    (fun n => by dsimp [large]; split <;> first | exact hm n | exact le_rfl)
    (fun n => by dsimp [large]; split <;> first | exact hm n | exact le_rfl)
    hsum.summable
  have hparts : (fun n => small n + large n) = poissonMass l := by
    funext n
    simp only [small, large, htest]
    by_cases hn : (n : ℝ) + k ≤ 2*l
    · simp [hn, not_lt_of_ge hn]
    · simp [hn, lt_of_not_ge hn]
  have hfinite : (∑' n, small n) = ∑ n ∈ Finset.range B, poissonMass l n := by
    rw [tsum_eq_sum (s := Finset.range B)]
    · apply Finset.sum_congr rfl
      intro n hn
      simp [small, Finset.mem_range.mp hn]
    · intro n hn
      have hn' : ¬n < B := fun h => hn (Finset.mem_range.mpr h)
      simp [small, hn']
  have hadd := hs.tsum_add ht
  rw [hparts, hsum.tsum_eq, hfinite] at hadd
  change (∑ n ∈ Finset.range B, poissonMass l n) = 1 - ∑' n, large n
  linarith

/-- Uniform error after summing the positive-degree Poisson coefficient deficits.
The multiplier `g` is the normalized coefficient of the bounded test in the
pool density expansion. -/
theorem poisson_pool_series_error (l t : ℝ) (hl : 0 ≤ l) (ht : 0 ≤ t)
    (hsmall : t ≤ l/18) (K : ℕ) (g : ℕ → ℝ)
    (hg : ∀ k, |g k| ≤ 1) :
    |∑ k ∈ Finset.range K,
      (t^k / k.factorial) * g k *
        (∑' n : ℕ, if 2*l < (n : ℝ) + k then poissonMass l n else 0)| ≤
      Real.exp (-l/12) := by
  let q : ℝ := 3/2
  let tail (k : ℕ) := ∑' n : ℕ, if 2*l < (n : ℝ) + k then poissonMass l n else 0
  change |∑ k ∈ Finset.range K, (t^k / k.factorial) * g k * tail k| ≤ _
  have hseries : HasSum (fun k : ℕ => (q*t)^k / k.factorial) (Real.exp (q*t)) := by
    simpa only [Real.exp_eq_exp_ℝ] using (NormedSpace.expSeries_div_hasSum_exp (q*t))
  calc
    _ ≤ ∑ k ∈ Finset.range K, |(t^k / k.factorial) * g k * tail k| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ k ∈ Finset.range K, Real.exp (-l/6) * ((q*t)^k / k.factorial) := by
      apply Finset.sum_le_sum
      intro k _
      obtain ⟨hlo, hhi⟩ := poisson_shifted_tail l hl k
      change 0 ≤ tail k at hlo
      change tail k ≤ q^k * Real.exp (-l/6) at hhi
      have htk : 0 ≤ t^k / (k.factorial : ℝ) := by positivity
      rw [abs_mul, abs_mul, abs_of_nonneg htk, abs_of_nonneg hlo, mul_pow]
      calc
        _ ≤ (t^k / k.factorial) * 1 * tail k := by gcongr; exact hg k
        _ ≤ (t^k / k.factorial) * 1 * (q^k * Real.exp (-l/6)) := by gcongr
        _ = _ := by ring
    _ ≤ Real.exp (-l/6) * Real.exp (q*t) := by
      rw [← Finset.mul_sum]
      apply mul_le_mul_of_nonneg_left _ (Real.exp_nonneg _)
      rw [← hseries.tsum_eq]
      exact hseries.summable.sum_le_tsum _ (fun _ _ => by positivity)
    _ ≤ Real.exp (-l/12) := by
      rw [← Real.exp_add]
      apply Real.exp_le_exp.mpr
      dsimp [q]
      linarith

/-- The expectation polynomial after Poisson counts above twice the mean
are reset to zero. The constant coefficient is unaffected by truncation. -/
def truncatedPoissonSeries (l t : ℝ) (K : ℕ) (g : ℕ → ℝ) : ℝ :=
  ∑ k ∈ Finset.range K, (t^k / k.factorial) * g k *
    (if k = 0 then ((1 : ℕ) : ℝ) else
      ∑ n ∈ Finset.range (⌊l+l⌋₊ + 1-k), poissonMass l n)

private theorem poisson_series_comparison (l t : ℝ) (hl : 0 ≤ l) (ht : 0 ≤ t)
    (hsmall : t ≤ l/18) (K : ℕ) (g : ℕ → ℝ) (hg : ∀ k, |g k| ≤ 1) :
    |(∑ k ∈ Finset.range K, (t^k / k.factorial) * g k) -
      truncatedPoissonSeries l t K g| ≤ Real.exp (-l/12) := by
  let coeff (k : ℕ) := if k = 0 then 0 else g k
  have hcoeff (k : ℕ) : |coeff k| ≤ 1 := by
    by_cases hk : k = 0 <;> simp [coeff, hk, hg]
  simp only [truncatedPoissonSeries, ← two_mul l, Nat.cast_one]
  rw [← Finset.sum_sub_distrib]
  convert poisson_pool_series_error l t hl ht hsmall K coeff hcoeff using 2
  apply Finset.sum_congr rfl
  intro k _
  by_cases hk : k = 0
  · simp [coeff, hk]
  · simp only [coeff, hk, ite_false, poisson_surviving_mass l hl k]
    ring

/-- Changing the Poisson mean in the bounded-test expansion costs only
the two exponentially small truncation errors. -/
theorem poisson_pool_series_compare (l₁ l₂ t : ℝ) (ht : 0 ≤ t)
    (h₁ : t ≤ l₁/18) (h₂ : t ≤ l₂/18) (K : ℕ) (g : ℕ → ℝ)
    (hg : ∀ k, |g k| ≤ 1) :
    |truncatedPoissonSeries l₁ t K g - truncatedPoissonSeries l₂ t K g| ≤
      Real.exp (-l₁/12) + Real.exp (-l₂/12) := by
  let common := ∑ k ∈ Finset.range K, (t^k / k.factorial) * g k
  have hl₁ : 0 ≤ l₁ := by linarith
  have hl₂ : 0 ≤ l₂ := by linarith
  have hb₁ := poisson_series_comparison l₁ t hl₁ ht h₁ K g hg
  have hb₂ := poisson_series_comparison l₂ t hl₂ ht h₂ K g hg
  change |common - truncatedPoissonSeries l₁ t K g| ≤ _ at hb₁
  change |common - truncatedPoissonSeries l₂ t K g| ≤ _ at hb₂
  calc
    _ = |(truncatedPoissonSeries l₁ t K g - common) +
        (common - truncatedPoissonSeries l₂ t K g)| := by ring_nf
    _ ≤ |truncatedPoissonSeries l₁ t K g - common| +
        |common - truncatedPoissonSeries l₂ t K g| := abs_add_le _ _
    _ ≤ _ := by rw [abs_sub_comm (truncatedPoissonSeries l₁ t K g) common]; linarith

/-- Expand a pool density into coefficients indexed by the number of marked slots.
Exchangeability is only required after taking the expectation against the test. -/
theorem exchangeable_product_expectation {Ω : Type*}
    (expect : (Ω → ℝ) →ₗ[ℝ] ℝ) (x : ℕ → Ω → ℝ) (n : ℕ) (g : ℕ → ℝ)
    (hex : ∀ s ⊆ Finset.range n, expect (∏ j ∈ s, x j) = g s.card) :
    expect (∏ j ∈ Finset.range n, (1 + x j)) =
      ∑ k ∈ Finset.range (n+1), (n.choose k : ℝ) * g k := by
  rw [Finset.prod_one_add, map_sum, Finset.powerset_card_biUnion,
    Finset.sum_biUnion ((Finset.range n).pairwise_disjoint_powersetCard.set_pairwise _),
    Finset.card_range]
  apply Finset.sum_congr rfl
  intro k _
  calc
    _ = ∑ s ∈ (Finset.range n).powersetCard k, g k := by
      apply Finset.sum_congr rfl
      intro s hs
      obtain ⟨hsub, hcard⟩ := Finset.mem_powersetCard.mp hs
      rw [hex s hsub, hcard]
    _ = _ := by simp [Finset.card_powersetCard, nsmul_eq_mul]

/-- Normalize each coefficient in the falling-factorial expansion of the count
mixture, including the probability reset onto the zero count. -/
theorem poisson_count_mixture (l t : ℝ) (hl : 0 < l) (K : ℕ) (g : ℕ → ℝ) :
    let B := ⌊2*l⌋₊
    let coefficient (n k : ℕ) :=
      (n.descFactorial k : ℝ) * ((t/l)^k / k.factorial) * g k
    let value (n : ℕ) := ∑ k ∈ Finset.range K, if k = 0 then g 0 else coefficient n k
    (∑ k ∈ Finset.range K, if k = 0 then g 0 else 0) +
      (∑ n ∈ Finset.range (B+1), poissonMass l n *
        (value n - ∑ k ∈ Finset.range K, if k = 0 then g 0 else 0)) =
      truncatedPoissonSeries l t K g := by
  dsimp only
  simp only [← Finset.sum_sub_distrib, Finset.mul_sum]
  rw [Finset.sum_comm, ← Finset.sum_add_distrib]
  simp only [truncatedPoissonSeries, ← two_mul l, Nat.cast_one]
  apply Finset.sum_congr rfl
  intro k _
  by_cases hk : k = 0
  · simp [hk]
  · simp only [hk, ite_false, sub_zero, zero_add]
    let a := ((t/l)^k / (k.factorial : ℝ)) * g k
    have hprod (n : ℕ) :
        poissonMass l n * ((n.descFactorial k : ℝ) * ((t/l)^k / k.factorial) * g k) =
          a * ((n.descFactorial k : ℝ) * poissonMass l n) := by
      dsimp [a]
      ring
    simp_rw [hprod, ← Finset.mul_sum, poisson_truncated_factorial_moment]
    have hscale : (t/l)^k * l^k = t^k := by
      rw [← mul_pow, div_mul_cancel₀ t hl.ne']
    calc
      _ = ((t/l)^k * l^k / k.factorial) * g k *
          (∑ n ∈ Finset.range (⌊2*l⌋₊ + 1-k), poissonMass l n) := by
        dsimp [a]
        ring
      _ = _ := by rw [hscale]

/-- A single kind of exchangeable marked slot gives the same expectation
polynomial for every truncation mean. The linear functional includes the
test and the averaging over the reference configuration. -/
theorem active_poisson_expectation {Ω : Type*}
    (expect : (Ω → ℝ) →ₗ[ℝ] ℝ) (x : ℕ → Ω → ℝ) (l t : ℝ) (hl : 0 < l)
    (K : ℕ) (hK : ⌊2*l⌋₊ < K) (D : ℕ) (hD : ⌊2*l⌋₊ ≤ D) (g : ℕ → ℝ)
    (hex : ∀ s ⊆ Finset.range D, expect (∏ j ∈ s, x j) = g s.card) :
    expect 1 + (∑ n ∈ Finset.range (⌊2*l⌋₊ + 1), poissonMass l n *
      (expect (∏ j ∈ Finset.range n, (1 + (t/l) • x j)) - expect 1)) =
      truncatedPoissonSeries l t K g := by
  have hzero : expect 1 = g 0 := by
    simpa using hex ∅ (Finset.empty_subset _)
  have hconst : (∑ k ∈ Finset.range K, if k = 0 then g 0 else 0) = g 0 := by
    rw [Finset.sum_eq_single 0]
    · simp
    · intro k _ hk
      simp [hk]
    · intro hk
      exact (hk (Finset.mem_range.mpr (Nat.zero_lt_of_lt hK))).elim
  have hvalue (n : ℕ) (hn : n ≤ ⌊2*l⌋₊) :
      expect (∏ j ∈ Finset.range n, (1 + (t/l) • x j)) =
        ∑ k ∈ Finset.range K, if k = 0 then g 0 else
          (n.descFactorial k : ℝ) * ((t/l)^k / k.factorial) * g k := by
    have hsub : Finset.range n ⊆ Finset.range D :=
      Finset.range_subset_range.mpr (hn.trans hD)
    have hprod (s : Finset ℕ) :
        (∏ j ∈ s, (t/l) • x j) = (t/l)^s.card • (∏ j ∈ s, x j) := by
      ext ω
      simp only [Finset.prod_apply, Pi.smul_apply, smul_eq_mul, Finset.prod_mul_distrib,
        Finset.prod_const]
    have hscaled (s : Finset ℕ) (hs : s ⊆ Finset.range n) :
        expect (∏ j ∈ s, (t/l) • x j) = (t/l)^s.card * g s.card := by
      rw [hprod, map_smul, hex s (hs.trans hsub), smul_eq_mul]
    rw [exchangeable_product_expectation expect _ n (fun k => (t/l)^k * g k) hscaled]
    have hnk : Finset.range (n+1) ⊆ Finset.range K :=
      Finset.range_subset_range.mpr (by omega)
    rw [← Finset.sum_subset hnk]
    · apply Finset.sum_congr rfl
      intro k _
      by_cases hk : k = 0
      · simp [hk]
      · have hf : (k.factorial : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero k
        simp only [hk, ite_false, Nat.descFactorial_eq_factorial_mul_choose, Nat.cast_mul]
        field_simp
    · intro k _ hk
      have hlt : n < k := by
        have hnot : ¬ k < n+1 := fun h => hk (Finset.mem_range.mpr h)
        omega
      simp [Nat.ne_of_gt (Nat.zero_lt_of_lt hlt), Nat.descFactorial_of_lt hlt]
  rw [hzero, ← hconst]
  convert poisson_count_mixture l t hl K g using 2
  apply Finset.sum_congr rfl
  intro n hn
  rw [hvalue n (Nat.le_of_lt_succ (Finset.mem_range.mp hn)), hconst]

theorem exchangeable_poisson_expectation {Ω : Type*}
    (expect : (Ω → ℝ) →ₗ[ℝ] ℝ) (x : ℕ → Ω → ℝ) (l t : ℝ) (hl : 0 < l)
    (K : ℕ) (hK : ⌊2*l⌋₊ < K) (g : ℕ → ℝ)
    (hex : ∀ s ⊆ Finset.range K, expect (∏ j ∈ s, x j) = g s.card) :
    expect 1 + (∑ n ∈ Finset.range (⌊2*l⌋₊ + 1), poissonMass l n *
      (expect (∏ j ∈ Finset.range n, (1 + (t/l) • x j)) - expect 1)) =
      truncatedPoissonSeries l t K g := by
  exact active_poisson_expectation expect x l t hl K hK K hK.le g hex

private theorem poisson_factorial_hasSum (l : ℝ) (k : ℕ) :
    HasSum (fun n : ℕ => (n.descFactorial k : ℝ)*poissonMass l n) (l^k) := by
  let f (n : ℕ) := (n.descFactorial k : ℝ)*poissonMass l n
  have hm : HasSum (poissonMass l) 1 := by
    simpa using poisson_weighted_hasSum l 1
  have ht : HasSum (fun j => f (j+k)) (l^k) := by
    convert hm.mul_left (l^k) using 1
    · funext j
      dsimp only [f]
      rw [Nat.add_comm j k, poisson_factorial_mass]
    · rw [mul_one]
  have hzero : ∑ n ∈ Finset.range k, f n = 0 := by
    apply Finset.sum_eq_zero
    intro n hn
    simp [f, Nat.descFactorial_of_lt (Finset.mem_range.mp hn)]
  simpa [hzero] using (hasSum_nat_add_iff k).mp ht

set_option maxHeartbeats 350000 in
/-- Resetting counts above twice the Poisson mean to zero can only decrease
the quadratic deviation from the original mean. -/
theorem poisson_reset_centered_second_moment (l : ℝ) (hl : 0 ≤ l) :
    (∑' n : ℕ, ((if (n : ℝ) ≤ 2*l then (n : ℝ) else 0)-l)^2 * poissonMass l n) ≤ l := by
  let f (n : ℕ) := (n.descFactorial 2 : ℝ)*poissonMass l n
  let g (n : ℕ) := (n.descFactorial 1 : ℝ)*poissonMass l n
  let s (n : ℕ) := ((n : ℝ)-l)^2*poissonMass l n
  let t (n : ℕ) := ((if (n : ℝ) ≤ 2*l then (n : ℝ) else 0)-l)^2*poissonMass l n
  have hm : HasSum (poissonMass l) 1 := by simpa using poisson_weighted_hasSum l 1
  have hf : HasSum f (l^2) := poisson_factorial_hasSum l 2
  have hg : HasSum g l := by simpa only [pow_one] using poisson_factorial_hasSum l 1
  have hs : HasSum s l := by
    convert (hf.add (hg.mul_left (1-2*l))).add (hm.mul_left (l^2)) using 1
    · funext n
      have htwo : (n.descFactorial 2 : ℝ) = (n : ℝ)*((n : ℝ)-1) := by
        cases n with
        | zero => norm_num
        | succ n =>
          rw [Nat.descFactorial_succ, Nat.descFactorial_one, Nat.cast_mul, Nat.cast_succ]
          simp [mul_comm]
      dsimp only [f, g, s]
      rw [htwo, Nat.descFactorial_one]
      ring
    · ring
  have hmass (n : ℕ) : 0 ≤ poissonMass l n := by unfold poissonMass; positivity
  have ht0 (n : ℕ) : 0 ≤ t n := mul_nonneg (sq_nonneg _) (hmass n)
  have ht (n : ℕ) : t n ≤ s n := by
    dsimp only [s, t]
    split_ifs with hn
    · rfl
    · apply mul_le_mul_of_nonneg_right _ (hmass n)
      nlinarith only [mul_nonneg (show 0 ≤ (n : ℝ) by positivity)
        (show 0 ≤ (n : ℝ)-2*l by linarith [lt_of_not_ge hn])]
  calc
    ∑' n, t n ≤ ∑' n, s n :=
      (Summable.of_nonneg_of_le ht0 ht hs.summable).tsum_le_tsum ht hs.summable
    _ = l := hs.tsum_eq

end

end WindowMerge
