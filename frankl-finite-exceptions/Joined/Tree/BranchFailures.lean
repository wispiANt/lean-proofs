module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Tactic

@[expose] public section

open Finset

namespace WindowTree

private theorem geometric_branch_bound (ρ : ℝ) (hρ : 0 ≤ ρ) (hρ₁ : ρ < 1) (d : ℕ) :
    (∑ i ∈ range d, ρ ^ i) ≤ 1 / (1 - ρ) := by
  apply (le_div_iff₀ (sub_pos.mpr hρ₁)).mpr
  have h (k : ℕ) : (∑ i ∈ range k, ρ ^ i) * (1 - ρ) = 1 - ρ ^ k := by
    induction k with
    | zero => simp
    | succ k ih => rw [sum_range_succ, add_mul, ih, pow_succ]; ring
  rw [h]
  exact sub_le_self 1 (pow_nonneg hρ d)

private theorem branch_initial_count (B d : ℕ) :
    (∑ i ∈ range d, if i < B then (1 : ℝ) else 0) ≤ B := by
    rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]
    exact_mod_cast (show ((range d).filter (· < B)).card ≤ B by
      calc
        _ ≤ (range B).card := card_le_card (fun i hi => mem_range.mpr (mem_filter.mp hi).2)
        _ = B := card_range B)

/-- Along a branch with factor at least 5/4, the leading contribution has
an absolute coefficient. The bounded initial sizes absorb the polynomial
remainders, and the remaining sizes use the entropy bound. -/
theorem branch_failure_sum {q J B d : ℕ} (hq : 0 < q) (hJ : 2 ≤ J)
    (b : ℕ → ℕ) (p : ℕ → ℝ) (C c κ δ : ℝ)
    (hC : 0 ≤ C) (hκ : 0 < κ) (hδ : 0 < δ) (hδ₁ : δ ≤ 1)
    (hsmall : δ ^ (κ / 2) ≤ 1 / 2) (hB : 2 ≤ (κ / 2) * B)
    (hsize : ∀ i ∈ range d, (q : ℝ) * (5 / 4) ^ i ≤ b i)
    (hindex : ∀ i ∈ range d, i ≤ b i)
    (hpoly : ∀ i ∈ range d,
      p i ≤ 16 * (δ / (b i : ℝ) ^ (J - 1)) + C * b i * δ ^ (1 + c) +
        18 * (b i : ℝ) ^ 2 * δ ^ 2)
    (hexp : ∀ i ∈ range d, B ≤ b i → p i ≤ δ ^ (κ * b i)) :
    (∑ i ∈ range d, p i) ≤ 80 * (δ / (q : ℝ) ^ (J - 1)) +
      ((C * B + 18 * (B : ℝ) ^ 2) * B + 2) * δ ^ (1 + min c 1) := by
  let A : ℝ := 16 * (δ / (q : ℝ) ^ (J - 1))
  let D : ℝ := (C * B + 18 * (B : ℝ) ^ 2) * δ ^ (1 + min c 1)
  let E : ℝ := δ ^ (1 + min c 1)
  have hA : 0 ≤ A := by positivity
  have hE : 0 ≤ E := by positivity
  have hD : 0 ≤ D := by positivity
  have hδ₂ : δ ^ (2 : ℕ) ≤ E := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_ge hδ hδ₁ (by simp; linarith [min_le_right c 1])
  have hδc : δ ^ (1 + c) ≤ E :=
    Real.rpow_le_rpow_of_exponent_ge hδ hδ₁ (by linarith [min_le_left c 1])
  have hgeom (i : ℕ) (hi : i ∈ range d) :
      16 * (δ / (b i : ℝ) ^ (J - 1)) ≤ A * (4 / 5) ^ i := by
    have hq' : (0 : ℝ) < q := by exact_mod_cast hq
    have hs : (1 : ℝ) ≤ (5 / 4) ^ i := one_le_pow₀ (by norm_num)
    have hpos : 0 < (q : ℝ) * (5 / 4) ^ i := mul_pos hq' (by positivity)
    have hg := pow_le_pow_left₀ hpos.le (hsize i hi) (J - 1)
    have hm : ((5 / 4 : ℝ) ^ i) ≤ ((5 / 4 : ℝ) ^ i) ^ (J - 1) := by
      simpa only [pow_one] using pow_le_pow_right₀ hs (show 1 ≤ J - 1 by omega)
    have hden : (q : ℝ) ^ (J - 1) * (5 / 4 : ℝ) ^ i ≤ (b i : ℝ) ^ (J - 1) := by
      rw [mul_pow] at hg
      exact (mul_le_mul_of_nonneg_left hm (by positivity)).trans hg
    calc
      _ ≤ 16 * (δ / ((q : ℝ) ^ (J - 1) * (5 / 4 : ℝ) ^ i)) :=
        mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left hδ.le (by positivity) hden) (by norm_num)
      _ = _ := by
        rw [div_mul_eq_div_div, div_eq_mul_inv (δ / _), ← inv_pow]
        norm_num [A, mul_assoc]
  have hpoint (i : ℕ) (hi : i ∈ range d) :
      p i ≤ A * (4 / 5) ^ i + D * (if i < B then 1 else 0) + E * (1 / 2) ^ i := by
    by_cases hb : b i < B
    · have hb' : (b i : ℝ) ≤ B := by exact_mod_cast hb.le
      have hin : i < B := (hindex i hi).trans_lt hb
      have h1 := mul_le_mul (mul_le_mul_of_nonneg_left hb' hC) hδc (by positivity) (by positivity)
      have h2 := mul_le_mul
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hb' 2) (by norm_num : (0 : ℝ) ≤ 18))
        hδ₂ (by positivity) (by positivity)
      calc
        _ ≤ _ := hpoly i hi
        _ ≤ A * (4 / 5) ^ i + D := by dsimp [D]; linarith [hgeom i hi]
        _ ≤ _ := by
          rw [ite_eq_left hin, mul_one]
          exact le_add_of_nonneg_right (mul_nonneg hE (by positivity))
    · have hb' : (B : ℝ) ≤ b i := by exact_mod_cast not_lt.mp hb
      have hx : 2 ≤ (κ / 2) * b i := hB.trans (mul_le_mul_of_nonneg_left hb' (by positivity))
      have hpow : δ ^ (κ * b i) ≤ E * (1 / 2 : ℝ) ^ i := calc
        _ = δ ^ ((κ / 2) * b i) * δ ^ ((κ / 2) * b i) := by
          rw [← Real.rpow_add hδ]; congr 1; ring
        _ ≤ δ ^ (2 : ℕ) * (1 / 2 : ℝ) ^ (b i) := by
          apply mul_le_mul ?_ ?_ (by positivity) (by positivity)
          · rw [← Real.rpow_natCast]
            exact Real.rpow_le_rpow_of_exponent_ge hδ hδ₁ (by exact_mod_cast hx)
          · rw [Real.rpow_mul_natCast hδ.le]
            exact pow_le_pow_left₀ (by positivity) hsmall _
        _ ≤ _ := mul_le_mul hδ₂ (pow_le_pow_of_le_one (by norm_num) (by norm_num)
          (hindex i hi)) (by positivity) hE
      exact ((hexp i hi (not_lt.mp hb)).trans hpow).trans
        (le_add_of_nonneg_left (by positivity))
  have hcount := branch_initial_count B d
  calc
    _ ≤ ∑ i ∈ range d, (A * (4 / 5) ^ i + D * (if i < B then 1 else 0) +
        E * (1 / 2) ^ i) := sum_le_sum hpoint
    _ = A * (∑ i ∈ range d, (4 / 5) ^ i) +
        D * (∑ i ∈ range d, if i < B then 1 else 0) + E * (∑ i ∈ range d, (1 / 2) ^ i) := by
      simp only [sum_add_distrib, mul_sum]
    _ ≤ A * 5 + D * B + E * 2 := by
      have h4 := geometric_branch_bound (4/5) (by norm_num) (by norm_num) d
      have h2 := geometric_branch_bound (1/2) (by norm_num) (by norm_num) d
      norm_num at h4 h2
      exact add_le_add (add_le_add (mul_le_mul_of_nonneg_left h4 hA)
        (mul_le_mul_of_nonneg_left hcount hD)) (mul_le_mul_of_nonneg_left h2 hE)
    _ = _ := by dsimp [A, D, E]; ring

/-- The exceptional moment costs divided by their row counts sum to a
constant along a branch. Above the fixed entropy threshold, a geometric
majorant absorbs the remaining factor of the row count. -/
theorem branch_moment_loss_sum {B d : ℕ} (b : ℕ → ℕ) (p : ℕ → ℝ)
    (κ α δ : ℝ) (hα : 0 < α) (hδ : 0 ≤ δ)
    (hsmall : δ ^ (κ * α) ≤ 1 / 4)
    (hindex : ∀ i ∈ range d, i ≤ b i)
    (hprob : ∀ i ∈ range d, 0 ≤ p i ∧ p i ≤ 1)
    (hexp : ∀ i ∈ range d, B ≤ b i → p i ≤ δ ^ (κ * b i)) :
    (∑ i ∈ range d, (b i : ℝ) * p i ^ α) ≤ (B : ℝ)^2 + 2 := by
  have hsize (n : ℕ) : (n : ℝ) ≤ 2 ^ n := by
    induction n with
    | zero => norm_num
    | succ n ih =>
      have h : (1 : ℝ) ≤ 2 ^ n := one_le_pow₀ (by norm_num)
      simp only [Nat.cast_succ, pow_succ]
      linarith
  have hpoint (i : ℕ) (hi : i ∈ range d) :
      (b i : ℝ) * p i ^ α ≤ (B : ℝ) * (if i < B then 1 else 0) + (1 / 2) ^ i := by
    by_cases hb : b i < B
    · have hb' : (b i : ℝ) ≤ B := by exact_mod_cast hb.le
      have hp : p i ^ α ≤ 1 := by
        simpa using Real.rpow_le_rpow (hprob i hi).1 (hprob i hi).2 hα.le
      rw [ite_eq_left ((hindex i hi).trans_lt hb), mul_one]
      exact (mul_le_mul hb' hp (Real.rpow_nonneg (hprob i hi).1 _) (by positivity)).trans
        (by rw [mul_one]; exact le_add_of_nonneg_right (by positivity))
    · have htail : p i ^ α ≤ (1 / 4 : ℝ) ^ (b i) := calc
        _ ≤ (δ ^ (κ * b i)) ^ α :=
          Real.rpow_le_rpow (hprob i hi).1 (hexp i hi (not_lt.mp hb)) hα.le
        _ = (δ ^ (κ * α)) ^ (b i) := by
          rw [← Real.rpow_mul hδ, ← Real.rpow_mul_natCast hδ]
          congr 1
          ring
        _ ≤ _ := pow_le_pow_left₀ (by positivity) hsmall _
      calc
        _ ≤ 2 ^ b i * (1 / 4 : ℝ) ^ b i :=
          mul_le_mul (hsize (b i)) htail (Real.rpow_nonneg (hprob i hi).1 _) (by positivity)
        _ = (1 / 2 : ℝ) ^ b i := by rw [← mul_pow]; norm_num
        _ ≤ (1 / 2 : ℝ) ^ i := pow_le_pow_of_le_one (by norm_num) (by norm_num) (hindex i hi)
        _ ≤ _ := le_add_of_nonneg_left (by positivity)
  have hcount := branch_initial_count B d
  have h2 := geometric_branch_bound (1/2) (by norm_num) (by norm_num) d
  norm_num at h2
  calc
    _ ≤ ∑ i ∈ range d, ((B : ℝ) * (if i < B then 1 else 0) + (1 / 2) ^ i) :=
      sum_le_sum hpoint
    _ = (B : ℝ) * (∑ i ∈ range d, if i < B then 1 else 0) +
        (∑ i ∈ range d, (1 / 2) ^ i) := by simp only [sum_add_distrib, mul_sum]
    _ ≤ (B : ℝ) * B + 2 := add_le_add (mul_le_mul_of_nonneg_left hcount (by positivity)) h2
    _ = _ := by ring

private theorem sqrt_exp_sub_one_le {x : ℝ} (hx : 0 ≤ x) :
    Real.sqrt (Real.exp x - 1) ≤ Real.sqrt x * Real.exp (x / 2) := by
  have h := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (-x)) (Real.exp_pos x).le
  rw [add_mul, one_mul, ← Real.exp_add, neg_add_cancel, Real.exp_zero] at h
  have h' : Real.exp x - 1 ≤ x * Real.exp x := by linarith
  refine (Real.sqrt_le_sqrt h').trans_eq ?_
  rw [Real.sqrt_mul hx, Real.sqrt_eq_rpow (Real.exp x), ← Real.exp_mul]
  congr 2
  ring

/-- The change of measure contributes a term of order τ times the square
root of the rejection density, including for an arbitrarily long branch. -/
theorem tilted_branch_correction {B d : ℕ} (b : ℕ → ℕ) (p pTilt : ℕ → ℝ)
    (V P κ δ τ T : ℝ) (hV : 0 ≤ V) (hP : 0 ≤ P) (hκ : 0 < κ)
    (hδ : 0 < δ) (hδ₁ : δ ≤ 1) (hτ : 0 ≤ τ) (hτT : τ ≤ T)
    (hB : 2 ≤ κ * B)
    (hsmall : Real.exp (V * T ^ 2 / 2) * δ ^ (κ / 4) ≤ 1 / 4)
    (hindex : ∀ i ∈ range d, i ≤ b i)
    (hbounded : ∀ i ∈ range d, b i < B → p i ≤ P * δ)
    (hexp : ∀ i ∈ range d, B ≤ b i → p i ≤ δ ^ (κ * b i))
    (htilt : ∀ i ∈ range d,
      pTilt i ≤ p i + Real.sqrt (p i) * Real.sqrt (Real.exp (V * b i * τ^2) - 1)) :
    (∑ i ∈ range d, pTilt i) ≤ (∑ i ∈ range d, p i) +
      (τ * Real.sqrt (V * δ)) *
        (B * (Real.sqrt ((B : ℝ) * P) * Real.exp (V * B * T^2 / 2)) + 2) := by
  let F := τ * Real.sqrt (V * δ)
  let D := Real.sqrt ((B : ℝ) * P) * Real.exp (V * B * T^2 / 2)
  have hF : 0 ≤ F := by dsimp [F]; positivity
  have hD : 0 ≤ D := by dsimp [D]; positivity
  have ht2 : τ^2 ≤ T^2 := pow_le_pow_left₀ hτ hτT 2
  have hsqrt (n : ℕ) : Real.sqrt n ≤ 2 ^ n := by
    have h : (n : ℝ) ≤ 2 ^ n := by
      induction n with
      | zero => norm_num
      | succ n ih =>
        have h : (1 : ℝ) ≤ 2 ^ n := one_le_pow₀ (by norm_num)
        simp only [Nat.cast_succ, pow_succ]
        linarith
    refine (Real.sqrt_le_sqrt h).trans ?_
    have h₂ : (1 : ℝ) ≤ 2 ^ n := one_le_pow₀ (by norm_num)
    apply Real.sqrt_le_iff.mpr
    refine ⟨by positivity, ?_⟩
    rw [pow_two]
    exact le_mul_of_one_le_right (by positivity) h₂
  have hpoint (i : ℕ) (hi : i ∈ range d) :
      pTilt i ≤ p i + F * (D * (if i < B then 1 else 0) + (1 / 2) ^ i) := by
    let x := V * b i * τ^2
    have hx : 0 ≤ x := by dsimp [x]; positivity
    have hs : Real.sqrt x = τ * Real.sqrt V * Real.sqrt (b i : ℝ) := by
      rw [show x = τ^2 * (V * b i) by dsimp [x]; ring, Real.sqrt_mul (sq_nonneg _),
        Real.sqrt_sq hτ, Real.sqrt_mul hV]
      ring
    refine (htilt i hi).trans (add_le_add_right
      ((mul_le_mul_of_nonneg_left (sqrt_exp_sub_one_le hx) (Real.sqrt_nonneg _)).trans ?_) _)
    change Real.sqrt (p i) * (Real.sqrt x * Real.exp (x / 2)) ≤ _
    rw [hs]
    by_cases hb : b i < B
    · have hb' : (b i : ℝ) ≤ B := by exact_mod_cast hb.le
      have hx' : x / 2 ≤ V * B * T^2 / 2 :=
        div_le_div_of_nonneg_right
          (mul_le_mul (mul_le_mul_of_nonneg_left hb' hV) ht2 (sq_nonneg _) (by positivity))
          (by norm_num)
      have hsp := Real.sqrt_le_sqrt (hbounded i hi hb)
      have hsb := Real.sqrt_le_sqrt hb'
      rw [Real.sqrt_mul hP] at hsp
      have hs' := mul_le_mul hsb (Real.exp_le_exp.mpr hx') (Real.exp_pos _).le (Real.sqrt_nonneg _)
      have hc := mul_le_mul hsp hs' (by positivity) (by positivity)
      calc
        _ = (τ * Real.sqrt V) *
            (Real.sqrt (p i) * (Real.sqrt (b i : ℝ) * Real.exp (x / 2))) := by ring
        _ ≤ (τ * Real.sqrt V) *
            ((Real.sqrt P * Real.sqrt δ) * (Real.sqrt (B : ℝ) * Real.exp (V * B * T^2 / 2))) :=
          mul_le_mul_of_nonneg_left hc (by positivity)
        _ = F * D := by dsimp [F,D]; rw [Real.sqrt_mul hV, Real.sqrt_mul (Nat.cast_nonneg B)]; ring
        _ ≤ _ := by rw [ite_eq_left ((hindex i hi).trans_lt hb), mul_one]
                    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by positivity)) hF
    · have hb' : (B : ℝ) ≤ b i := by exact_mod_cast not_lt.mp hb
      have hsp : Real.sqrt (p i) ≤ Real.sqrt δ * (δ ^ (κ / 4)) ^ (b i) := calc
        _ ≤ Real.sqrt (δ ^ (κ * b i)) := Real.sqrt_le_sqrt (hexp i hi (not_lt.mp hb))
        _ ≤ _ := by
          rw [Real.sqrt_eq_rpow (δ ^ _), ← Real.rpow_mul hδ.le,
            Real.sqrt_eq_rpow δ, ← Real.rpow_mul_natCast hδ.le, ← Real.rpow_add hδ]
          have hm := hB.trans (mul_le_mul_of_nonneg_left hb' hκ.le)
          exact Real.rpow_le_rpow_of_exponent_ge hδ hδ₁ (by nlinarith)
      have he : Real.exp (x / 2) ≤ Real.exp (V * T^2 / 2) ^ (b i) := by
        rw [← Real.exp_nat_mul]
        apply Real.exp_le_exp.mpr
        have hh := mul_le_mul_of_nonneg_left ht2 (show 0 ≤ V * b i by positivity)
        dsimp [x]
        linarith
      have hmajor : Real.sqrt (b i : ℝ) *
          ((δ ^ (κ / 4)) ^ (b i) * Real.exp (V * T^2 / 2) ^ (b i)) ≤ (1 / 2 : ℝ) ^ i := calc
        _ ≤ 2 ^ b i * (1 / 4 : ℝ) ^ (b i) := by
          rw [← mul_pow, mul_comm (δ ^ (κ / 4))]
          exact mul_le_mul (hsqrt (b i)) (pow_le_pow_left₀ (by positivity) hsmall _)
            (by positivity) (by positivity)
        _ = (1 / 2 : ℝ) ^ (b i) := by rw [← mul_pow]; norm_num
        _ ≤ _ := pow_le_pow_of_le_one (by norm_num) (by norm_num) (hindex i hi)
      calc
        _ ≤ (Real.sqrt δ * (δ ^ (κ / 4)) ^ (b i)) *
            (τ * Real.sqrt V * Real.sqrt (b i : ℝ) * Real.exp (V * T^2 / 2) ^ (b i)) :=
          mul_le_mul hsp (mul_le_mul_of_nonneg_left he (by positivity)) (by positivity) (by positivity)
        _ = F * (Real.sqrt (b i : ℝ) *
            ((δ ^ (κ / 4)) ^ (b i) * Real.exp (V * T^2 / 2) ^ (b i))) := by
          dsimp [F]; rw [Real.sqrt_mul hV]; ring
        _ ≤ F * (1 / 2 : ℝ) ^ i := mul_le_mul_of_nonneg_left hmajor hF
        _ ≤ _ := mul_le_mul_of_nonneg_left
          (le_add_of_nonneg_left (mul_nonneg hD (by split_ifs <;> norm_num))) hF
  have hcount := branch_initial_count B d
  have h2 := geometric_branch_bound (1/2) (by norm_num) (by norm_num) d
  norm_num at h2
  calc
    _ ≤ ∑ i ∈ range d, (p i + F * (D * (if i < B then 1 else 0) + (1 / 2) ^ i)) :=
      sum_le_sum hpoint
    _ = (∑ i ∈ range d, p i) + F *
        (D * (∑ i ∈ range d, if i < B then 1 else 0) + ∑ i ∈ range d, (1 / 2) ^ i) := by
      rw [sum_add_distrib, ← mul_sum, sum_add_distrib, ← mul_sum]
    _ ≤ (∑ i ∈ range d, p i) + F * (D * B + 2) := by
      exact add_le_add_right (mul_le_mul_of_nonneg_left
        (add_le_add (mul_le_mul_of_nonneg_left hcount hD) h2) hF) _
    _ = _ := by rw [mul_comm D]

/-- The finite tilted failure estimate (25.1). The absolute leading
coefficient comes from the polynomial bad-pool bound, while the
likelihood correction is linear in τ. -/
theorem tilted_branch_failure_sum {q J B d : ℕ} (hq : 0 < q) (hJ : 2 ≤ J)
    (b : ℕ → ℕ) (p pTilt : ℕ → ℝ) (C c κ δ V τ T : ℝ)
    (hC : 0 ≤ C) (hc : 0 < c) (hκ : 0 < κ) (hδ : 0 < δ) (hδ₁ : δ ≤ 1)
    (hV : 0 ≤ V) (hτ : 0 ≤ τ) (hτT : τ ≤ T)
    (hsmall₁ : δ ^ (κ/2) ≤ 1/2) (hB : 2 ≤ (κ/2)*B)
    (hsmall₂ : Real.exp (V*T^2/2) * δ ^ (κ/4) ≤ 1/4)
    (hsize : ∀ i ∈ range d, (q : ℝ)*(5/4)^i ≤ b i)
    (hindex : ∀ i ∈ range d, i ≤ b i)
    (hpoly : ∀ i ∈ range d,
      p i ≤ 16 * (δ / (b i : ℝ)^(J-1)) + C * b i * δ^(1+c) + 18 * (b i : ℝ)^2 * δ^2)
    (hexp : ∀ i ∈ range d, B ≤ b i → p i ≤ δ^(κ*b i))
    (hlikelihood : ∀ i ∈ range d,
      pTilt i ≤ p i + Real.sqrt (p i) * Real.sqrt (Real.exp (V*b i*τ^2)-1)) :
    (∑ i ∈ range d, pTilt i) ≤
      80 * (δ / (q : ℝ)^(J-1)) + ((C*B + 18*(B : ℝ)^2)*B+2)*δ^(1+min c 1) +
      (τ * Real.sqrt (V*δ)) *
        (B * (Real.sqrt ((B : ℝ)*(16+C*B+18*(B : ℝ)^2)) *
          Real.exp (V*B*T^2/2)) + 2) := by
  have hb (i : ℕ) (hi : i ∈ range d) (hb : b i < B) :
      p i ≤ (16+C*B+18*(B : ℝ)^2)*δ := by
    have hq' : (1 : ℝ) ≤ q := by exact_mod_cast hq
    have hb' : (1 : ℝ) ≤ b i :=
      (one_le_mul_of_one_le_of_one_le hq' (one_le_pow₀ (by norm_num))).trans (hsize _ hi)
    have hB' : (b i : ℝ) ≤ B := by exact_mod_cast hb.le
    have hδc : δ ^ (1+c) ≤ δ := by
      conv_rhs => rw [← Real.rpow_one δ]
      exact Real.rpow_le_rpow_of_exponent_ge hδ hδ₁ (by linarith)
    have hδ2 : δ^2 ≤ δ := by nlinarith
    have h₁ : δ / (b i : ℝ)^(J-1) ≤ δ := div_le_self hδ.le (one_le_pow₀ hb')
    have h₂ := mul_le_mul (mul_le_mul_of_nonneg_left hB' hC) hδc (by positivity) (by positivity)
    have h₃ := mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hB' 2)
      (show 0 ≤ (18 : ℝ) by norm_num)) hδ2 (by positivity) (by positivity)
    nlinarith [hpoly i hi]
  have h := tilted_branch_correction b p pTilt V (16+C*B+18*(B : ℝ)^2) κ δ τ T
    hV (by positivity) hκ hδ hδ₁ hτ hτT (by linarith) hsmall₂ hindex hb hexp hlikelihood
  exact h.trans (add_le_add_left
    (branch_failure_sum hq hJ b p C c κ δ hC hκ hδ hδ₁ hsmall₁ hB hsize hindex hpoly hexp) _)

end WindowTree
