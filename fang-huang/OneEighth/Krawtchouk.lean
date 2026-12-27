module
public import OneEighth.Compress

@[expose] public section
/-! Walsh transforms of radial kernels as coefficients of `(1-X)^j (1+X)^e`, the closed form for
the truncated kernel, and the bound on the odd levels. -/
namespace FangHuang
open Finset Polynomial

noncomputable def krPoly (j e : ℕ) : ℤ[X] := (1 - X) ^ j * (1 + X) ^ e
noncomputable def kr (j e m : ℕ) : ℤ := (krPoly j e).coeff m

theorem krPoly_succ_left (j e : ℕ) : krPoly (j+1) e = krPoly j e - X * krPoly j e := by
  unfold krPoly; ring
theorem krPoly_succ_right (j e : ℕ) : krPoly j (e+1) = krPoly j e + X * krPoly j e := by
  unfold krPoly; ring

@[simp] theorem kr_at_zero (j e : ℕ) : kr j e 0 = 1 := by
  simp [kr, krPoly, coeff_zero_eq_eval_zero]
theorem kr_succ_left (j e m : ℕ) : kr (j+1) e (m+1) = kr j e (m+1) - kr j e m := by
  simp [kr, krPoly_succ_left]
theorem kr_succ_right (j e m : ℕ) : kr j (e+1) (m+1) = kr j e (m+1) + kr j e m := by
  simp [kr, krPoly_succ_right]
theorem kr_zero_left (e m : ℕ) : kr 0 e m = e.choose m := by
  simp [kr, krPoly, coeff_one_add_X_pow]

theorem kr_zero_right (d m : ℕ) : kr d 0 m = (-1)^m * d.choose m := by
  induction d generalizing m with
  | zero => cases m <;> simp [kr_zero_left]
  | succ d ih =>
    cases m with
    | zero => simp
    | succ m => rw [kr_succ_left, ih, ih, Nat.choose_succ_succ]; push_cast; ring

theorem kr_vanish (j e m : ℕ) (h : j + e < m) : kr j e m = 0 := by
  induction e generalizing m with
  | zero => rw [kr_zero_right, Nat.choose_eq_zero_of_lt (by omega)]; simp
  | succ e ih =>
    obtain ⟨m, rfl⟩ : ∃ k, m = k+1 := ⟨m-1, by omega⟩
    rw [kr_succ_right, ih _ (by omega), ih _ (by omega), add_zero]

theorem kr_top (j e : ℕ) : kr j e (j+e) = (-1)^j := by
  induction e with
  | zero => simp [kr_zero_right]
  | succ e ih => rw [← add_assoc, kr_succ_right, ih, kr_vanish _ _ _ (by omega), zero_add]

theorem kr_reflect (d e a b : ℕ) (h : a + b = d + e) : kr d e a = (-1)^d * kr d e b := by
  have sq : ((-1 : ℤ)^d) * (-1)^d = 1 := by rw [← mul_pow]; simp
  induction e generalizing a b with
  | zero =>
    obtain rfl : d = a + b := by omega
    rw [kr_zero_right, kr_zero_right, ← Nat.choose_symm_add, pow_add]
    have : ((-1 : ℤ)^b) * (-1)^b = 1 := by rw [← mul_pow]; simp
    linear_combination (-((-1 : ℤ)^a * ((a+b).choose a))) * this
  | succ e ih =>
    rcases a with _ | a
    · obtain rfl : b = d + (e+1) := by omega
      rw [kr_top, sq, kr_at_zero]
    rcases b with _ | b
    · rw [show a+1 = d + (e+1) by omega, kr_top, kr_at_zero, mul_one]
    rw [kr_succ_right, kr_succ_right, ih (a+1) b (by omega), ih a (b+1) (by omega)]
    ring

theorem choose_down (N m : ℕ) : ((N : ℤ)+1) * N.choose m = (m+1) * (N+1).choose (m+1) := by
  have := Nat.add_one_mul_choose_eq N m
  push_cast [← @Nat.cast_inj ℤ] at this
  linarith
theorem choose_up (N m : ℕ) :
    ((N : ℤ)+1) * N.choose (m+1) = (N-m) * (N+1).choose (m+1) := by
  have h := choose_down N m
  have p : ((N+1).choose (m+1) : ℤ) = N.choose m + N.choose (m+1) := by
    exact_mod_cast Nat.choose_succ_succ N m
  linear_combination (-1 : ℤ) * h - (N+1 : ℤ) * p

/-- Odd levels below the top one are controlled by the mean of the population. -/
theorem kr_bound (d e : ℕ) (hd : Odd d) (m : ℕ) :
    |kr d (e+1) m| * ((d+e+1 : ℕ) : ℤ) ≤ |((d+e+1 : ℕ) : ℤ) - 2*m| * (d+e+1).choose m := by
  induction e generalizing m with
  | zero =>
    rcases m with _ | m
    · simp only [kr_at_zero, abs_one, one_mul, Nat.cast_zero, mul_zero, sub_zero,
        Nat.choose_zero_right, Nat.cast_one, mul_one]; exact le_abs_self _
    have h1 := choose_down d m
    have h2 := choose_up d m
    rw [kr_succ_right, kr_zero_right, kr_zero_right]
    rw [show ((-1 : ℤ)^(m+1) * d.choose (m+1) + (-1)^m * d.choose m) =
      (-1)^m * (d.choose m - d.choose (m+1)) by ring, abs_mul, abs_pow, abs_neg, abs_one,
      one_pow, one_mul]
    apply le_of_eq
    have hp : (0 : ℤ) ≤ (d+0+1 : ℕ) := by positivity
    have hq : (0 : ℤ) ≤ ((d+0+1).choose (m+1) : ℕ) := by positivity
    rw [← abs_of_nonneg hp, ← abs_of_nonneg hq, ← abs_mul, ← abs_mul, ← abs_neg]
    congr 1
    push_cast
    simp only [add_zero, abs_of_nonneg (show (0:ℤ) ≤ (d:ℤ)+1 by positivity)]
    linear_combination h2 - h1
  | succ e ih =>
    rcases m with _ | m
    · simp only [kr_at_zero, abs_one, one_mul, Nat.cast_zero, mul_zero, sub_zero,
        Nat.choose_zero_right, Nat.cast_one, mul_one]; exact le_abs_self _
    have i1 := ih (m+1)
    have i0 := ih m
    have h1 := choose_down (d+e+1) m
    have h2 := choose_up (d+e+1) m
    rw [kr_succ_right]
    set N := d+e+1 with hN
    have hNe : d + (e+1) + 1 = N + 1 := by omega
    rw [hNe]
    set c := ((N+1).choose (m+1) : ℤ) with hc
    have hc0 : 0 ≤ c := by positivity
    have hN0 : (0 : ℤ) < N := by positivity
    have tri := abs_add_le (kr d (e+1) (m+1)) (kr d (e+1) m)
    set u := |kr d (e+1) (m+1) + kr d (e+1) m|
    have huN : u * N ≤ |(N:ℤ) - 2*((m+1 : ℕ) : ℤ)| * N.choose (m+1) +
        |(N : ℤ) - 2*m| * N.choose m := by nlinarith
    push_cast at huN ⊢
    have key : (N : ℤ) * ((N+1) * u) ≤ N * (|(N:ℤ) + 1 - 2*(m+1)| * c) ∨ (N : ℤ) + 1 = 2*(m+1) := by
      rcases lt_trichotomy ((N : ℤ) + 1) (2*(m+1)) with h | h | h
      · left
        rw [abs_of_nonpos (by linarith), abs_of_nonpos (by omega)] at huN
        rw [abs_of_neg (by linarith)]
        have : ((N : ℤ)+1) * (u * N) ≤ (N+1) * (-((N:ℤ) - 2*(m+1)) * N.choose (m+1) +
          -((N : ℤ) - 2*m) * N.choose m) := mul_le_mul_of_nonneg_left huN (by positivity)
        have e2 : ((N : ℤ)+1) * (-((N:ℤ) - 2*(m+1)) * N.choose (m+1) +
          -((N : ℤ) - 2*m) * N.choose m) = N * (-((N:ℤ)+1-2*(m+1)) * c) := by
          linear_combination (-((N:ℤ) - 2*(m+1))) * h2 + (-((N:ℤ) - 2*m)) * h1
        linarith
      · right; exact h
      · left
        rw [abs_of_nonneg (by omega), abs_of_nonneg (by linarith)] at huN
        rw [abs_of_pos (by linarith)]
        have : ((N : ℤ)+1) * (u * N) ≤ (N+1) * (((N:ℤ) - 2*(m+1)) * N.choose (m+1) +
          ((N : ℤ) - 2*m) * N.choose m) := mul_le_mul_of_nonneg_left huN (by positivity)
        have e2 : ((N : ℤ)+1) * (((N:ℤ) - 2*(m+1)) * N.choose (m+1) +
          ((N : ℤ) - 2*m) * N.choose m) = N * (((N:ℤ)+1-2*(m+1)) * c) := by
          linear_combination (((N:ℤ) - 2*(m+1))) * h2 + (((N:ℤ) - 2*m)) * h1
        linarith
    rcases key with h | h
    · have := le_of_mul_le_mul_left h hN0
      linarith
    · have hz : u = 0 := by
        have := kr_reflect d (e+1) (m+1) m (by omega)
        rw [hd.neg_one_pow] at this
        simp only [u, this]; simp
      rw [hz, zero_mul]; positivity

/-! ### Transforms -/
variable {n : ℕ}

theorem gen_poly (s : Finset (Fin n)) :
    ∑ x : Vertex n, C (chi s x) * (X : ℝ[X]) ^ wt x =
      (1 - X) ^ s.card * (1 + X) ^ (n - s.card) := by
  have h := Finset.prod_univ_sum (fun _ : Fin n => (univ : Finset Bool))
    (fun i b => if b then (if i ∈ s then -(X : ℝ[X]) else X) else 1)
  rw [Fintype.piFinset_univ] at h
  have l : (∏ i : Fin n, ∑ b : Bool, (if b then (if i ∈ s then -(X : ℝ[X]) else X) else 1)) =
      (1 - X) ^ s.card * (1 + X) ^ (n - s.card) := by
    have e (i : Fin n) : (∑ b : Bool, (if b then (if i ∈ s then -(X : ℝ[X]) else X) else 1)) =
        if i ∈ s then 1 - X else 1 + X := by
      by_cases hi : i ∈ s <;> simp [hi] <;> ring
    rw [prod_congr rfl fun i _ => e i, prod_ite, prod_const, prod_const]
    congr 2
    · simp
    · rw [filter_not, card_sdiff_of_subset (filter_subset _ _)]; simp
  rw [← l, h]
  refine sum_congr rfl fun x _ => ?_
  have hw : (X : ℝ[X]) ^ wt x = ∏ i, if x i then X else 1 := by
    rw [prod_ite, prod_const, prod_const_one, mul_one]
    unfold wt hammingDist
    congr 2
    ext i; simp
  have hc : C (chi s x) = ∏ i, if i ∈ s then (if x i then (-1 : ℝ[X]) else 1) else 1 := by
    unfold chi
    rw [map_prod, prod_ite_mem, univ_inter]
    refine prod_congr rfl fun i _ => ?_
    cases x i <;> simp
  rw [hw, hc, ← prod_mul_distrib]
  refine prod_congr rfl fun i _ => ?_
  by_cases hi : i ∈ s <;> cases x i <;> simp [hi]

theorem kr_real (j e m : ℕ) : (kr j e m : ℝ) = ((1 - X : ℝ[X]) ^ j * (1 + X) ^ e).coeff m := by
  have : ((1 - X : ℝ[X]) ^ j * (1 + X) ^ e) = (krPoly j e).map (Int.castRingHom ℝ) := by
    simp [krPoly]
  rw [this, coeff_map]; rfl

/-- The sum of a Walsh character over a sphere. -/
theorem sum_sphere (s : Finset (Fin n)) (m : ℕ) :
    ∑ x : Vertex n, (if wt x = m then chi s x else 0) = kr s.card (n - s.card) m := by
  rw [kr_real, ← gen_poly, finsetSum_coeff]
  refine sum_congr rfl fun x _ => ?_
  rw [coeff_C_mul, coeff_X_pow]
  by_cases h : wt x = m
  · simp [h]
  · simp [h, Ne.symm h]

theorem radial_sum (f : ℕ → ℝ) (s : Finset (Fin n)) :
    ∑ x : Vertex n, f (wt x) * chi s x = ∑ d ∈ range (n+1), f d * kr s.card (n - s.card) d := by
  simp_rw [← sum_sphere, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun x _ => ?_
  rw [sum_eq_single (wt x)]
  · simp
  · intro d _ hd; simp [Ne.symm hd]
  · intro h; exact absurd (mem_range.mpr (Nat.lt_succ_of_le (wt_bound x))) h

/-! ### The truncated kernel -/

/-- Pairing of a polynomial with the kernel `-min(d,t)`. -/
noncomputable def pair (t : ℕ) (p : ℤ[X]) : ℤ := p.sum fun d c => c * (-(min d t : ℕ))

theorem pair_add (t : ℕ) (p q : ℤ[X]) : pair t (p+q) = pair t p + pair t q :=
  sum_add_index p q _ (by simp) (by intros; ring)
theorem pair_monomial (t k : ℕ) (c : ℤ) : pair t (monomial k c) = c * (-(min k t : ℕ)) :=
  sum_monomial_index _ _ (by simp)

theorem pair_one_diff (t : ℕ) (q : ℤ[X]) :
    pair t ((1 - X) * q) = ∑ d ∈ range t, q.coeff d := by
  induction q using Polynomial.induction_on' with
  | add p q hp hq => rw [mul_add, pair_add, hp, hq, ← sum_add_distrib]; simp
  | monomial k c =>
    have : (1 - X) * monomial k c = monomial k c + monomial (k+1) (-c) := by
      rw [sub_mul, one_mul, X_mul_monomial, map_neg, sub_eq_add_neg]
    rw [this, pair_add, pair_monomial, pair_monomial]
    have hc (d : ℕ) : (monomial k c : ℤ[X]).coeff d = if k = d then c else 0 := by
      rw [coeff_monomial, Finsupp.single_apply]
    rw [Finset.sum_congr rfl fun d _ => hc d, Finset.sum_ite_eq]
    simp only [mem_range]
    split
    · rw [min_eq_left (by omega), min_eq_left (by omega)]; push_cast; ring
    · rw [min_eq_right (by omega), min_eq_right (by omega)]; ring

theorem pair_two_diff (t : ℕ) (q : ℤ[X]) :
    pair (t+1) ((1 - X) ^ 2 * q) = q.coeff t := by
  rw [sq, mul_assoc, pair_one_diff, sum_range_succ']
  simp only [sub_mul, one_mul, coeff_sub, coeff_X_mul, mul_coeff_zero, coeff_X_zero, zero_mul,
    sub_zero, sum_sub_distrib]
  have := sum_range_succ' (fun i => q.coeff i) t
  rw [sum_range_succ] at this
  linarith

theorem pair_krPoly (t j e n : ℕ) (h : j + e = n) :
    pair t (krPoly j e) = ∑ d ∈ range (n+1), -((min d t : ℕ) : ℤ) * kr j e d := by
  have hdeg : (krPoly j e).natDegree < n+1 := by
    rw [Nat.lt_succ_iff, natDegree_le_iff_coeff_eq_zero]
    intro m hm; exact kr_vanish j e m (by omega)
  unfold pair
  rw [sum_over_range' _ (by simp) _ hdeg]
  exact sum_congr rfl fun d _ => mul_comm _ _

/-- Level `j` eigenvalue of the kernel `-min(d,t)`. -/
noncomputable def lam (n t j : ℕ) : ℤ := ∑ d ∈ range (n+1), -((min d t : ℕ) : ℤ) * kr j (n-j) d

theorem lam_two_add (N m j : ℕ) (h : j ≤ N) : lam (N+2) (m+1) (j+2) = kr j (N-j) m := by
  unfold lam
  rw [← pair_krPoly _ _ _ _ (by omega), show N + 2 - (j+2) = N - j by omega]
  rw [show krPoly (j+2) (N-j) = (1-X)^2 * krPoly j (N-j) by unfold krPoly; ring, pair_two_diff]
  rfl

theorem lam_one (N m : ℕ) :
    lam (N+2) (m+1) 1 = N.choose m + 2 * ∑ i ∈ range m, (N.choose i : ℤ) := by
  unfold lam
  rw [← pair_krPoly _ _ _ _ (by omega), show N + 2 - 1 = N + 1 by omega]
  rw [show krPoly 1 (N+1) = (1-X) * krPoly 0 (N+1) by unfold krPoly; ring, pair_one_diff]
  have : ∀ d, (krPoly 0 (N+1)).coeff d = ((N+1).choose d : ℤ) := fun d => kr_zero_left _ _
  simp only [this]
  induction m with
  | zero => simp
  | succ m ih =>
    rw [sum_range_succ, ih, sum_range_succ (f := fun i => (N.choose i : ℤ)), Nat.choose_succ_succ]
    push_cast; ring

end FangHuang
