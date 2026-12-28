module

public import StarProof.LastStretch.LowerB
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Analysis.Calculus.Deriv.MeanValue

@[expose] public section

open Finset
namespace Low

/-- The threshold fixes the exponent of the stopped product. -/
structure DriftPower (θ a : ℝ) : Prop where
  pos : 0 < θ
  lt : θ < 1
  eq : a * (1-θ) = 1

/-- `(1-θ) + θ v^a ≥ exp (-(a-1)(1-v))` for `a = 1/(1-θ)` -/
theorem one_point {θ a v : ℝ} (pwr : DriftPower θ a) (hv0 : 0 ≤ v) (hv1 : v ≤ 1) :
    Real.exp (-((a-1)*(1-v))) ≤ 1 - θ + θ * v^a := by
  obtain ⟨hθ0, hθ1, ha⟩ := pwr
  have ha1 : 1 < a := by
    by_contra h; push Not at h; nlinarith
  have hta : θ * a = a - 1 := by linarith
  let f : ℝ → ℝ := fun v => θ * v^a - Real.exp (-((a-1)*(1-v)))
  have hd : ∀ x : ℝ, HasDerivAt f (θ * (a * x^(a-1)) - Real.exp (-((a-1)*(1-x))) * (a-1)) x := by
    intro x
    have h1 := (Real.hasDerivAt_rpow_const (x := x) (p := a) (Or.inr ha1.le)).const_mul θ
    have h2 : HasDerivAt (fun x : ℝ => -((a-1)*(1-x))) (a-1) x := by
      have h := (((hasDerivAt_id x).const_mul (a-1)).add_const (-(a-1)))
      rw [mul_one] at h
      have e : (fun x : ℝ => -((a-1)*(1-x))) = fun x => (a-1) * id x + -(a-1) := by funext x; simp only [id]; ring
      rw [e]; exact h
    exact h1.sub h2.exp
  have hanti : AntitoneOn f (Set.Icc 0 1) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc 0 1)
      (fun x _ => (hd x).continuousAt.continuousWithinAt) (fun x _ => (hd x).differentiableAt.differentiableWithinAt) ?_
    intro x hx
    rw [interior_Icc] at hx
    rw [(hd x).deriv]
    have h1 : x^(a-1) ≤ Real.exp (-((a-1)*(1-x))) := by
      have : x ≤ Real.exp (x-1) := by linarith [Real.add_one_le_exp (x-1)]
      refine (Real.rpow_le_rpow hx.1.le this (by linarith)).trans_eq ?_
      rw [← Real.exp_mul]; congr 1; ring
    have h2 := mul_le_mul_of_nonneg_right h1 (by linarith : 0 ≤ a - 1)
    have h3 : θ * (a * x^(a-1)) = x^(a-1) * (a-1) := by rw [← mul_assoc, hta]; ring
    rw [h3]; linarith
  have := hanti (Set.mem_Icc.mpr ⟨hv0, hv1⟩) (Set.mem_Icc.mpr ⟨zero_le_one, le_rfl⟩) hv1
  simp only [f, Real.one_rpow, sub_self, mul_zero, neg_zero, Real.exp_zero] at this
  linarith

variable {ι : Type*} [DecidableEq ι]

/-- the drift inequality before division by the largest term -/
theorem mean_exp {θ a : ℝ} (pwr : DriftPower θ a) (s : Finset ι) (q v : ι → ℝ)
    (hq : ∀ i ∈ s, 0 ≤ q i) (hQ : ∑ i ∈ s, q i ≤ θ) (hv : ∀ i ∈ s, 0 ≤ v i ∧ v i ≤ 1) :
    Real.exp (-(a * ∑ i ∈ s, q i * (1 - v i))) ≤ ∑ i ∈ s, q i * (v i)^a + (1 - ∑ i ∈ s, q i) := by
  have hθ0 := pwr.pos
  set u := -(a * ∑ i ∈ s, q i * (1 - v i)) with hu
  have hta : θ * a = a - 1 := by linarith [pwr.eq]
  have h1 : ∀ i ∈ s, Real.exp u * (q i / θ * (1 + (-((a-1)*(1-v i)) - u))) ≤ q i / θ * (1 - θ + θ * (v i)^a) := by
    intro i hi
    have h2 := one_point pwr (hv i hi).1 (hv i hi).2
    have h3 := Real.add_one_le_exp (-((a-1)*(1-v i)) - u)
    have h4 : Real.exp (-((a-1)*(1-v i))) = Real.exp u * Real.exp (-((a-1)*(1-v i)) - u) := by
      rw [← Real.exp_add]; congr 1; ring
    have h5 : Real.exp u * (1 + (-((a-1)*(1-v i)) - u)) ≤ 1 - θ + θ * (v i)^a := by
      refine le_trans ?_ h2
      rw [h4]; exact mul_le_mul_of_nonneg_left (by linarith) (Real.exp_pos _).le
    calc _ = q i / θ * (Real.exp u * (1 + (-((a-1)*(1-v i)) - u))) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left h5 (div_nonneg (hq i hi) hθ0.le)
  have h2 := sum_le_sum h1
  have e1 : ∑ i ∈ s, q i / θ * (1 - θ + θ * (v i)^a) = (∑ i ∈ s, q i)/θ - ∑ i ∈ s, q i + ∑ i ∈ s, q i * (v i)^a := by
    rw [sum_div, ← sum_sub_distrib, ← sum_add_distrib]
    exact sum_congr rfl fun i _ => by field_simp
  have e2 : ∑ i ∈ s, Real.exp u * (q i / θ * (1 + (-((a-1)*(1-v i)) - u))) =
      Real.exp u * ((∑ i ∈ s, q i)/θ * (1 - u) + u) := by
    have e3 : u = - ((a-1)/θ * ∑ i ∈ s, q i * (1 - v i)) := by
      rw [hu, ← hta]; field_simp
    rw [← mul_sum]
    congr 1
    conv_rhs => rw [show (∑ i ∈ s, q i)/θ * (1 - u) + u = (∑ i ∈ s, q i)/θ * (1 - u) + - ((a-1)/θ * ∑ i ∈ s, q i * (1 - v i)) by rw [← e3]]
    rw [mul_sum, sum_div, sum_mul, ← sum_neg_distrib, ← sum_add_distrib]
    exact sum_congr rfl fun i _ => by ring
  rw [e1, e2] at h2
  have h3 : 0 ≤ 1 - (∑ i ∈ s, q i)/θ := by rw [sub_nonneg, div_le_one hθ0]; exact hQ
  have h4 : Real.exp u * (1 - u) ≤ 1 := by
    have := Real.add_one_le_exp (-u)
    calc _ ≤ Real.exp u * Real.exp (-u) := mul_le_mul_of_nonneg_left (by linarith) (Real.exp_pos _).le
      _ = 1 := by rw [← Real.exp_add]; simp
  have h5 := mul_le_mul_of_nonneg_left h4 h3
  nlinarith

/-- **one-step inequality** -/
theorem step {θ a : ℝ} (pwr : DriftPower θ a) (s : Finset ι) (q x y : ι → ℝ)
    (hq : ∀ i ∈ s, 0 ≤ q i) (hQ : ∑ i ∈ s, q i ≤ θ) (hy : ∀ i ∈ s, 0 ≤ y i) (hyx : ∀ i ∈ s, y i ≤ x i) :
    (∏ i ∈ s, (q i * y i + (1 - q i) * x i))^a ≤
      ∑ i ∈ s, q i * (y i * ∏ j ∈ s.erase i, x j)^a + (1 - ∑ i ∈ s, q i) * (∏ i ∈ s, x i)^a := by
  have hθ1 := pwr.lt
  have ha := pwr.eq
  have ha0 : 0 < a := by by_contra h; push Not at h; nlinarith
  have hx : ∀ i ∈ s, 0 ≤ x i := fun i hi => (hy i hi).trans (hyx i hi)
  have hX0 : 0 ≤ ∏ i ∈ s, x i := prod_nonneg hx
  by_cases h0 : ∃ i ∈ s, x i = 0
  · obtain ⟨i, hi, h0⟩ := h0
    have hy0 : y i = 0 := le_antisymm ((hyx i hi).trans_eq h0) (hy i hi)
    rw [prod_eq_zero hi (by rw [h0, hy0]; ring), Real.zero_rpow ha0.ne']
    refine add_nonneg (sum_nonneg fun j hj => mul_nonneg (hq j hj) (Real.rpow_nonneg ?_ _))
      (mul_nonneg (by linarith) (Real.rpow_nonneg hX0 _))
    exact mul_nonneg (hy j hj) (prod_nonneg fun k hk => hx k (mem_of_mem_erase hk))
  push Not at h0
  have hx' : ∀ i ∈ s, 0 < x i := fun i hi => lt_of_le_of_ne (hx i hi) (Ne.symm (h0 i hi))
  set v : ι → ℝ := fun i => y i / x i with hvd
  have hv : ∀ i ∈ s, 0 ≤ v i ∧ v i ≤ 1 := fun i hi =>
    ⟨div_nonneg (hy i hi) (hx i hi), (div_le_one (hx' i hi)).mpr (hyx i hi)⟩
  have hyv : ∀ i ∈ s, y i = x i * v i := fun i hi => by
    simp only [hvd]; field_simp [(hx' i hi).ne']
  set X := ∏ i ∈ s, x i with hXd
  have hq1 : ∀ i ∈ s, q i ≤ 1 := fun i hi => (single_le_sum hq hi).trans (by linarith)
  have e1 : ∏ i ∈ s, (q i * y i + (1 - q i) * x i) = X * ∏ i ∈ s, (1 - q i * (1 - v i)) := by
    rw [hXd, ← prod_mul_distrib]
    exact prod_congr rfl fun i hi => by rw [hyv i hi]; ring
  have e2 : ∑ i ∈ s, q i * (y i * ∏ j ∈ s.erase i, x j)^a = X^a * ∑ i ∈ s, q i * (v i)^a := by
    rw [mul_sum]
    refine sum_congr rfl fun i hi => ?_
    have : y i * ∏ j ∈ s.erase i, x j = X * v i := by
      rw [hXd, ← mul_prod_erase s x hi, hyv i hi]; ring
    rw [this, Real.mul_rpow hX0 (hv i hi).1]; ring
  have hf : ∀ i ∈ s, 0 ≤ 1 - q i * (1 - v i) := fun i hi => by
    have := mul_le_mul (hq1 i hi) (by linarith [(hv i hi).1] : 1 - v i ≤ 1) (by linarith [(hv i hi).2]) zero_le_one
    linarith
  have h1 : (∏ i ∈ s, (1 - q i * (1 - v i)))^a ≤ Real.exp (-(a * ∑ i ∈ s, q i * (1 - v i))) := by
    have h2 : ∏ i ∈ s, (1 - q i * (1 - v i)) ≤ Real.exp (- ∑ i ∈ s, q i * (1 - v i)) := by
      rw [← sum_neg_distrib, Real.exp_sum]
      exact prod_le_prod₀ hf fun i _ => by linarith [Real.add_one_le_exp (-(q i * (1 - v i)))]
    refine (Real.rpow_le_rpow (prod_nonneg hf) h2 ha0.le).trans_eq ?_
    rw [← Real.exp_mul]; congr 1; ring
  rw [e1, e2, Real.mul_rpow hX0 (prod_nonneg hf)]
  have := mul_le_mul_of_nonneg_left (h1.trans (mean_exp pwr s q v hq hQ hv)) (Real.rpow_nonneg hX0 a)
  linarith

end Low
