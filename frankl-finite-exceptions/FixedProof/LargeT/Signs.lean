module

public import FixedProof.LargeT.Params
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.Analysis.MeanInequalities

@[expose] public section

open Finset Real
namespace LargeT
variable {r : ℕ} {ρ : ℝ}

/-- `2 y < e^y - e^(-y)` -/
theorem two_mul_lt {y : ℝ} (h : 0 < y) : 2 * y < exp y - exp (-y) := by
  have := self_lt_sinh_iff.mpr h
  rw [sinh_eq] at this; linarith

/-- the weighted AM–GM step `r a ≤ ρ^(-(r-1)/2)`, squared -/
theorem pa_amgm (hr : 1 ≤ r) (h : 1 ≤ ρ) : (r * pa r ρ) ^ 2 * ρ ^ (r - 1) ≤ 1 := by
  have h0 := geom_pos hr h
  have hρ : 0 < ρ := by linarith
  set S := ∑ i ∈ range r, ρ ^ i with hS
  -- S = ρ^(r-1) * ∑ ρ^(-i)
  have h1 : S = ∑ i ∈ range r, ρ ^ (r - 1) / ρ ^ i := by
    rw [hS, ← sum_range_reflect]
    refine sum_congr rfl fun i hi => ?_
    rw [eq_div_iff (by positivity), ← pow_add]; congr 1
    have := mem_range.mp hi; omega
  have h2 : (r:ℝ) ^ 2 * ρ ^ (r - 1) ≤ S ^ 2 := by
    have h3 := sum_mul_sq_le_sq_mul_sq (range r) (fun i => √(ρ ^ i)) (fun i => √(ρ ^ (r-1) / ρ ^ i))
    have h4 : ∀ i ∈ range r, √(ρ ^ i) * √(ρ ^ (r-1) / ρ ^ i) = √(ρ ^ (r-1)) := fun i _ => by
      rw [← sqrt_mul (by positivity), mul_div_cancel₀ _ (by positivity)]
    rw [sum_congr rfl h4] at h3
    simp only [sum_const, card_range, nsmul_eq_mul, mul_pow] at h3
    rw [sq_sqrt (by positivity)] at h3
    rw [sum_congr rfl (fun i _ => sq_sqrt (by positivity : (0:ℝ) ≤ ρ ^ i)),
      sum_congr rfl (fun i _ => sq_sqrt (by positivity : (0:ℝ) ≤ ρ ^ (r-1) / ρ ^ i)), ← h1, ← sq] at h3
    exact h3
  have h5 : pa r ρ = S⁻¹ := rfl
  rw [h5]
  calc _ = (r ^ 2 * ρ ^ (r-1)) / S ^ 2 := by field_simp
    _ ≤ 1 := (div_le_one (by positivity)).mpr h2

theorem left_strict (hr : 3 ≤ r) (h : 1 < ρ) :
    log (1 - pa r ρ + pa r ρ * exp (2 * (r * log ρ))) < 2 * (r * log ρ) * (1 - (r - 1) * pa r ρ) := by
  have hr' : (3:ℝ) ≤ r := by exact_mod_cast hr
  have hρ : 0 < ρ := by linarith
  set y := log ρ with hy
  have y0 : 0 < y := log_pos h
  have hρe : ρ = exp y := (exp_log hρ).symm
  have a0 := pa_pos (r := r) (by omega) h.le
  have e0 := pa_mul (r := r) (by omega) h.le
  have am := pa_amgm (r := r) (by omega) h.le
  set a := pa r ρ
  have hpr : ρ ^ r = exp (r * y) := by rw [hρe, ← exp_nat_mul]
  have hpr1 : ρ ^ (r - 1) = exp ((r - 1) * y) := by
    rw [hρe, ← exp_nat_mul]; congr 2; push_cast [Nat.cast_sub (by omega : 1 ≤ r)]; ring
  rw [hpr] at e0
  rw [hpr1] at am
  have hD : 0 < exp (r * y) - 1 := by
    have := add_one_lt_exp (show (r:ℝ) * y ≠ 0 by positivity); nlinarith
  -- closed form of the left side
  set q := exp (-y) - exp (-(r * y)) with hq
  have hq0 : 0 < q := by
    have : exp (-(r * y)) < exp (-y) := exp_lt_exp.mpr (by nlinarith)
    linarith
  have hq1 : q < 1 := by
    have : exp (-y) < 1 := by rw [← exp_zero]; exact exp_lt_exp.mpr (by linarith)
    have := exp_pos (-(r * y)); linarith
  have closed : 1 - a + a * exp (2 * (r * y)) = exp ((r + 1) * y) * (1 - q) := by
    have h2 : exp (2 * (r * y)) = exp (r * y) ^ 2 := by rw [← exp_nat_mul]; norm_num
    have h3 : exp ((r + 1) * y) * (1 - q) = exp (r*y) * exp y - exp (r * y) + exp y := by
      rw [hq]
      have x1 : exp ((r + 1) * y) = exp (r * y) * exp y := by rw [← exp_add]; ring_nf
      have x2 : exp (r * y) * exp (-(r * y)) = 1 := by rw [← exp_add]; simp
      have x3 : exp y * exp (-y) = 1 := by rw [← exp_add]; simp
      rw [x1]; linear_combination (-exp (r * y)) * x3 + (exp y) * x2
    rw [h2, h3]
    rw [hρe] at e0
    linear_combination (exp (r * y) + 1) * e0
  rw [closed, log_mul (exp_pos _).ne' (by linarith), log_exp]
  have h4 : log (1 - q) < -q := by
    have := log_lt_sub_one_of_pos (show 0 < 1 - q by linarith) (by linarith)
    linarith
  -- q ≥ (r-1) y e^{-(r+1)y/2}
  have h5 : (r - 1) * y * exp (-((r + 1) * y / 2)) ≤ q := by
    have h6 := two_mul_lt (show 0 < (r - 1) * y / 2 by nlinarith)
    have x1 : exp (-y) = exp (-((r + 1) * y / 2)) * exp ((r - 1) * y / 2) := by rw [← exp_add]; ring_nf
    have x2 : exp (-(r * y)) = exp (-((r + 1) * y / 2)) * exp (-((r - 1) * y / 2)) := by
      rw [← exp_add]; ring_nf
    rw [hq, x1, x2, ← mul_sub, mul_comm]
    exact mul_le_mul_of_nonneg_left (by linarith) (exp_pos _).le
  have h7 : 2 * (r * a) - 1 ≤ exp (-((r + 1) * y / 2)) := by
    have h8 : (r * a) ^ 2 ≤ exp (-((r - 1) * y)) := by
      rw [exp_neg, ← one_div, le_div_iff₀ (exp_pos _)]; exact am
    have h9 : exp (-((r - 1) * y)) ≤ exp (-((r + 1) * y / 2)) := exp_le_exp.mpr (by nlinarith)
    nlinarith [sq_nonneg (r * a - 1)]
  have h10 : 0 < (r - 1) * y := by nlinarith
  have h11 := mul_le_mul_of_nonneg_left h7 h10.le
  nlinarith

theorem prod_ineq (m : ℕ) (f : ℕ → ℝ) (hf : ∀ i, 0 ≤ f i ∧ f i ≤ 1) :
    1 - ∑ i ∈ range m, (1 - f i) ≤ ∏ i ∈ range m, f i ∧ ∏ i ∈ range m, f i ≤ 1 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [sum_range_succ, prod_range_succ]
    have := hf m
    have h0 : 0 ≤ ∏ i ∈ range m, f i := prod_nonneg fun i _ => (hf i).1
    constructor <;> nlinarith

theorem right_strict (hr : 3 ≤ r) (h : 1 < ρ) (b : ℝ) (hb : b = ρ ^ (r-1) * pa r ρ) :
    log (1 - b + b * exp (-(2 * (r * log ρ)))) < -(2 * (r * log ρ) * (1 - (r - 1) * b)) := by
  have hr' : (3:ℝ) ≤ r := by exact_mod_cast hr
  have hρ : 0 < ρ := by linarith
  set y := log ρ with hy
  have y0 : 0 < y := log_pos h
  have a0 := pa_pos (r := r) (by omega) h.le
  have b0 : 0 < b := by rw [hb]; positivity
  have b1 : b ≤ 1 := by
    have := pa_top (r := r) (by omega) h.le
    rw [← hb] at this
    have h2 := pa_le_inv (r := r) (by omega) h.le
    have h3 : 1 / ρ < 1 := by rw [div_lt_one hρ]; exact h
    have : 0 < ρ * (1 - b) := by linarith
    have := pos_of_mul_pos_right this hρ.le
    linarith
  -- 1/b = ∑ ρ^(-i)
  have binv : b⁻¹ = ∑ i ∈ range r, (ρ ^ i)⁻¹ := by
    rw [hb, mul_inv, pa, inv_inv, mul_sum, ← sum_range_reflect]
    refine sum_congr rfl fun i hi => ?_
    have hi := mem_range.mp hi
    rw [inv_mul_eq_div, div_eq_iff (by positivity), eq_comm, inv_mul_eq_div, div_eq_iff (by positivity), ← pow_add]
    congr 1; omega
  have key : b⁻¹ - (r - 1) ≤ exp (-(r * y)) := by
    obtain ⟨m, rfl⟩ : ∃ m, r = m + 1 := ⟨r - 1, by omega⟩
    have h2 := (prod_ineq m (fun i => (ρ ^ (i+1))⁻¹) fun i =>
      ⟨by positivity, inv_le_one_of_one_le₀ (one_le_pow₀ h.le)⟩).1
    rw [binv, sum_range_succ']
    simp only [sum_sub_distrib, sum_const, card_range, nsmul_eq_mul, mul_one, prod_inv_distrib] at h2
    rw [prod_pow_eq_pow_sum] at h2
    have h3 : m + 1 ≤ ∑ i ∈ range m, (i + 1) := by
      obtain ⟨l, rfl⟩ : ∃ l, m = l + 2 := ⟨m - 2, by omega⟩
      rw [sum_range_succ, sum_range_succ]; 
      have : ∀ l : ℕ, 0 ≤ ∑ i ∈ range l, (i+1) := fun _ => Nat.zero_le _
      cases l with
      | zero => simp
      | succ l =>
        rw [sum_range_succ']; omega
    have h4 : (ρ ^ ∑ i ∈ range m, (i + 1))⁻¹ ≤ (ρ ^ (m+1))⁻¹ := by
      gcongr; exact h.le
    have h5 : (ρ ^ (m+1))⁻¹ = exp (-(((m+1:ℕ):ℝ) * y)) := by
      rw [exp_neg, exp_nat_mul, hy, exp_log hρ]
    rw [← h5]
    simp only [pow_zero, inv_one]
    push_cast; linarith
  set L := r * y with hL
  have L0 : 0 < L := by positivity
  have h6 := two_mul_lt L0
  have hx : exp (-L) * exp L = 1 := by rw [← exp_add]; simp
  have h7 : exp (-L) * (2 * L) < 1 - exp (-(2 * L)) := by
    have : exp (-(2 * L)) = exp (-L) * exp (-L) := by rw [← exp_add]; ring_nf
    rw [this]
    calc _ < exp (-L) * (exp L - exp (-L)) := mul_lt_mul_of_pos_left h6 (exp_pos _)
      _ = _ := by rw [mul_sub, hx]
  have h8 : log (1 - b + b * exp (-(2 * L))) ≤ -(b * (1 - exp (-(2 * L)))) := by
    have := log_le_sub_one_of_pos (show 0 < 1 - b + b * exp (-(2 * L)) by
      have := mul_pos b0 (exp_pos (-(2 * L))); linarith)
    linarith
  refine lt_of_le_of_lt h8 (neg_lt_neg ?_)
  have hbi : b * b⁻¹ = 1 := mul_inv_cancel₀ b0.ne'
  calc 2 * L * (1 - (r - 1) * b) = b * ((b⁻¹ - (r - 1)) * (2 * L)) := by linear_combination (-(2 * L)) * hbi
    _ ≤ b * (exp (-L) * (2 * L)) := by gcongr
    _ < b * (1 - exp (-(2 * L))) := mul_lt_mul_of_pos_left h7 b0

/-- **Lemma 16** with a margin that depends only on `r` and `c` -/
theorem two_signs (r : ℕ) (hr : 3 ≤ r) {c : ℝ} (hc : 0 < c) :
    ∃ ξ : ℝ, 0 < ξ ∧ ξ ≤ 1 ∧ ∀ n t d (ρ a b w : ℝ), Par r c n t d ρ a b w →
      1 - a + a * exp ((2 + ξ) * (r * log ρ)) ≤ exp ((2 + ξ) * (r * log ρ) * (1 - (r - 1) * a) - ξ) ∧
      1 - b + b * exp (-((2 + ξ) * (r * log ρ))) ≤ exp (-((2 + ξ) * (r * log ρ) * (1 - (r - 1) * b)) - ξ) := by
  have hr' : (3:ℝ) ≤ r := by exact_mod_cast hr
  let f1 : ℝ → ℝ := fun ρ => 2 * (r * log ρ) * (1 - (r - 1) * pa r ρ) -
    log (1 - pa r ρ + pa r ρ * exp (2 * (r * log ρ)))
  let f2 : ℝ → ℝ := fun ρ => -(2 * (r * log ρ) * (1 - (r - 1) * (ρ ^ (r-1) * pa r ρ))) -
    log (1 - (ρ ^ (r-1) * pa r ρ) + (ρ ^ (r-1) * pa r ρ) * exp (-(2 * (r * log ρ))))
  by_cases hne : 1 + c ≤ 1 / c
  swap
  · exact ⟨1, one_pos, le_rfl, fun n t d ρ a b w P => absurd (P.rlo.trans P.rhi) hne⟩
  have hK : IsCompact (Set.Icc (1 + c) (1 / c)) := isCompact_Icc
  have hKn : (Set.Icc (1 + c) (1 / c)).Nonempty := ⟨1 + c, le_rfl, hne⟩
  have g1 : ∀ x ∈ Set.Icc (1 + c) (1 / c), 1 < x := fun x hx => by linarith [hx.1]
  have cpa : ContinuousOn (pa r) (Set.Icc (1 + c) (1 / c)) := pa_cont.mono fun x hx => (g1 x hx).le
  have clog : ContinuousOn log (Set.Icc (1 + c) (1 / c)) :=
    continuousOn_log.mono fun x hx => by have := g1 x hx; simp; linarith
  have pap : ∀ x ∈ Set.Icc (1 + c) (1 / c), 0 < pa r x ∧ pa r x < 1 ∧ x ^ (r-1) * pa r x < 1 := fun x hx => by
    have h1 := g1 x hx
    have h2 := pa_le_inv (r := r) (by omega) h1.le
    have h3 : 1 / x < 1 := by rw [div_lt_one (by linarith)]; exact h1
    have h4 := pa_top (r := r) (by omega) h1.le
    refine ⟨pa_pos (by omega) h1.le, by linarith, ?_⟩
    have : 0 < x * (1 - x ^ (r-1) * pa r x) := by linarith
    have := pos_of_mul_pos_right this (by linarith)
    linarith
  have c1 : ContinuousOn f1 (Set.Icc (1 + c) (1 / c)) := by
    have e1 : ContinuousOn (fun x => 2 * (r * log x) * (1 - (r - 1) * pa r x)) (Set.Icc (1 + c) (1 / c)) := by
      fun_prop
    have e2 : ContinuousOn (fun x => 1 - pa r x + pa r x * exp (2 * (r * log x))) (Set.Icc (1 + c) (1 / c)) := by
      fun_prop
    refine e1.sub (e2.log fun x hx => ?_)
    have := pap x hx
    have := mul_pos this.1 (exp_pos (2 * (r * log x)))
    linarith
  have c2 : ContinuousOn f2 (Set.Icc (1 + c) (1 / c)) := by
    have e0 : ContinuousOn (fun x => x ^ (r-1) * pa r x) (Set.Icc (1 + c) (1 / c)) := by fun_prop
    have e1 : ContinuousOn (fun x => -(2 * (r * log x) * (1 - (r - 1) * (x ^ (r-1) * pa r x))))
      (Set.Icc (1 + c) (1 / c)) := by fun_prop
    have e2 : ContinuousOn (fun x => 1 - (x ^ (r-1) * pa r x) + (x ^ (r-1) * pa r x) * exp (-(2 * (r * log x))))
      (Set.Icc (1 + c) (1 / c)) := by fun_prop
    refine e1.sub (e2.log fun x hx => ?_)
    have h1 := pap x hx
    have h2 := g1 x hx
    have := mul_pos (mul_pos (pow_pos (by linarith : 0 < x) (r-1)) h1.1) (exp_pos (-(2 * (r * log x))))
    linarith
  obtain ⟨x1, hx1, m1⟩ := hK.exists_isMinOn hKn c1
  obtain ⟨x2, hx2, m2⟩ := hK.exists_isMinOn hKn c2
  have p1 : 0 < f1 x1 := sub_pos.mpr (left_strict hr (g1 x1 hx1))
  have p2 : 0 < f2 x2 := sub_pos.mpr (right_strict hr (g1 x2 hx2) _ rfl)
  set μ := min (f1 x1) (f2 x2) with hμ
  have μ0 : 0 < μ := lt_min p1 p2
  set Λ := r * log (1 / c) with hΛ
  have Λ0 : 0 ≤ Λ := by
    have : 0 < log (1 / c) := log_pos (by linarith)
    positivity
  have den : 0 < 1 + r * Λ := by positivity
  refine ⟨min 1 (μ / (1 + r * Λ)), lt_min one_pos (by positivity), min_le_left _ _, fun n t d ρ a b w P => ?_⟩
  set ξ := min 1 (μ / (1 + r * Λ)) with hξ
  have ξ0 : 0 < ξ := lt_min one_pos (by positivity)
  have ξ1 : ξ * (1 + r * Λ) ≤ μ := by
    rw [← le_div_iff₀ den]; exact min_le_right _ _
  have hρ : ρ ∈ Set.Icc (1 + c) (1 / c) := ⟨P.rlo, P.rhi⟩
  have q1 : μ ≤ f1 ρ := (min_le_left _ _).trans (m1 hρ)
  have q2 : μ ≤ f2 ρ := (min_le_right _ _).trans (m2 hρ)
  simp only [f1, ← P.ha] at q1
  simp only [f2, ← P.ha, ← P.hb] at q2
  set L := r * log ρ with hL
  have L0 : 0 < L := by have := P.l0; positivity
  have LΛ : L ≤ Λ := by
    rw [hL, hΛ]; gcongr
    · linarith [P.rho1]
    · exact P.rhi
  have a0 := P.a0
  have b0 : 0 < b := by linarith [P.ab]
  have b1 : b ≤ 1 := by linarith [P.bhi, P.c0]
  have a1 := P.a13
  have ξL : ξ * L * r ≤ ξ * Λ * r := by gcongr
  have ξΛ : ξ + ξ * Λ * r ≤ μ := by linarith
  have Lr : ξ * L ≤ ξ * L * r := le_mul_of_one_le_right (by positivity) (by linarith)
  have sp : exp ((2 + ξ) * L) = exp (ξ * L) * exp (2 * L) := by rw [← exp_add]; ring_nf
  constructor
  · have h1 : 1 - a + a * exp ((2 + ξ) * L) ≤ exp (ξ * L) * (1 - a + a * exp (2 * L)) := by
      have : 1 ≤ exp (ξ * L) := one_le_exp (by positivity)
      rw [sp]; nlinarith
    refine h1.trans ?_
    rw [← exp_log (show 0 < 1 - a + a * exp (2 * L) by have := mul_pos a0 (exp_pos (2 * L)); linarith), ← exp_add]
    apply exp_le_exp.mpr
    have : 0 ≤ ξ * L * (1 - (r - 1) * a) := mul_nonneg (by positivity) (by
      have := P.ahi; have := P.c0; linarith)
    linarith
  · have h1 : 1 - b + b * exp (-((2 + ξ) * L)) ≤ 1 - b + b * exp (-(2 * L)) := by
      gcongr; linarith
    refine h1.trans ?_
    rw [← exp_log (show 0 < 1 - b + b * exp (-(2 * L)) by have := mul_pos b0 (exp_pos (-(2 * L))); linarith)]
    apply exp_le_exp.mpr
    have : ξ * L * (1 - (r - 1) * b) ≤ ξ * L * r := by
      gcongr
      have : 0 ≤ (r - 1) * b := mul_nonneg (by linarith) b0.le
      linarith
    linarith

end LargeT
