module

public import Chord.MeanBoxKernel
public import Chord.MeanBoxCheck

@[expose] public section

/-! The box integrals in closed form, and the fixed-point exponentials. -/

open Set MeasureTheory intervalIntegral

namespace Chord.AnalyticKernel.MeanBox

noncomputable def I (c : ℝ) : ℝ := ∫ t in (0 : ℝ)..1, Real.exp (-(c*t))
noncomputable def J (c : ℝ) : ℝ := ∫ t in (0 : ℝ)..1, (1-t)*Real.exp (-(c*t))

private theorem ii {f : ℝ → ℝ} (h : Continuous f) : IntervalIntegrable f volume 0 1 := h.intervalIntegrable _ _

theorem mul_I (c : ℝ) : c*I c = 1-Real.exp (-c) := by
  have h : ∀ t ∈ uIcc (0 : ℝ) 1, HasDerivAt (fun t => -Real.exp (-(c*t))) (c*Real.exp (-(c*t))) t := by
    intro t _
    have h : HasDerivAt (fun t : ℝ => -(c*t)) (-c) t := (((hasDerivAt_id t).const_mul c).neg).congr_deriv (by ring)
    exact h.exp.neg.congr_deriv (by ring)
  have := integral_eq_sub_of_hasDerivAt h (ii (by fun_prop))
  rw [I,← intervalIntegral.integral_const_mul,this]; simp; ring

theorem mul_J (c : ℝ) : c*J c = 1-I c := by
  have h : ∀ t ∈ uIcc (0 : ℝ) 1, HasDerivAt (fun t => -((1-t)*Real.exp (-(c*t))))
      (Real.exp (-(c*t))+c*((1-t)*Real.exp (-(c*t)))) t := by
    intro t _
    have h : HasDerivAt (fun t : ℝ => -(c*t)) (-c) t := (((hasDerivAt_id t).const_mul c).neg).congr_deriv (by ring)
    have h' : HasDerivAt (fun t : ℝ => 1-t) (-1) t := (hasDerivAt_id t).const_sub 1
    exact (h'.mul h.exp).neg.congr_deriv (by ring)
  have := integral_eq_sub_of_hasDerivAt h (ii (by fun_prop))
  rw [intervalIntegral.integral_add (ii (by fun_prop)) (ii (by fun_prop)),intervalIntegral.integral_const_mul] at this
  change I c+c*J c = _ at this
  simp at this; linarith

theorem flip_unit (f : ℝ → ℝ) : ∫ t in (0 : ℝ)..1, f (1-t) = ∫ t in (0 : ℝ)..1, f t := by
  rw [intervalIntegral.integral_comp_sub_left]; simp

theorem I_flip (c : ℝ) : ∫ t in (0 : ℝ)..1, Real.exp (-(c*(1-t))) = I c := flip_unit fun t => Real.exp (-(c*t))
theorem J_flip (c : ℝ) : ∫ t in (0 : ℝ)..1, t*Real.exp (-(c*(1-t))) = J c := by
  rw [J,← flip_unit]; congr 1; ext t; ring_nf

theorem I_sub_J (c : ℝ) : ∫ t in (0 : ℝ)..1, t*Real.exp (-(c*t)) = I c-J c := by
  rw [I,J,← intervalIntegral.integral_sub (ii (by fun_prop)) (ii (by fun_prop))]
  congr 1; ext t; ring

theorem I_neg (w : ℝ) : I (-w) = Real.exp w*I w := by
  rw [← I_flip w,I,← intervalIntegral.integral_const_mul]; congr 1; ext t
  rw [← Real.exp_add]; ring_nf

theorem I_sub_J_neg (w : ℝ) : I (-w)-J (-w) = Real.exp w*J w := by
  rw [← J_flip w,← I_sub_J,← intervalIntegral.integral_const_mul]; congr 1; ext t
  rw [mul_left_comm,← Real.exp_add]; ring_nf

theorem N₀_eq (a u : ℝ) : N₀ a u = I u-Real.exp (-u)*I (a-u) := by
  rw [← I_flip u,I,← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_sub (ii (by fun_prop)) (ii (by fun_prop)),N₀]
  congr 1; ext t; unfold weight
  have e : Real.exp (-(u*(1-t)))*Real.exp (-(a*t)) = Real.exp (-u)*Real.exp (-((a-u)*t)) := by
    rw [← Real.exp_add,← Real.exp_add]; congr 1; ring
  linarith [e]

theorem N₁_eq (a u : ℝ) : N₁ a u = J u-Real.exp (-u)*(I (a-u)-J (a-u)) := by
  rw [← J_flip u,← I_sub_J,← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_sub (ii (by fun_prop)) (ii (by fun_prop)),N₁]
  congr 1; ext t; unfold weight
  have e : Real.exp (-(u*(1-t)))*Real.exp (-(a*t)) = Real.exp (-u)*Real.exp (-((a-u)*t)) := by
    rw [← Real.exp_add,← Real.exp_add]; congr 1; ring
  linear_combination -t*e

theorem N₀_eq' (a u : ℝ) : N₀ a u = I u-Real.exp (-a)*I (u-a) := by
  rw [N₀_eq,show a-u = -(u-a) by ring,I_neg,← mul_assoc,← Real.exp_add]; ring_nf

theorem N₁_eq' (a u : ℝ) : N₁ a u = J u-Real.exp (-a)*J (u-a) := by
  rw [N₁_eq,show a-u = -(u-a) by ring,I_sub_J_neg,← mul_assoc,← Real.exp_add]; ring_nf

theorem I_nonneg (c : ℝ) : 0 ≤ I c := integral_nonneg zero_le_one fun _ _ => (Real.exp_pos _).le
theorem J_nonneg (c : ℝ) : 0 ≤ J c := integral_nonneg zero_le_one fun _ h =>
  mul_nonneg (sub_nonneg.mpr h.2) (Real.exp_pos _).le

theorem I_le_one {c : ℝ} (hc : 0 ≤ c) : I c ≤ 1 := by
  linarith [mul_J c,mul_nonneg hc (J_nonneg c)]

theorem J_le_half {c : ℝ} (hc : 0 ≤ c) : J c ≤ 1/2 := by
  have h : J c ≤ ∫ t in (0 : ℝ)..1, (1-t) := by
    refine integral_mono_on zero_le_one (ii (by fun_prop)) (ii (by fun_prop)) fun t ht => ?_
    exact mul_le_of_le_one_right (sub_nonneg.mpr ht.2)
      (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hc ht.1)))
  have e : ∫ t in (0 : ℝ)..1, (1-t) = 1/2 := by
    rw [intervalIntegral.integral_sub (ii (by fun_prop)) (ii (by fun_prop))]; simp; norm_num
  linarith

/-! ### Fixed point -/

/-- `n` approximates `x` at scale 2^31 with error at most `e` units. -/
def Near (n : ℕ) (x e : ℝ) : Prop := |(n : ℝ)-2147483648*x| ≤ e

theorem Near.mono {n : ℕ} {x e f : ℝ} (h : Near n x e) (hf : e ≤ f) : Near n x f := le_trans h hf

theorem near_div {n d : ℕ} (hd : 0 < d) : |((n/d : ℕ) : ℝ)-n/d| ≤ 1 := by
  have h₁ : ((n/d : ℕ) : ℝ) ≤ (n : ℝ)/d := Nat.cast_div_le
  have h₂ : (n : ℝ)/d < (n/d : ℕ)+1 := by
    rw [div_lt_iff₀ (by exact_mod_cast hd),mul_comm]
    exact_mod_cast Nat.lt_mul_div_succ n hd
  rw [abs_le]; constructor <;> linarith

theorem Near.sub {n m : ℕ} {x y e f : ℝ} (hn : Near n x e) (hm : Near m y f) (h : y ≤ x) :
    Near (n-m) (x-y) (e+f) := by
  unfold Near at *
  rw [abs_le] at *
  rcases le_total m n with h' | h'
  · rw [Nat.cast_sub h']; constructor <;> linarith [hn.1,hn.2,hm.1,hm.2]
  · have : (n : ℝ) ≤ m := by exact_mod_cast h'
    rw [Nat.sub_eq_zero_of_le h',Nat.cast_zero]; constructor <;> linarith [hn.1,hn.2,hm.1,hm.2]

theorem near_one : Near 2147483648 1 0 := by unfold Near; norm_num

theorem Near.one_sub {m : ℕ} {y f : ℝ} (hm : Near m y f) (h : y ≤ 1) :
    Near (2147483648-m) (1-y) f := by simpa using near_one.sub hm h

theorem Near.mul {n m : ℕ} {x y e f : ℝ} (hn : Near n x e) (hm : Near m y f) (hx : x ∈ Icc (0 : ℝ) 1)
    (hy : y ∈ Icc (0 : ℝ) 1) (he : e ≤ 32768) (hf : f ≤ 32768) :
    Near (n*m/2147483648) (x*y) (x*f+y*e+2) := by
  have hd := near_div (n := n*m) (d := 2147483648) (by norm_num)
  have he₀ : 0 ≤ e := (abs_nonneg _).trans hn
  have hf₀ : 0 ≤ f := (abs_nonneg _).trans hm
  unfold Near at *
  have hp : |((n : ℝ)-2147483648*x)*((m : ℝ)-2147483648*y)| ≤ 32768*32768 := by
    rw [abs_mul]; exact mul_le_mul (hn.trans he) (hm.trans hf) (abs_nonneg _) (by norm_num)
  have e₁ := abs_le.mp hn; have e₂ := abs_le.mp hm; have e₃ := abs_le.mp hp
  have e₄ := abs_le.mp hd
  push_cast at e₄ ⊢
  have key : (n : ℝ)*m/2147483648 = ((n : ℝ)-2147483648*x)*((m : ℝ)-2147483648*y)/2147483648+
    x*((m : ℝ)-2147483648*y)+y*((n : ℝ)-2147483648*x)+2147483648*(x*y) := by ring
  rw [key] at e₄
  have a₁ := mul_le_mul_of_nonneg_left e₂.1 hx.1; have a₂ := mul_le_mul_of_nonneg_left e₂.2 hx.1
  have a₃ := mul_le_mul_of_nonneg_left e₁.1 hy.1; have a₄ := mul_le_mul_of_nonneg_left e₁.2 hy.1
  rw [abs_le]; constructor <;> nlinarith [e₃.1,e₃.2,e₄.1,e₄.2]

theorem Near.mul' {n m : ℕ} {x y e f : ℝ} (hn : Near n x e) (hm : Near m y f) (hx : x ∈ Icc (0 : ℝ) 1)
    (hy : y ∈ Icc (0 : ℝ) 1) (he : e ≤ 32768) (hf : f ≤ 32768) :
    Near (n*m/2147483648) (x*y) (e+f+2) := (hn.mul hm hx hy he hf).mono (by
  have he₀ : 0 ≤ e := (abs_nonneg _).trans hn
  have hf₀ : 0 ≤ f := (abs_nonneg _).trans hm
  nlinarith [mul_le_of_le_one_left hf₀ hx.2,mul_le_of_le_one_left he₀ hy.2])

/-- Division by an exact argument X = 2^31 x with x ≥ 1/2. -/
theorem Near.quot {n X : ℕ} {z x e : ℝ} (hn : Near n (x*z) e) (hX : (X : ℝ) = 2147483648*x) (hx : 1/2 ≤ x) :
    Near (n*2147483648/X) z (2*e+1) := by
  have hX₀ : 0 < X := by
    have : (0 : ℝ) < X := by rw [hX]; linarith
    exact_mod_cast this
  have he₀ : 0 ≤ e := (abs_nonneg _).trans hn
  have hd := abs_le.mp (near_div (n := n*2147483648) hX₀)
  have e₁ := abs_le.mp hn
  have hx₀ : 0 < x := by linarith
  push_cast at hd
  have key : (n : ℝ)*2147483648/X = 2147483648*z+((n : ℝ)-2147483648*(x*z))/x := by rw [hX]; field_simp; ring
  rw [key] at hd
  have b₁ : ((n : ℝ)-2147483648*(x*z))/x ≤ 2*e := by rw [div_le_iff₀ hx₀]; nlinarith
  have b₂ : -(2*e) ≤ ((n : ℝ)-2147483648*(x*z))/x := by rw [le_div_iff₀ hx₀]; nlinarith
  unfold Near; rw [abs_le]; constructor <;> linarith [hd.1,hd.2]

/-! ### The polynomial -/

private theorem step {y t k : ℕ} {x τ : ℝ} (hk : 3 ≤ k) (hy : (y : ℝ) = 2147483648*x) (hx : x ∈ Icc (0 : ℝ) (1/2))
    (ht : Near t τ (3/2)) (hτ : τ ∈ Icc (0 : ℝ) 1) :
    Near (2147483648-y*t/(k*2147483648)) (1-x*τ/k) (3/2) ∧ 1-x*τ/k ∈ Icc (0 : ℝ) 1 := by
  have hk' : (3 : ℝ) ≤ k := by exact_mod_cast hk
  have hk₀ : (0 : ℝ) < k := by linarith
  have hx₁ : x*τ ≤ 1/2 := by nlinarith [hx.1,hx.2,hτ.1,hτ.2]
  have hx₀ : 0 ≤ x*τ := mul_nonneg hx.1 hτ.1
  have hle : x*τ/k ≤ 1 := by rw [div_le_one hk₀]; linarith
  refine ⟨Near.one_sub ?_ hle,sub_nonneg.mpr hle,sub_le_self _ (div_nonneg hx₀ hk₀.le)⟩
  have hd := abs_le.mp (near_div (n := y*t) (d := k*2147483648) (by positivity))
  have e₁ := abs_le.mp ht
  push_cast at hd
  have key : (y : ℝ)*t/(k*2147483648) = 2147483648*(x*τ/k)+x*((t : ℝ)-2147483648*τ)/k := by rw [hy]; field_simp; ring
  rw [key] at hd
  have b₁ : x*((t : ℝ)-2147483648*τ)/k ≤ 1/2 := by rw [div_le_iff₀ hk₀]; nlinarith [hx.1,hx.2]
  have b₂ : -(1/2) ≤ x*((t : ℝ)-2147483648*τ)/k := by rw [le_div_iff₀ hk₀]; nlinarith [hx.1,hx.2]
  unfold Near; rw [abs_le]; constructor <;> linarith [hd.1,hd.2]

theorem near_horner {y : ℕ} {x : ℝ} (hy : (y : ℝ) = 2147483648*x) (hx : x ∈ Icc (0 : ℝ) (1/2)) :
    Near (horner y) (J x) 2 := by
  have h₁₀ : Near (2147483648-y/10) (1-x/10) (3/2) ∧ 1-x/10 ∈ Icc (0 : ℝ) 1 := by
    refine ⟨Near.one_sub ?_ (by linarith [hx.2]),by linarith [hx.2],by linarith [hx.1]⟩
    have hd := abs_le.mp (near_div (n := y) (d := 10) (by norm_num))
    push_cast at hd; rw [hy] at hd
    unfold Near; rw [abs_le]; constructor <;> linarith [hd.1,hd.2]
  have h₉ := step (k := 9) (by norm_num) hy hx h₁₀.1 h₁₀.2
  have h₈ := step (k := 8) (by norm_num) hy hx h₉.1 h₉.2
  have h₇ := step (k := 7) (by norm_num) hy hx h₈.1 h₈.2
  have h₆ := step (k := 6) (by norm_num) hy hx h₇.1 h₇.2
  have h₅ := step (k := 5) (by norm_num) hy hx h₆.1 h₆.2
  have h₄ := step (k := 4) (by norm_num) hy hx h₅.1 h₅.2
  have h₃ := (step (k := 3) (by norm_num) hy hx h₄.1 h₄.2).1
  push_cast at h₃
  set P := 1-x*(1-x*(1-x*(1-x*(1-x*(1-x*(1-x*(1-x/10)/9)/8)/7)/6)/5)/4)/3 with hP
  have hJ : |P/2-J x| ≤ 1/10000000000 := by
    rcases hx.1.eq_or_lt with h | h
    · subst h
      have : J 0 = 1/2 := by
        unfold J; simp only [zero_mul,neg_zero,Real.exp_zero,mul_one]
        rw [intervalIntegral.integral_sub (ii (by fun_prop)) (ii (by fun_prop))]; simp; norm_num
      rw [this,hP]; norm_num
    · have hb := Real.exp_bound (x := -x) (by rw [abs_neg,abs_of_nonneg hx.1]; linarith [hx.2]) (n := 11) (by norm_num)
      rw [abs_neg,abs_of_nonneg hx.1] at hb
      have e₁ : Real.exp (-x) = 1-x+x^2*J x := by linear_combination mul_I x-x*mul_J x
      have e₂ : ∑ m ∈ Finset.range 11, (-x)^m/(m.factorial : ℝ) = 1-x+x^2*(P/2) := by
        rw [hP]; simp [Finset.sum_range_succ,Nat.factorial]; ring
      rw [e₁,e₂,show 1-x+x^2*J x-(1-x+x^2*(P/2)) = x^2*(J x-P/2) by ring,abs_mul,abs_of_nonneg (sq_nonneg x),
        show x^11 = x^2*x^9 by ring,mul_assoc] at hb
      have hb' := le_of_mul_le_mul_left hb (by positivity)
      rw [abs_sub_comm]
      refine hb'.trans ?_
      have : x^9 ≤ (1/2)^9 := pow_le_pow_left₀ hx.1 hx.2 9
      norm_num [Nat.factorial] at this ⊢; linarith
  have hd := abs_le.mp (near_div (n := 2147483648-y*(2147483648-y*(2147483648-y*(2147483648-y*(2147483648-y*
    (2147483648-y*(2147483648-y*(2147483648-y/10)/(9*2147483648))/(8*2147483648))/(7*2147483648))/
      (6*2147483648))/(5*2147483648))/(4*2147483648))/(3*2147483648)) (d := 2) (by norm_num))
  have e₁ := abs_le.mp h₃; have e₂ := abs_le.mp hJ
  change Near ((2147483648-y*(2147483648-y*(2147483648-y*(2147483648-y*(2147483648-y*
    (2147483648-y*(2147483648-y*(2147483648-y/10)/(9*2147483648))/(8*2147483648))/(7*2147483648))/
      (6*2147483648))/(5*2147483648))/(4*2147483648))/(3*2147483648))/2) _ _
  unfold Near; rw [abs_le]
  constructor <;> linarith [hd.1,hd.2,e₁.1,e₁.2,e₂.1,e₂.2]

end Chord.AnalyticKernel.MeanBox
