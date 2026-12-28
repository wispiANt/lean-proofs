module

public import Mathlib.Analysis.MeanInequalities
public import Joined.WindowMerge.ActualTripleMixed

@[expose] public section

open scoped BigOperators

namespace WindowMerge

theorem weighted_bernoulli_spread_bound {Ω : Type*} [Fintype Ω] (w p : Ω → ℝ)
    (hw : ∀ x, 0 ≤ w x) (hm : ∑ x, w x = 1) :
    let P := ∑ x, w x*p x
    (∑ x, w x*(p x*(1-p x))) ≤ P*(1-P) := by
  let P := ∑ x, w x*p x
  have he (x : Ω) : w x*(p x-P)^2 =
      w x*(p x)^2-2*P*(w x*p x)+w x*P^2 := by ring
  have hh : 0 ≤ ∑ x, w x*(p x-P)^2 := Finset.sum_nonneg fun x _ => mul_nonneg (hw x) (sq_nonneg _)
  simp only [he,Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.mul_sum,← Finset.sum_mul,hm,one_mul] at hh
  change 0 ≤ (∑ x, w x*(p x)^2)-2*P*P+P^2 at hh
  have h (x : Ω) : w x*(p x*(1-p x)) = w x*p x-w x*(p x)^2 := by ring
  simp only [h,Finset.sum_sub_distrib]
  change P-(∑ x, w x*(p x)^2) ≤ P*(1-P)
  nlinarith only [hh]

theorem weighted_complementary_power_average {Ω : Type*} [Fintype Ω] (w a b : Ω → ℝ)
    (hw : ∀ x, 0 ≤ w x) (ha : ∀ x, 0 ≤ a x) (hb : ∀ x, 0 ≤ b x)
    (p q : ℝ) (hp : 0 < p) (hq : 0 < q) (hpq : p+q = 1) :
    (∑ x, w x*(a x)^p*(b x)^q) ≤
      (∑ x, w x*a x)^p*(∑ x, w x*b x)^q := by
  let F (i) := (w i*a i)^p
  let G (i) := (w i*b i)^q
  have hp' : p < 1 := by linarith
  have hconj : (1/p).HolderConjugate (1/q) := by
    refine Real.holderConjugate_iff.2 ⟨(lt_div_iff₀ hp).2 (by simpa using hp'),?_⟩
    simpa using hpq
  have hF (i) : 0 ≤ F i := Real.rpow_nonneg (mul_nonneg (hw i) (ha i)) _
  have hG (i) : 0 ≤ G i := Real.rpow_nonneg (mul_nonneg (hw i) (hb i)) _
  have hh := Real.inner_le_Lp_mul_Lq_of_nonneg (s := Finset.univ) hconj
    (fun i _ => hF i) (fun i _ => hG i)
  have h₁ (i) : F i^(1/p) = w i*a i := by
    dsimp only [F]
    rw [← Real.rpow_mul (mul_nonneg (hw i) (ha i)),mul_one_div_cancel hp.ne',Real.rpow_one]
  have h₂ (i) : G i^(1/q) = w i*b i := by
    dsimp only [G]
    rw [← Real.rpow_mul (mul_nonneg (hw i) (hb i)),mul_one_div_cancel hq.ne',Real.rpow_one]
  have h₃ (i) : F i*G i = w i*(a i)^p*(b i)^q := by
    dsimp only [F,G]
    rw [Real.mul_rpow (hw i) (ha i),Real.mul_rpow (hw i) (hb i)]
    have he : (w i)^p*(w i)^q = w i := by
      rw [← Real.rpow_add' (hw i) (by linarith),hpq,Real.rpow_one]
    linear_combination ((a i)^p*(b i)^q)*he
  simpa only [h₁,h₂,h₃,one_div_one_div] using hh

/-- Averaging conditional mixed estimates preserves complementary
variance powers with unconditional Bernoulli variances. -/
theorem mixed_jump_average {Ω : Type*} [Fintype Ω] (w x y D : Ω → ℝ)
    (hw : ∀ i, 0 ≤ w i) (hm : ∑ i, w i = 1)
    (hx : ∀ i, x i ∈ Set.Icc 0 1) (hy : ∀ i, y i ∈ Set.Icc 0 1)
    (C p q : ℝ) (hC : 0 ≤ C) (hp : 0 < p) (hq : 0 < q) (hpq : p+q = 1)
    (hD : ∀ i, |D i| ≤ C*(x i*(1-x i))^p*(y i*(1-y i))^q) :
    let X := ∑ i, w i*x i
    let Y := ∑ i, w i*y i
    |∑ i, w i*D i| ≤ C*(X*(1-X))^p*(Y*(1-Y))^q := by
  let a (i) := x i*(1-x i)
  let b (i) := y i*(1-y i)
  have ha (i) : 0 ≤ a i := mul_nonneg (hx i).1 (sub_nonneg.mpr (hx i).2)
  have hb (i) : 0 ≤ b i := mul_nonneg (hy i).1 (sub_nonneg.mpr (hy i).2)
  let X := ∑ i, w i*x i
  let Y := ∑ i, w i*y i
  have hX : ∑ i, w i*a i ≤ X*(1-X) := weighted_bernoulli_spread_bound w x hw hm
  have hY : ∑ i, w i*b i ≤ Y*(1-Y) := weighted_bernoulli_spread_bound w y hw hm
  have hx₀ : 0 ≤ ∑ i, w i*a i := Finset.sum_nonneg fun i _ => mul_nonneg (hw i) (ha i)
  have hy₀ : 0 ≤ ∑ i, w i*b i := Finset.sum_nonneg fun i _ => mul_nonneg (hw i) (hb i)
  change _ ≤ C*(X*(1-X))^p*(Y*(1-Y))^q
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ i, C*(w i*(a i)^p*(b i)^q) := by
      refine Finset.sum_le_sum fun i _ => ?_
      rw [abs_mul,abs_of_nonneg (hw i)]
      exact (mul_le_mul_of_nonneg_left (hD i) (hw i)).trans_eq (by ring)
    _ = C*(∑ i, w i*(a i)^p*(b i)^q) := by rw [Finset.mul_sum]
    _ ≤ C*((∑ i, w i*a i)^p*(∑ i, w i*b i)^q) :=
      mul_le_mul_of_nonneg_left (weighted_complementary_power_average w a b hw ha hb p q hp hq hpq) hC
    _ ≤ _ := by
      rw [mul_assoc]
      refine mul_le_mul_of_nonneg_left (mul_le_mul (Real.rpow_le_rpow hx₀ hX hp.le)
        (Real.rpow_le_rpow hy₀ hY hq.le) (Real.rpow_nonneg hy₀ _) (Real.rpow_nonneg (hx₀.trans hX) _)) hC

end WindowMerge
