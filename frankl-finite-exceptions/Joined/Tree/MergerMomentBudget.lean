module

public import Joined.Tree.RepairMoment

@[expose] public section

open Finset

namespace WindowTree

/-- The exceptional repair enlarges the greedy moment multiplier from
(1.3) to (1.5), with an explicit squared clip-width charge. -/
theorem completed_merger_moment_budget (left right Rgreedy Rcap c b M p h : ℝ)
    (hg₀ : 0 ≤ Rgreedy) (hc₀ : 0 ≤ Rcap) (hc : 0 ≤ c) (hp : 0 ≤ p)
    (hg : Rgreedy ≤ (13/10)*(left+right))
    (hcap : Real.sqrt Rcap ≤ Real.sqrt Rgreedy +
      Real.sqrt (1+c)*(4*b*M*p^(1/h : ℝ))) :
    Rcap ≤ (3/2)*(left+right)+120*(1+c)*b^2*M^2*p^(2/h : ℝ) := by
  let u := Real.sqrt Rgreedy
  let v := Real.sqrt (1+c)*(4*b*M*p^(1/h : ℝ))
  have hu : u^2 = Rgreedy := Real.sq_sqrt hg₀
  have hv : v^2 = 16*(1+c)*b^2*M^2*p^(2/h : ℝ) := by
    dsimp [v]
    rw [mul_pow,Real.sq_sqrt (by positivity),mul_pow,← Real.rpow_mul_natCast hp]
    rw [show (1/h : ℝ)*(2 : ℕ) = 2/h by push_cast; ring]
    ring
  have hsq : Rcap ≤ (u+v)^2 := by
    rw [← Real.sq_sqrt hc₀]
    exact pow_le_pow_left₀ (Real.sqrt_nonneg _) hcap 2
  calc
    _ ≤ (u+v)^2 := hsq
    _ ≤ (15/13)*u^2+(15/2)*v^2 := by nlinarith only [sq_nonneg (2*u-13*v)]
    _ = (15/13)*Rgreedy+120*(1+c)*b^2*M^2*p^(2/h : ℝ) := by rw [hu,hv]; ring
    _ ≤ _ := by linarith only [mul_le_mul_of_nonneg_left hg (by norm_num : (0 : ℝ) ≤ 15/13)]

/-- Polynomial control of the normalized repair charge at every node
follows from the exponential bad-pool tail above the fixed threshold. -/
theorem repair_probability_linear_budget (B b : ℕ) (κ α δ p : ℝ)
    (hα : 0 < α) (hδ : 0 ≤ δ) (hp : 0 ≤ p ∧ p ≤ 1)
    (hsmall : δ^(κ*α) ≤ 1/4)
    (hexp : B ≤ b → p ≤ δ^(κ*b)) :
    (b : ℝ)*p^α ≤ B+1 := by
  by_cases hBb : B ≤ b
  · have htail : p^α ≤ (1/4 : ℝ)^b := calc
      _ ≤ (δ^(κ*b))^α := Real.rpow_le_rpow hp.1 (hexp hBb) hα.le
      _ = (δ^(κ*α))^b := by
        rw [← Real.rpow_mul hδ,← Real.rpow_mul_natCast hδ]
        congr 1
        ring
      _ ≤ _ := pow_le_pow_left₀ (by positivity) hsmall _
    have hpow (i : ℕ) : (i : ℝ) ≤ (2 : ℝ)^i := by
      induction i with
      | zero => norm_num
      | succ i ih =>
        have h₂ : (1 : ℝ) ≤ (2 : ℝ)^i := one_le_pow₀ (by norm_num)
        simp only [Nat.cast_succ,pow_succ]
        linarith
    have hb := hpow b
    calc
      _ ≤ (2 : ℝ)^b*(1/4 : ℝ)^b := mul_le_mul hb htail (Real.rpow_nonneg hp.1 _) (by positivity)
      _ = (1/2 : ℝ)^b := by rw [← mul_pow]; norm_num
      _ ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
      _ ≤ _ := le_add_of_nonneg_left (Nat.cast_nonneg B)
  · have hp' : p^α ≤ 1 := by
      simpa using Real.rpow_le_rpow hp.1 hp.2 hα.le
    have hb : (b : ℝ) ≤ B := by exact_mod_cast (le_of_not_ge hBb)
    exact (mul_le_of_le_one_right (Nat.cast_nonneg b) hp').trans (hb.trans (by linarith))

/-- The local centered moment envelopes give the exact summable power
in the mean error per row of the parent. -/
theorem completed_merger_per_row_mean (b K c C D M s₁ s₂ R₁ R₂ : ℝ)
    (hb : 0 < b) (hK : 0 < K) (hc : 0 < c) (hC : 0 ≤ C)
    (hR₁ : c*s₁^2 ≤ R₁) (hR₂ : c*s₂^2 ≤ R₂)
    (hsize : R₁+R₂ ≤ 2*D*M^2*b^(317/200 : ℝ)) :
    C*s₁*s₂/(b*K)/b ≤ (C*D/c)*(M^2/K)*b^(-83/200 : ℝ) := by
  have hprod : c*(s₁*s₂) ≤ D*M^2*b^(317/200 : ℝ) := by
    nlinarith only [mul_nonneg hc.le (sq_nonneg (s₁-s₂)),hR₁,hR₂,hsize]
  have hprod' : s₁*s₂ ≤ D*M^2*b^(317/200 : ℝ)/c := by
    apply (le_div_iff₀ hc).mpr
    rwa [mul_comm (s₁*s₂)]
  calc
    _ = (C/(b*K*b))*(s₁*s₂) := by ring
    _ ≤ (C/(b*K*b))*(D*M^2*b^(317/200 : ℝ)/c) :=
      mul_le_mul_of_nonneg_left hprod' (by positivity)
    _ = _ := by
      rw [show (317/200 : ℝ) = -83/200 + 2 by norm_num, Real.rpow_add hb, Real.rpow_two]
      field_simp

end WindowTree
