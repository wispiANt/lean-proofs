module

public import Joined.WindowMerge.PoolLaw

@[expose] public section

open scoped BigOperators

namespace WindowMerge

noncomputable section

def resetPoissonCoefficient (l : ℝ) (k : ℕ) : ℝ :=
  if k = 0 then 1 else ∑ n ∈ Finset.range (⌊l+l⌋₊+1-k), poissonMass l n

theorem reset_poisson_coefficient_deficit (l : ℝ) (hl : 0 ≤ l) (k : ℕ) :
    0 ≤ resetPoissonCoefficient l k ∧ resetPoissonCoefficient l k ≤ 1 ∧
      1-resetPoissonCoefficient l k ≤ (3/2:ℝ)^k*Real.exp (-l/6) := by
  by_cases hk : k = 0
  · simpa [resetPoissonCoefficient,hk] using Real.exp_nonneg (-l/6)
  · have h := poisson_surviving_mass l hl k
    obtain ⟨hlo,hhi⟩ := poisson_shifted_tail l hl k
    rw [resetPoissonCoefficient,ite_eq_right hk]
    have h₀ : 0 ≤ ∑ n ∈ Finset.range (⌊l+l⌋₊+1-k), poissonMass l n :=
      Finset.sum_nonneg fun n _ => by unfold poissonMass; positivity
    rw [← two_mul l] at h₀ ⊢
    exact ⟨h₀,by linarith only [h,hlo],by linarith only [h,hhi]⟩

private theorem finite_exponential_series (u : ℝ) (hu : 0 ≤ u) (N : ℕ) :
    (∑ k ∈ Finset.range N, u^k/(k.factorial:ℝ)) ≤ Real.exp u := by
  have h : HasSum (fun k : ℕ => u^k/(k.factorial:ℝ)) (Real.exp u) := by
    simpa only [Real.exp_eq_exp_ℝ] using NormedSpace.expSeries_div_hasSum_exp u
  rw [← h.tsum_eq]
  exact h.summable.sum_le_tsum _ fun _ _ => by positivity

/-- The Poisson truncation comparison with two kinds of marks.
A shared count truncates the total degree. Separate counts truncate
the two degrees independently. The bound is uniform in the mixed
coefficients of a bounded test. -/
theorem joint_poisson_cutoff_compare_signed (l l₁ l₂ t u : ℝ)
    (hl : |t| + |u| ≤ l/18)
    (hl₁ : |t| + |u| ≤ l₁/18) (hl₂ : |t| + |u| ≤ l₂/18)
    (N M : ℕ) (g : ℕ → ℕ → ℝ) (hg : ∀ j k, |g j k| ≤ 1) :
    |∑ j ∈ Finset.range N, ∑ k ∈ Finset.range M,
      (t^j/(j.factorial:ℝ))*(u^k/(k.factorial:ℝ))*g j k *
        (resetPoissonCoefficient l (j+k)-
          resetPoissonCoefficient l₁ j*resetPoissonCoefficient l₂ k)| ≤
      Real.exp (-l/12)+Real.exp (-l₁/12)+Real.exp (-l₂/12) := by
  let q : ℝ := 3/2
  let W (j k : ℕ) := (t^j/(j.factorial:ℝ))*(u^k/(k.factorial:ℝ))
  let V (j k : ℕ) := ((q*|t|)^j/(j.factorial:ℝ))*((q*|u|)^k/(k.factorial:ℝ))
  let E := Real.exp (-l/6)+Real.exp (-l₁/6)+Real.exp (-l₂/6)
  have hq : 1 ≤ q := by norm_num [q]
  have hclip : 0 ≤ |t| + |u| := add_nonneg (abs_nonneg _) (abs_nonneg _)
  have he : 0 ≤ E := by dsimp [E]; positivity
  have hdef (j k : ℕ) :
      |resetPoissonCoefficient l (j+k)-
        resetPoissonCoefficient l₁ j*resetPoissonCoefficient l₂ k| ≤ q^(j+k)*E := by
    obtain ⟨hx₀,hx₁,hx⟩ := reset_poisson_coefficient_deficit l (by linarith) (j+k)
    obtain ⟨hy₀,hy₁,hy⟩ := reset_poisson_coefficient_deficit l₁ (by linarith) j
    obtain ⟨hz₀,hz₁,hz⟩ := reset_poisson_coefficient_deficit l₂ (by linarith) k
    let x := resetPoissonCoefficient l (j+k)
    let y := resetPoissonCoefficient l₁ j
    let z := resetPoissonCoefficient l₂ k
    have hyz : y*z ≤ 1 := (mul_le_mul_of_nonneg_right hy₁ hz₀).trans (by simpa using hz₁)
    have hj : q^j ≤ q^(j+k) := pow_le_pow_right₀ hq (Nat.le_add_right _ _)
    have hk : q^k ≤ q^(j+k) := pow_le_pow_right₀ hq (Nat.le_add_left _ _)
    have h₁ := hy.trans (mul_le_mul_of_nonneg_right hj (Real.exp_nonneg _))
    have h₂ := hz.trans (mul_le_mul_of_nonneg_right hk (Real.exp_nonneg _))
    have h₃ := mul_nonneg hy₀ hz₀
    have h₄ := mul_nonneg (sub_nonneg.mpr hy₁) (sub_nonneg.mpr hz₁)
    change |x-y*z| ≤ q^(j+k)*E
    rw [abs_le]
    constructor <;> dsimp only [E] <;> nlinarith only [hx₀,hx₁,hx,hy₀,hy₁,hz₀,hz₁,hyz,h₁,h₂,h₃,h₄]
  have hterm (j k : ℕ) :
      |W j k*g j k*(resetPoissonCoefficient l (j+k)-
        resetPoissonCoefficient l₁ j*resetPoissonCoefficient l₂ k)| ≤ E*V j k := by
    rw [abs_mul,abs_mul]
    have h₁ : |W j k| *|g j k| ≤ |W j k| *1 := mul_le_mul_of_nonneg_left (hg j k) (abs_nonneg _)
    have h₂ : 0 ≤ |resetPoissonCoefficient l (j+k) -
        resetPoissonCoefficient l₁ j*resetPoissonCoefficient l₂ k| := abs_nonneg _
    have h := mul_le_mul h₁ (hdef j k) h₂ (mul_nonneg (abs_nonneg _) zero_le_one)
    refine h.trans_eq ?_
    dsimp only [V,W]
    rw [abs_mul, abs_div, abs_div, abs_pow, abs_pow,
      abs_of_nonneg (by positivity : (0:ℝ) ≤ j.factorial),
      abs_of_nonneg (by positivity : (0:ℝ) ≤ k.factorial), pow_add, mul_pow, mul_pow]
    ring
  have hsum : (∑ j ∈ Finset.range N, ∑ k ∈ Finset.range M, V j k) ≤
      Real.exp (q*(|t| + |u|)) := by
    simp only [V,← Finset.mul_sum,← Finset.sum_mul]
    rw [mul_add,Real.exp_add]
    exact mul_le_mul (finite_exponential_series (q*|t|) (by dsimp [q]; positivity) N)
      (finite_exponential_series (q*|u|) (by dsimp [q]; positivity) M)
      (Finset.sum_nonneg fun _ _ => by dsimp [q]; positivity) (Real.exp_nonneg _)
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ j ∈ Finset.range N, ∑ k ∈ Finset.range M, E*V j k :=
      Finset.sum_le_sum fun j _ => (Finset.abs_sum_le_sum_abs _ _).trans
        (Finset.sum_le_sum fun k _ => hterm j k)
    _ = E*(∑ j ∈ Finset.range N, ∑ k ∈ Finset.range M, V j k) := by simp only [Finset.mul_sum]
    _ ≤ E*Real.exp (q*(|t| + |u|)) := mul_le_mul_of_nonneg_left hsum he
    _ ≤ _ := by
      simp only [E,add_mul,← Real.exp_add]
      refine add_le_add (add_le_add (Real.exp_le_exp.mpr ?_) (Real.exp_le_exp.mpr ?_))
        (Real.exp_le_exp.mpr ?_) <;> dsimp only [q] <;> linarith

theorem joint_poisson_cutoff_compare (l l₁ l₂ t u : ℝ)
    (ht : 0 ≤ t) (hu : 0 ≤ u) (hl : t+u ≤ l/18)
    (hl₁ : t+u ≤ l₁/18) (hl₂ : t+u ≤ l₂/18)
    (N M : ℕ) (g : ℕ → ℕ → ℝ) (hg : ∀ j k, |g j k| ≤ 1) :
    |∑ j ∈ Finset.range N, ∑ k ∈ Finset.range M,
      (t^j/(j.factorial:ℝ))*(u^k/(k.factorial:ℝ))*g j k *
        (resetPoissonCoefficient l (j+k)-
          resetPoissonCoefficient l₁ j*resetPoissonCoefficient l₂ k)| ≤
      Real.exp (-l/12)+Real.exp (-l₁/12)+Real.exp (-l₂/12) := by
  rw [← abs_of_nonneg ht, ← abs_of_nonneg hu] at hl hl₁ hl₂
  exact joint_poisson_cutoff_compare_signed l l₁ l₂ t u hl hl₁ hl₂ N M g hg


end

end WindowMerge
