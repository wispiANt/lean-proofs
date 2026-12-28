module

public import Joined.WindowMerge.PoolHoeffding

@[expose] public section

open scoped BigOperators

namespace WindowMerge

noncomputable section

/-- The uniform reference score has the quadratic exponential bound in
the finite range where every scaled score has magnitude at most one. -/
theorem uniform_linear_score_exp (M k : ℕ) (hM : 0 < M) (hk : k ≤ M)
    (v : Fin M → ℝ) (a d θ : ℝ) (hd : 0 < d)
    (ha : (k : ℝ) = a*d) (hcenter : ∑ i, v i = 0)
    (hnorm : d*∑ i, (v i)^2 = (M : ℝ)-1) (hclip : ∀ i, |θ*v i| ≤ 1) :
    (∑ U ∈ (Finset.univ : Finset (Fin M)).powersetCard k, Real.exp (θ * ∑ i ∈ U, v i)) /
      (((Finset.univ : Finset (Fin M)).powersetCard k).card : ℝ) ≤ Real.exp (a*θ^2) := by
  change Window.expectation (Window.slice M k)
    (fun U => Real.exp (θ * ∑ i ∈ U, v i)) ≤ _
  have hM' : 0 < (M : ℝ) := by exact_mod_cast hM
  have hsum : (∑ i, Real.exp (θ*v i)) ≤ (M : ℝ)+θ^2*∑ i, (v i)^2 := by
    calc
      _ ≤ ∑ i, (1+θ*v i+θ^2*(v i)^2) := by
        refine Finset.sum_le_sum fun i _ => ?_
        have h := (le_abs_self _).trans (Real.abs_exp_sub_one_sub_id_le (hclip i))
        rw [mul_pow] at h
        linarith
      _ = _ := by
        simp [Finset.sum_add_distrib, ← Finset.mul_sum, hcenter]
  have hmean : (∑ i, Real.exp (θ*v i))/(M : ℝ) ≤ 1+θ^2/d := by
    apply (div_le_iff₀ hM').2
    have hbound : (∑ i, (v i)^2) ≤ M/d := (le_div_iff₀ hd).2 (by linarith)
    have h := mul_le_mul_of_nonneg_left hbound (sq_nonneg θ)
    exact hsum.trans (by linear_combination h)
  simp only [Finset.mul_sum]
  refine (pool_sample_exp M k hk (fun i => θ*v i)).trans ?_
  have h0 : 0 ≤ (∑ i, Real.exp (θ*v i))/(M : ℝ) := by positivity
  calc
    _ ≤ (Real.exp (θ^2/d))^k :=
      pow_le_pow_left₀ h0 (hmean.trans (by simpa [add_comm] using Real.add_one_le_exp (θ^2/d))) _
    _ = _ := by
      rw [← Real.exp_nat_mul, ha]
      congr 1
      field_simp

end
end WindowMerge
