module

public import Mathlib.Tactic
public import Joined.SplitParameterErrors

@[expose] public section

namespace Window.Pairs
noncomputable section

/-- The contrast branch in §32.6(1) has a finite population factor
that is close to one. The size imbalance enters quadratically. -/
theorem split_variance_prefactor_error (r m k l ε : ℝ)
    (hr : 3 ≤ r) (hm : 0 < m) (hε : 0 ≤ ε) (hε₁ : ε ≤ 1/2)
    (hk : |k-m/r| ≤ ε*(m/r)) (hl : |l-m/r| ≤ ε*(m/r))
    (hD : 2 ≤ k+l) :
    let D := k+l
    let q := 4*k*l/(D*(D-1))
    0 ≤ q ∧ q ≤ 2 ∧ |q-1| ≤ 1/(D-1) + 8*ε^2 := by
  intro D q
  have hr' : 0 < r := by linarith
  have ha : 0 < m/r := div_pos hm hr'
  have hhalf := mul_le_mul_of_nonneg_right hε₁ ha.le
  have hkn : 0 ≤ k := by linarith only [(abs_le.mp hk).1,hhalf,ha]
  have hln : 0 ≤ l := by linarith only [(abs_le.mp hl).1,hhalf,ha]
  have hDp : 0 < D := by dsimp [D]; linarith
  have hDm : 0 < D-1 := by dsimp [D]; linarith
  let γ := (k-l)/D
  have hγ : |γ| ≤ 2*ε := (split_mean_coefficient_errors r m k l ε hr hm hε hε₁ hk hl).1
  have hγ₂ : γ^2 ≤ (2*ε)^2 := by
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hγ 2
  have hdR : D/(D-1) ≤ 2 := by
    apply (div_le_iff₀ hDm).mpr
    dsimp [D]
    linarith
  have hq :
      q = (D/(D-1))*(1-γ^2) := by
    dsimp only [q,γ]
    field_simp [ne_of_gt hDp, ne_of_gt hDm]
    dsimp [D]
    ring
  have hq' := hq
  have hq0 : 0 ≤ q := by dsimp only [q]; positivity
  refine ⟨hq0, ?_, ?_⟩
  · rw [hq']
    exact (mul_le_of_le_one_right (by positivity) (by linarith [sq_nonneg γ])).trans hdR
  · have he : q-1 = 1/(D-1) - (D/(D-1))*γ^2 := by
      rw [hq']
      field_simp [ne_of_gt hDm]
      ring
    rw [he]
    calc
      _ ≤ |1/(D-1)| + |(D/(D-1))*γ^2| := abs_sub _ _
      _ = 1/(D-1)+(D/(D-1))*γ^2 := by rw [abs_of_nonneg (by positivity : 0 ≤ 1/(D-1)),
        abs_of_nonneg (by positivity : 0 ≤ (D/(D-1))*γ^2)]
      _ ≤ 1/(D-1)+2*(2*ε)^2 :=
        add_le_add le_rfl (mul_le_mul hdR hγ₂ (sq_nonneg γ) (by norm_num))
      _ = _ := by ring

end
end Window.Pairs
