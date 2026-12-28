module

public import Joined.Recover.StarPositive

@[expose] public section

namespace Window.Recover

/-- Budget bound for the common tracking tolerance divided by the number
of selections. The sparse cost is smaller than a constant times b/r. -/
theorem star_sparse_cost {R S B α τ : ℝ} (hR : 0 < R) (hS : R/6 ≤ S-1)
    (hB : 1 ≤ B) (hα : 0 < α) (hτ : 0 < τ) (hbudget : B/R ≤ α*τ^2/60000) :
    3*(2/(S-1)^2/(τ/(B+1))^2) < α*(B/R)/32 := by
  have hs : 0 < S-1 := by linarith
  have hb : 0 < B+1 := by linarith
  have hq : 0 < B/R := by positivity
  calc
    _ = 6*(B+1)^2/(S-1)^2/τ^2 := by field_simp [hs.ne',hb.ne',hτ.ne']; ring
    _ ≤ 6*(2*B)^2/(R/6)^2/τ^2 := by
      gcongr; linarith
    _ = 864*(B/R)^2/τ^2 := by ring
    _ < _ := by
      rw [div_lt_iff₀ (sq_pos_of_pos hτ)]
      have h1 := mul_le_mul_of_nonneg_right hbudget hq.le
      have h2 := mul_pos (mul_pos hα (sq_pos_of_pos hτ)) hq
      nlinarith only [h1,h2]

/-- Uniform mark-tail and mark-count bounds from the small-link constant. -/
theorem star_mark_budgets {P k R M γ κ ε : ℝ} (hk : 0 < k)
    (hκ : 0 < κ) (hγ : 0 < γ) (hε : γ ≤ 2*ε) (hκ1 : ε ≤ κ/4)
    (hκ2 : ε ≤ κ^2/4096) (hκ4 : ε ≤ κ^4/64)
    (hP : 0 ≤ P) (hsize : P ≤ 2*R*k) (hM : R/256 ≤ M) :
    γ ≤ κ/2 ∧ (γ/(κ-γ)^2)^2/2 ≤ γ/4 ∧ γ/(κ-γ)^2*P/k ≤ M := by
  have hκγ : γ ≤ κ/2 := by linarith only [hε,hκ1]
  have hp : 0 < κ-γ := by linarith
  have hA : γ/(κ-γ)^2 ≤ 4*γ/κ^2 := by
    rw [div_le_div_iff₀ (sq_pos_of_pos hp) (sq_pos_of_pos hκ)]
    have hh := pow_le_pow_left₀ (show 0 ≤ κ/2 by positivity) (show κ/2 ≤ κ-γ by linarith) 2
    have := mul_le_mul_of_nonneg_right hh hγ.le
    nlinarith only [this]
  refine ⟨hκγ,?_,?_⟩
  · calc
      _ ≤ (4*γ/κ^2)^2/2 := by gcongr
      _ = 8*γ^2/κ^4 := by ring
      _ ≤ γ/4 := by
        rw [div_le_iff₀ (pow_pos hκ _)]
        nlinarith only [mul_le_mul_of_nonneg_right (show γ ≤ κ^4/32 by linarith only [hε,hκ4]) hγ.le]
  · have hA' : 4*γ/κ^2 ≤ 1/512 := by
      rw [div_le_iff₀ (sq_pos_of_pos hκ)]
      linarith only [hε,hκ2]
    calc
      _ ≤ (1/512)*(2*R*k)/k :=
        div_le_div_of_nonneg_right (mul_le_mul (hA.trans hA') hsize hP (by norm_num)) hk.le
      _ = R/256 := by field_simp [hk.ne']; ring
      _ ≤ _ := hM

end Window.Recover
