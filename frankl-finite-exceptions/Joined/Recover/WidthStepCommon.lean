module

public import Joined.Recover.HitCounts
public import Joined.Recover.WidthSampleGeometry

@[expose] public section

namespace Window.Recover

/-- Both one-hit probabilities are positive for two adjacent positive
pure atoms, and their quotient is the pure-atom quotient. -/
theorem width_positive_hits (a : Parameters) {j : ℕ} (hr : 0 < a.r)
    (hj : j < a.d) (hw : width a (j+1) ≤ a.n)
    (h₁ : 0 < pureAtom a j) (h₂ : 0 < pureAtom a (j+1)) :
    let p₁ := oneHit (width a (j+1)) (j+1) a.r
    let p₂ := oneHit (a.n-width a j) (a.d-j) a.r
    0 < p₁ ∧ 0 < p₂ ∧ pureAtom a (j+1)/pureAtom a j=p₂/p₁ := by
  dsimp only
  have he := avoidance_ratio a j hr hj hw h₁ h₂
  have hh : 0 < oneHit (a.n-width a j) (a.d-j) a.r /
      oneHit (width a (j+1)) (j+1) a.r := he ▸ div_pos h₂ h₁
  have hp : ∀ N L, 0 ≤ oneHit N L a.r := by intro N L; unfold oneHit; split_ifs <;> positivity
  rcases (div_pos_iff.mp hh) with ⟨hp₂,hp₁⟩ | ⟨hneg,_⟩
  · exact ⟨hp₁,hp₂,he⟩
  · exact False.elim ((not_lt_of_ge (hp _ _)) hneg)

theorem width_from_left_hits {x y p₁ p₂ q : ℝ}
    (hx : 0 < x) (hp₁ : 0 < p₁) (hp₂ : 0 < p₂) (he : y/x=p₂/p₁)
    (h : p₁ ≤ q*p₂) : x ≤ q*y := by
  have he' := (div_eq_div_iff hx.ne' hp₁.ne').mp he
  apply (mul_le_mul_iff_of_pos_right hp₂).mp
  have hh := mul_le_mul_of_nonneg_left h (show 0 ≤ y by
    have hq : 0 ≤ y/x := he ▸ (div_pos hp₂ hp₁).le
    simpa using (le_div_iff₀ hx).mp hq)
  nlinarith only [he',hh]

theorem width_from_right_hits {x y p₁ p₂ q : ℝ}
    (hx : 0 < x) (hp₁ : 0 < p₁) (he : y/x=p₂/p₁)
    (h : p₂ ≤ q*p₁) : y ≤ q*x := by
  rw [← div_le_iff₀ hx,he,div_le_iff₀ hp₁]
  exact h

/-- A single log-ratio error bound from separate one-hit errors. -/
theorem width_ratio_error {p₁ p₂ g₁ g₂ e₁ e₂ : ℝ}
    (hp₁ : 0 < p₁) (hp₂ : 0 < p₂)
    (h₁ : |Real.log p₁-g₁| ≤ e₁) (h₂ : |Real.log p₂-g₂| ≤ e₂) :
    |Real.log (p₂/p₁)-(g₂-g₁)| ≤ e₁+e₂ := by
  rw [Real.log_div hp₂.ne' hp₁.ne',
    show Real.log p₂-Real.log p₁-(g₂-g₁) = (Real.log p₂-g₂)-(Real.log p₁-g₁) by ring]
  exact (abs_sub _ _).trans (by linarith only [h₁,h₂])

end Window.Recover
