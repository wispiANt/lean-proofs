module
public import OneSymbol.Outputs

@[expose] public noncomputable section
namespace OneSymbol
open Finset SpreadLemma
variable {n m : ℕ} {α : Type} [Fintype α]

theorem residual_source {w : α → ℝ} {C : α → Sites n} {I X : Sites n}
    (hx : residual w C I X ≠ 0) : ∃ a, w a ≠ 0 ∧ I ⊆ C a ∧ C a \ I = X := by
  by_contra! h
  apply hx
  unfold residual
  rw [sum_eq_zero,zero_div]
  intro a _
  split
  next ha =>
    by_contra hn
    exact h a hn ha.1 ha.2
  next => rfl

theorem prob_source {w : Sites n → ℝ} (hw : IsProbW w) : ∃ X, w X ≠ 0 := by
  by_contra! h
  have := hw.2
  simp [h] at this

/-- A lower bound on the probability of each small class label under
an auxiliary Bernoulli law. -/
theorem small_weight (S : Sites n) (hs : S.card ≤ m) :
    (1/((n:ℝ)+1))^(m+1) ≤ biasedW (1/((n:ℝ)+1)) S := by
  let q := 1/((n:ℝ)+1)
  have hq : 0 < q := by unfold q; positivity
  have hq1 : q ≤ 1 := by unfold q; rw [div_le_iff₀ (by positivity)]; linarith
  have hq2 : q ≤ (1-q)^n := by
    have h := one_add_mul_le_pow (show -2 ≤ -q by linarith) n
    rw [← sub_eq_add_neg] at h
    refine le_trans ?_ h
    unfold q
    field_simp
    linarith
  rw [pow_succ]
  exact mul_le_mul (pow_le_pow_of_le_one hq.le hq1 hs)
    (hq2.trans (pow_le_pow_of_le_one (by linarith) (by linarith) (Nat.sub_le n S.card)))
    hq.le (pow_nonneg hq.le _)

theorem large_class (w : Sites n → ℝ) (hw : IsProbW w) (J : Sites n → Sites n)
    (hJ : ∀ X, w X ≠ 0 → (J X).card ≤ m) :
    ∃ H, (1/((n:ℝ)+1))^(m+1) ≤ ∑ X, if J X = H then w X else 0 := by
  let q := 1/((n:ℝ)+1)
  let a := fun H => ∑ X, if J X = H then w X else 0
  obtain ⟨H,_,hmax⟩ := exists_max_image univ a ⟨∅,mem_univ _⟩
  have hq : 0 < q := by unfold q; positivity
  have hq1 : q ≤ 1 := by unfold q; rw [div_le_iff₀ (by positivity)]; linarith
  refine ⟨H,?_⟩
  calc
    _ = ∑ X, q^(m+1) * w X := by rw [← mul_sum, hw.2, mul_one]
    _ ≤ ∑ X, biasedW q (J X) * w X := by
      refine sum_le_sum fun X _ => ?_
      by_cases hx : w X = 0
      · simp [hx]
      exact mul_le_mul_of_nonneg_right (small_weight _ (hJ X hx)) (hw.1 X)
    _ = avg q a := by
      unfold avg a
      simp_rw [mul_sum]
      rw [sum_comm (s := univ) (t := univ) (f := fun H X =>
        biasedW q H * (if J X = H then w X else 0))]
      simp [mul_ite]
    _ ≤ avg q (fun _ : Sites n => a H) := avg_mono hq.le hq1 fun X => hmax X (mem_univ _)
    _ = _ := avg_const _ _

theorem spread_all {R : ℝ} {w : Sites n → ℝ} (hw : IsProbW w) (h : IsSpreadW R w)
    (I : Sites n) : (∑ X, if I ⊆ X then w X else 0) * R^I.card ≤ 1 := by
  rcases I.eq_empty_or_nonempty with rfl | hn
  · simp [hw.2]
  exact h I hn

end OneSymbol
