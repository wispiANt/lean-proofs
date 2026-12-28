module

public import Joined.RoundingSecondMoment

@[expose] public section

open Filter Finset
open scoped Topology

namespace WindowRanks

open Classical in
/-- The moment hypothesis used in §24.5 implies tightness on the
normalized finite laws. -/
theorem rounding_normalized_moment_tight {Ω : ℕ → Type*} [∀ i, Fintype (Ω i)]
    (w X : (i : ℕ) → Ω i → ℝ) (p C : ℝ) (hp : 0 < p) (hC : 0 ≤ C)
    (hw : ∀ i x, 0 ≤ w i x)
    (hMom : ∀ᶠ i in atTop, ∑ x, w i x*|X i x|^p ≤ C) :
    ∀ δ : ℝ, 0 < δ → ∃ A : ℝ, 0 < A ∧
      ∀ᶠ i in atTop, (∑ x, if A < |X i x| then w i x else 0) ≤ δ := by
  classical
  intro δ hδ
  let T := 1+C/δ
  let A := T^(1/p)
  have hT : 0 < T := by positivity
  have hA : 0 < A := Real.rpow_pos_of_pos hT _
  have hAP : A^p = T := by
    dsimp only [A]
    rw [← Real.rpow_mul hT.le,one_div_mul_cancel hp.ne',Real.rpow_one]
  refine ⟨A,hA,?_⟩
  filter_upwards [hMom] with i hm
  have hInd (x : Ω i) :
      (if A < |X i x| then w i x else 0)*T ≤ w i x*|X i x|^p := by
    split_ifs with h
    · rw [← hAP]
      exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hA.le h.le hp.le) (hw i x)
    · rw [zero_mul]
      exact mul_nonneg (hw i x) (Real.rpow_nonneg (abs_nonneg _) _)
  have hTail : (∑ x, if A < |X i x| then w i x else 0)*T ≤ C := by
    rw [sum_mul]
    exact (sum_le_sum fun x _ => hInd x).trans hm
  refine ((le_div_iff₀ hT).mpr hTail).trans ((div_le_iff₀ hT).mpr ?_)
  dsimp only [T]
  rw [mul_add,mul_one,mul_div_cancel₀ _ hδ.ne']
  linarith

open Classical in
/-- The normalized central field is L²-close to the linear
projection once its discrepancy from the cutoff tends to zero in
probability, the field and cutoff have higher moments, and the
cutoff already has the asserted L² approximation. -/
theorem rounding_field_projection_limit {Ω : ℕ → Type*} [∀ i, Fintype (Ω i)]
    (w F T Z : (i : ℕ) → Ω i → ℝ) (p C : ℝ) (hp : 2 < p) (hC : 0 ≤ C)
    (hw : ∀ i x, 0 ≤ w i x) (hw₁ : ∀ i, ∑ x, w i x = 1)
    (hClose : ∀ δ : ℝ, 0 < δ → Tendsto
      (fun i => ∑ x, if δ < |F i x-T i x| then w i x else 0) atTop (𝓝 0))
    (hMom : ∀ᶠ i in atTop, (∑ x, w i x*|F i x|^p)+(∑ x, w i x*|T i x|^p) ≤ C)
    (hApprox : Tendsto (fun i => ∑ x, w i x*(T i x-Z i x)^2) atTop (𝓝 0)) :
    Tendsto (fun i => ∑ x, w i x*(F i x-Z i x)^2) atTop (𝓝 0) := by
  have hPower (x y : ℝ) : |x-y|^p ≤ (2 : ℝ)^p*(|x|^p+|y|^p) := by
    have h₁ : |x-y| ≤ 2*max |x| |y| := by
      linarith only [abs_sub x y,le_max_left |x| |y|,le_max_right |x| |y|]
    refine (Real.rpow_le_rpow (abs_nonneg _) h₁ (by linarith)).trans ?_
    rw [Real.mul_rpow (by norm_num) ((abs_nonneg x).trans (le_max_left _ _))]
    apply mul_le_mul_of_nonneg_left _ (Real.rpow_nonneg (by norm_num) _)
    rcases le_total |x| |y| with H | H
    · rw [max_eq_right H]
      exact le_add_of_nonneg_left (Real.rpow_nonneg (abs_nonneg _) _)
    · rw [max_eq_left H]
      exact le_add_of_nonneg_right (Real.rpow_nonneg (abs_nonneg _) _)
  have hBound : ∀ᶠ i in atTop, ∑ x, w i x*|F i x-T i x|^p ≤ (2 : ℝ)^p*C := by
    filter_upwards [hMom] with i h
    calc
      _ ≤ ∑ x, w i x*((2 : ℝ)^p*(|F i x|^p+|T i x|^p)) :=
        sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (hPower (F i x) (T i x)) (hw i x)
      _ = (2 : ℝ)^p*((∑ x, w i x*|F i x|^p)+(∑ x, w i x*|T i x|^p)) := by
        rw [← sum_add_distrib,mul_sum]
        exact sum_congr rfl fun x _ => by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left h (by positivity)
  have hFT := second_moment_limit_of_probability_and_power w (fun i x => F i x-T i x) p
    ((2 : ℝ)^p*C) hp (by positivity) hw hw₁ hClose hBound
  have hBound' (i : ℕ) : (∑ x, w i x*(F i x-Z i x)^2) ≤
      2*(∑ x, w i x*(F i x-T i x)^2)+2*(∑ x, w i x*(T i x-Z i x)^2) := by
    rw [mul_sum,mul_sum,← sum_add_distrib]
    exact sum_le_sum fun x _ => by
      have h := mul_nonneg (hw i x) (sq_nonneg (F i x-2*T i x+Z i x))
      nlinarith only [h]
  have hTwo : Tendsto (fun _ : ℕ => (2 : ℝ)) atTop (𝓝 2) := tendsto_const_nhds
  have hAll : Tendsto (fun i => 2*(∑ x, w i x*(F i x-T i x)^2)+
      2*(∑ x, w i x*(T i x-Z i x)^2)) atTop (𝓝 0) := by
    simpa only [mul_zero,add_zero] using (hTwo.mul hFT).add (hTwo.mul hApprox)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hAll
    (fun i => sum_nonneg fun x _ => mul_nonneg (hw i x) (sq_nonneg _)) hBound'

end WindowRanks
