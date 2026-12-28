module

public import Joined.Long.PartBounds

@[expose] public section

/-! The conditional mean, variance and Gaussian error of one part, in terms of the score and
the centered square sum of the observed labels. -/

open Finset Window
open scoped BigOperators

namespace WindowLong

/-- Mean square of the coefficients. -/
noncomputable def meanSquare {n : ℕ} (c : Fin n → ℝ) : ℝ := (∑ x, (c x)^2) / n

/-- The square sum of the observed labels about its mean. -/
noncomputable def squareDev {n : ℕ} (c : Fin n → ℝ) (V : Row n) : ℝ :=
  score (fun x => (c x)^2 - meanSquare c) V

section
variable {n K k p L : ℕ} {V : Row n} {c : Fin n → ℝ} {P C : ℝ}

theorem compl_card_real (h : PartRoom n K k p L) (hV : V.card = p) :
    ((Vᶜ).card : ℝ) = n - p := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  rw [card_compl, Fintype.card_fin, hV, Nat.cast_sub (by omega)]

theorem compl_mean (h : PartRoom n K k p L) (hV : V.card = p) (hc : ∑ x, c x = 0) :
    popMean Vᶜ (fun x => c x / P) = -(score c V / P) / (n - p) := by
  have h1 := sum_add_sum_compl V c
  unfold popMean score
  rw [compl_card_real h hV, ← sum_div, show ∑ x ∈ Vᶜ, c x = -∑ x ∈ V, c x by linarith]
  ring

theorem part_mean (h : PartRoom n K k p L) (hV : V.card = p) (hc : ∑ x, c x = 0) :
    |k * popMean Vᶜ (fun x => c x / P) + K / ((n:ℝ) - K) * (score c V / P)| ≤
      L / K * |score c V / P| := by
  rw [compl_mean h hV hc, show (k:ℝ) * (-(score c V / P) / (n - p)) +
    K / ((n:ℝ) - K) * (score c V / P) =
    -((k / ((n:ℝ) - p) - K / ((n:ℝ) - K)) * (score c V / P)) by ring, abs_neg, abs_mul]
  exact mul_le_mul_of_nonneg_right (fraction_error h) (abs_nonneg _)

theorem compl_square (h : PartRoom n K k p L) (hV : V.card = p) (hc : ∑ x, c x = 0) :
    popSquare Vᶜ (fun x => c x / P) =
      (meanSquare c * (n - p) - squareDev c V - (score c V)^2 / (n - p)) / P^2 := by
  obtain ⟨g1, g2, g3, g4, g5⟩ := h.real
  have hd : (0:ℝ) < n - p := by linarith [(abs_le.mp g5).2]
  have hn : (0:ℝ) < n := by linarith
  have hcard := compl_card_real h hV
  have h1 := sum_add_sum_compl V fun x => (c x)^2
  have h2 := sum_add_sum_compl V c
  have h3 : squareDev c V = ∑ x ∈ V, (c x)^2 - p * meanSquare c := by
    unfold squareDev score; rw [sum_sub_distrib, sum_const, hV, nsmul_eq_mul]
  have h4 : ∑ x, (c x)^2 = n * meanSquare c := by unfold meanSquare; field_simp
  unfold popSquare
  rw [compl_mean h hV hc]
  set μ := -(score c V / P) / ((n:ℝ) - p) with hμ
  have e : ∑ x ∈ Vᶜ, (c x / P - μ)^2 =
      (∑ x ∈ Vᶜ, (c x)^2) / P^2 - 2 * μ * ((∑ x ∈ Vᶜ, c x) / P) + (n - p) * μ^2 := by
    rw [← hcard, ← nsmul_eq_mul, ← sum_const, sum_div, sum_div, mul_sum, ← sum_sub_distrib,
      ← sum_add_distrib]
    exact sum_congr rfl fun x _ => by ring
  rw [e, show ∑ x ∈ Vᶜ, c x = -score c V by unfold score; linarith,
    show ∑ x ∈ Vᶜ, (c x)^2 = n * meanSquare c - ∑ x ∈ V, (c x)^2 by linarith, h3, hμ]
  rcases eq_or_ne P 0 with rfl | hP
  · simp
  field_simp
  ring

theorem sample_factor_bounds (h : PartRoom n K k p L) :
    0 ≤ (k:ℝ) * ((n:ℝ) - p - k) / (((n:ℝ) - p) * ((n:ℝ) - p - 1)) ∧
    (k:ℝ) * ((n:ℝ) - p - k) / (((n:ℝ) - p) * ((n:ℝ) - p - 1)) ≤ k / ((n:ℝ) - p) ∧
    (k:ℝ) / ((n:ℝ) - p) ≤ 2 * K / n ∧ 2 * (K:ℝ) / n ≤ 1 := by
  obtain ⟨g1, g2, g3, g4, g5⟩ := h.real
  obtain ⟨a1, a2⟩ := abs_le.mp g4
  obtain ⟨a3, a4⟩ := abs_le.mp g5
  have d0 : (0:ℝ) < n - p := by linarith
  have d1 : (0:ℝ) < n - p - 1 := by linarith
  have hk : (1:ℝ) ≤ k := by linarith
  refine ⟨div_nonneg (mul_nonneg (by linarith) (by linarith)) (mul_pos d0 d1).le, ?_, ?_, ?_⟩
  · rw [div_le_div_iff₀ (mul_pos d0 d1) d0]
    have : (k:ℝ) * (n - p - k) ≤ k * (n - p - 1) := mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    nlinarith only [mul_le_mul_of_nonneg_right this d0.le]
  · rw [div_le_div_iff₀ d0 (by linarith)]
    have h1 : (k:ℝ) * n ≤ 5 / 4 * K * n := mul_le_mul_of_nonneg_right (by linarith) (by linarith)
    have h2 : (5:ℝ) / 8 * n ≤ n - p := by linarith
    nlinarith only [h1, mul_le_mul_of_nonneg_left h2 (show (0:ℝ) ≤ 2 * K by linarith)]
  · rw [div_le_one (by linarith)]; linarith

theorem mean_square_nonneg : 0 ≤ meanSquare c :=
  div_nonneg (sum_nonneg fun _ _ => sq_nonneg _) (Nat.cast_nonneg _)

theorem part_variance (h : PartRoom n K k p L) (hV : V.card = p) (hc : ∑ x, c x = 0) :
    |sampleFactor (Vᶜ).card k * popSquare Vᶜ (fun x => c x / P) -
        centralFactor n K * meanSquare c / P^2| ≤
      (3 * (L + 1) * meanSquare c + |squareDev c V| + (score c V)^2 / K) / P^2 := by
  obtain ⟨g1, g2, g3, g4, g5⟩ := h.real
  have d0 : (4:ℝ) * K ≤ n - p := by linarith [(abs_le.mp g5).2]
  obtain ⟨b0, b1, b2, b3⟩ := sample_factor_bounds h
  unfold sampleFactor
  rw [compl_card_real h hV, compl_square h hV hc]
  set F := (k:ℝ) * ((n:ℝ) - p - k) / (((n:ℝ) - p) * ((n:ℝ) - p - 1)) with hF
  have e : F * (n - p) = (k:ℝ) * ((n:ℝ) - p - k) / ((n:ℝ) - p - 1) := by
    rw [hF]
    have : (n:ℝ) - p ≠ 0 := by linarith
    field_simp
  rw [show F * ((meanSquare c * (n - p) - squareDev c V - (score c V)^2 / (n - p)) / P^2) -
    centralFactor n K * meanSquare c / P^2 =
    ((F * (n - p) - centralFactor n K) * meanSquare c -
      F * (squareDev c V + (score c V)^2 / (n - p))) / P^2 by ring, e, abs_div,
    abs_of_nonneg (sq_nonneg P)]
  refine div_le_div_of_nonneg_right ?_ (sq_nonneg P)
  refine (abs_sub _ _).trans ?_
  rw [abs_mul, abs_mul, abs_of_nonneg (mean_square_nonneg (c := c)), abs_of_nonneg b0, add_assoc]
  have h1 := mul_le_mul_of_nonneg_right (factor_error h) (mean_square_nonneg (c := c))
  have h2 : (score c V)^2 / (n - p) ≤ (score c V)^2 / K :=
    div_le_div_of_nonneg_left (sq_nonneg _) (by linarith) (by linarith)
  have h3 : |squareDev c V + (score c V)^2 / (n - p)| ≤ |squareDev c V| + (score c V)^2 / K := by
    refine (abs_add_le _ _).trans (add_le_add le_rfl ?_)
    rwa [abs_of_nonneg (div_nonneg (sq_nonneg _) (by linarith))]
  exact add_le_add h1 ((mul_le_of_le_one_left (abs_nonneg _) (by linarith)).trans h3)

theorem part_error (h : PartRoom n K k p L) (hV : V.card = p) (hc : ∑ x, c x = 0) (hP : 0 < P)
    (hC : ∀ x, |c x| ≤ C) :
    partError Vᶜ k (fun x => c x / P) ≤ 4 * C * K * meanSquare c / P^3 + meanSquare c / P^2 := by
  obtain ⟨g1, g2, g3, g4, g5⟩ := h.real
  have hn : (0:ℝ) < n := by linarith
  have d0 : (4:ℝ) * K ≤ n - p := by linarith [(abs_le.mp g5).2]
  obtain ⟨b0, b1, b2, b3⟩ := sample_factor_bounds h
  have hcard := compl_card_real h hV
  have hM : (Vᶜ).Nonempty := card_pos.mp (by
    have : (0:ℝ) < (Vᶜ).card := by rw [hcard]; linarith
    exact_mod_cast this)
  have hθ := mean_square_nonneg (c := c)
  have hμ : |popMean Vᶜ fun x => c x / P| ≤ C / P := by
    unfold popMean
    rw [abs_div, Nat.abs_cast, div_le_iff₀ (by exact_mod_cast card_pos.mpr hM)]
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_card_nsmul _ _ (C / P) fun x _ => ?_).trans_eq
      (by rw [nsmul_eq_mul, mul_comm]))
    rw [abs_div, abs_of_pos hP]; exact div_le_div_of_nonneg_right (hC x) hP.le
  have hsq : popSquare Vᶜ (fun x => c x / P) ≤ n * meanSquare c / P^2 := by
    have h1 := sum_add_sum_compl V fun x => (c x)^2
    have h2 : ∑ x, (c x)^2 = n * meanSquare c := by unfold meanSquare; field_simp
    have h3 : 0 ≤ ∑ x ∈ V, (c x)^2 := sum_nonneg fun _ _ => sq_nonneg _
    rw [compl_square h hV hc]
    refine div_le_div_of_nonneg_right ?_ (sq_nonneg P)
    have h4 : squareDev c V = ∑ x ∈ V, (c x)^2 - p * meanSquare c := by
      unfold squareDev score; rw [sum_sub_distrib, sum_const, hV, nsmul_eq_mul]
    have h5 : 0 ≤ (score c V)^2 / ((n:ℝ) - p) := div_nonneg (sq_nonneg _) (by linarith)
    rw [h4]; linarith
  have hsq0 : 0 ≤ popSquare Vᶜ (fun x => c x / P) := sum_nonneg fun _ _ => sq_nonneg _
  have hcube : ∑ x ∈ Vᶜ, |c x / P - popMean Vᶜ fun x => c x / P|^3 ≤
      2 * C / P * popSquare Vᶜ (fun x => c x / P) := by
    unfold popSquare
    rw [mul_sum]
    refine sum_le_sum fun x _ => ?_
    rw [pow_succ, sq_abs, mul_comm]
    refine mul_le_mul_of_nonneg_right ((abs_sub _ _).trans ?_) (sq_nonneg _)
    have : |c x / P| ≤ C / P := by
      rw [abs_div, abs_of_pos hP]; exact div_le_div_of_nonneg_right (hC x) hP.le
    calc _ ≤ C / P + C / P := add_le_add this hμ
      _ = _ := by ring
  have hC0 : 0 ≤ C := by
    obtain ⟨x, _⟩ := hM
    exact (abs_nonneg _).trans (hC x)
  have hX : 2 * (K:ℝ) / n * (n * meanSquare c / P^2) = 2 * K * meanSquare c / P^2 := by field_simp
  have hY0 : 0 ≤ n * meanSquare c / P^2 := by positivity
  unfold partError
  refine add_le_add ?_ ?_
  · have h1 : (((min k ((Vᶜ).card - k) : ℕ) : ℝ) / (Vᶜ).card) ≤ 2 * K / n := by
      rw [hcard]
      refine le_trans (div_le_div_of_nonneg_right ?_ (by linarith)) b2
      exact_mod_cast min_le_left _ _
    calc _ ≤ 2 * K / n * (2 * C / P * (n * meanSquare c / P^2)) :=
          mul_le_mul h1 (hcube.trans (mul_le_mul_of_nonneg_left hsq (by positivity)))
            (sum_nonneg fun _ _ => by positivity) (by positivity)
      _ = 2 * C / P * (2 * (K:ℝ) / n * (n * meanSquare c / P^2)) := by ring
      _ = _ := by rw [hX]; field_simp; ring
  · unfold sampleFactor
    rw [hcard]
    calc _ ≤ 2 * K / n * (n * meanSquare c / P^2) / ((n:ℝ) - p) :=
          div_le_div_of_nonneg_right (mul_le_mul (b1.trans b2) hsq hsq0 (by positivity)) (by linarith)
      _ = 2 * K * meanSquare c / P^2 / ((n:ℝ) - p) := by rw [hX]
      _ ≤ meanSquare c / P^2 := by
        rw [div_le_iff₀ (by linarith), mul_div_assoc, mul_comm]
        exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)

end
end WindowLong
