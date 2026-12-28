module

public import Joined.ContrastVarianceL2
public import Joined.PartnerVarianceL2

@[expose] public section

open Finset LastTools

namespace Window.Pairs

noncomputable section

private theorem centered_noise_scale (V D R S L : ℝ)
    (hV : 0 ≤ V) (hVr : V ≤ 3 * R * S ^ 2) (hS : 1 ≤ S)
    (hSD : S ≤ D) (hR : 1 ≤ R) :
    (4 * V * L ^ 2 + 80644 * Real.exp 4 * (V ^ 2 + V * L ^ 2) / D ^ 2) / R ^ 2 ≤
      (12 * L ^ 2 + 80644 * Real.exp 4 * (9 + 3 * L ^ 2)) * S ^ 2 := by
  have hRp : 0 < R := by linarith
  have hDp : 0 < D := by linarith
  have hSqR : R ≤ R ^ 2 := by nlinarith only [mul_nonneg hRp.le (sub_nonneg.mpr hR)]
  have hSqD : S ^ 2 ≤ D ^ 2 := pow_le_pow_left₀ (by linarith) hSD 2
  have hV1 : 4 * V * L ^ 2 ≤ (12 * L ^ 2 * S ^ 2) * R ^ 2 := calc
    _ ≤ 4 * (3 * R * S ^ 2) * L ^ 2 := by gcongr
    _ = (12 * L ^ 2 * S ^ 2) * R := by ring
    _ ≤ _ := by gcongr
  have hV2 : V ^ 2 + V * L ^ 2 ≤ ((9 + 3 * L ^ 2) * S ^ 2 * R ^ 2) * D ^ 2 := by
    calc
      _ ≤ (3 * R * S ^ 2) ^ 2 + (3 * R * S ^ 2) * L ^ 2 :=
        add_le_add (pow_le_pow_left₀ hV hVr 2) (mul_le_mul_of_nonneg_right hVr (sq_nonneg _))
      _ ≤ 9 * R ^ 2 * S ^ 2 * D ^ 2 + 3 * R ^ 2 * S ^ 2 * L ^ 2 * D ^ 2 := by
        apply add_le_add
        · rw [show (3 * R * S ^ 2) ^ 2 = (9 * R ^ 2 * S ^ 2) * S ^ 2 by ring]
          exact mul_le_mul_of_nonneg_left hSqD (by positivity)
        · calc
            _ = (3 * S ^ 2 * L ^ 2) * R := by ring
            _ ≤ (3 * S ^ 2 * L ^ 2) * (R ^ 2 * D ^ 2) := by
              apply mul_le_mul_of_nonneg_left _ (by positivity)
              exact hSqR.trans (le_mul_of_one_le_right (sq_nonneg R)
                (by nlinarith only [hSqD, hS, sq_nonneg (S - 1)]))
            _ = _ := by ring
      _ = _ := by ring
  have hV2' := (div_le_iff₀ (sq_pos_of_pos hDp)).mpr hV2
  apply (div_le_iff₀ (sq_pos_of_pos hRp)).mpr
  have h2 := mul_le_mul_of_nonneg_left hV2' (show 0 ≤ 80644 * Real.exp 4 by positivity)
  rw [← mul_div_assoc] at h2
  nlinarith only [hV1, h2]

private theorem variance_drift_scale (P S ε B : ℝ)
    (hP : 1 ≤ P) (hS : 1 ≤ S) (hSP : S ≤ P) (hε : 0 ≤ ε) (hB : 0 ≤ B) :
    (3 * B / P ^ 2 + 14 * ε) * S ^ 2 / P ^ 2 ≤
      (3 * B + 14) * (S / P ^ 2 + ε * S / P) := by
  have hP' : 0 < P := by linarith
  have hS' : 0 < S := by linarith
  have hP2 : P ≤ P ^ 2 := by nlinarith only [mul_nonneg hP'.le (sub_nonneg.mpr hP)]
  have hSP2 : S / P ^ 2 ≤ 1 :=
    (div_le_one (sq_pos_of_pos hP')).mpr (hSP.trans hP2)
  have hSP1 : S / P ≤ 1 := (div_le_one hP').mpr hSP
  have hfirst : (S / P ^ 2) ^ 2 ≤ S / P ^ 2 := by
    have h := mul_nonneg (show 0 ≤ S / P ^ 2 by positivity) (sub_nonneg.mpr hSP2)
    nlinarith only [h]
  have hsecond : (S / P) ^ 2 ≤ S / P := by
    have h := mul_nonneg (show 0 ≤ S / P by positivity) (sub_nonneg.mpr hSP1)
    nlinarith only [h]
  calc
    _ = 3 * B * (S / P ^ 2) ^ 2 + 14 * ε * (S / P) ^ 2 := by ring
    _ ≤ 3 * B * (S / P ^ 2) + 14 * ε * (S / P) := by gcongr
    _ ≤ 3 * B * (S / P ^ 2) + 14 * ε * (S / P) +
        (14 * (S / P ^ 2) + (3 * B) * (ε * S / P)) :=
      le_add_of_nonneg_right (by positivity)
    _ = _ := by ring

set_option maxHeartbeats 500000 in
private theorem uniform_absolute_variance_error (x noise drift S P ε B L : ℝ)
    (hP : 1 ≤ P) (hS : 1 ≤ S) (hε : 0 ≤ ε)
    (hnoise : noise ≤ (12 * L ^ 2 + 80644 * Real.exp 4 * (9 + 3 * L ^ 2)) * S ^ 2)
    (hdrift : 0 ≤ drift ∧ drift ≤ (3 * B + 14) * (S / P ^ 2 + ε * S / P))
    (hx : x ≤ 72 * noise / (P ^ 2) ^ 2 + 2 * drift ^ 2) :
    x ≤ (72 * (12 * L ^ 2 + 80644 * Real.exp 4 * (9 + 3 * L ^ 2)) +
      2 * (3 * B + 14) ^ 2) * (S / P ^ 2 + ε * S / P) ^ 2 := by
  have hP' : 0 < P := by linarith
  have hS' : 0 < S := by linarith
  let C := 12 * L ^ 2 + 80644 * Real.exp 4 * (9 + 3 * L ^ 2)
  let E := S / P ^ 2 + ε * S / P
  have hC : 0 ≤ 72 * C := by dsimp [C]; positivity
  have hE : S / P ^ 2 ≤ E := le_add_of_nonneg_right (by positivity)
  have hS2 : (S / P ^ 2) ^ 2 ≤ E ^ 2 := pow_le_pow_left₀ (by positivity) hE 2
  calc
    x ≤ 72 * noise / (P ^ 2) ^ 2 + 2 * drift ^ 2 := hx
    _ ≤ 72 * (C * S ^ 2) / (P ^ 2) ^ 2 + 2 * ((3 * B + 14) * E) ^ 2 :=
      add_le_add
        (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hnoise (by norm_num)) (by positivity))
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hdrift.1 hdrift.2 2) (by norm_num))
    _ = 72 * C * (S / P ^ 2) ^ 2 + (2 * (3 * B + 14) ^ 2) * E ^ 2 := by ring
    _ ≤ 72 * C * E ^ 2 + (2 * (3 * B + 14) ^ 2) * E ^ 2 :=
      add_le_add (mul_le_mul_of_nonneg_left hS2 hC) le_rfl
    _ = _ := by ring

set_option maxHeartbeats 500000 in
/-- Uniform absolute variance scale in §32.6(1) for the conditional contrast
on one free part. B controls the reciprocal sample-size bound. -/
theorem conditional_contrast_variance_uniform {α : Type*} [DecidableEq α]
    (M : Finset α) (c : α → ℝ) (hc : ∑ x ∈ M, c x = 0)
    (k l : ℕ) (hkl : k+l ≤ M.card) (hD : 2 ≤ k+l)
    (r ε P L S B : ℝ) (hr : 3 ≤ r) (hε : 0 ≤ ε) (hε₁ : ε ≤ 1/2)
    (hP : 1 ≤ P) (hL : 0 ≤ L) (hcL : ∀ x ∈ M, |c x| ≤ L)
    (hk : |(k:ℝ)-M.card/r| ≤ ε*(M.card/r))
    (hl : |(l:ℝ)-M.card/r| ≤ ε*(M.card/r))
    (hS : 1 ≤ S) (hSP : S ≤ P) (hB : 0 ≤ B)
    (hQ : (∑ x ∈ M, c x ^ 2) ≤ r * S ^ 2)
    (hSD : S ≤ ((k+l : ℕ) : ℝ))
    (hinv : 1 / (((k+l : ℕ) : ℝ)-1) ≤ B / P ^ 2) :
    let D := ((k+l : ℕ) : ℝ)
    let Q := ∑ x ∈ M, c x^2
    let φ := 4*(k:ℝ)*l/(D*(D-1))
    let σ (A : Finset α) := φ*(∑ x ∈ A, (c x-labelAverage A c)^2)/P^2
    smean M (k+l) (fun A => (σ A - (2/r)*Q/P^2)^2) ≤
      (72 * (12 * L ^ 2 + 80644 * Real.exp 4 * (9 + 3 * L ^ 2)) +
        2 * (3 * B + 14) ^ 2) * (S / P ^ 2 + ε * S / P) ^ 2 := by
  intro D Q φ σ
  have hP' : 0 < P := by linarith
  have hr' : 0 < r := by linarith
  have hm : (0 : ℝ) < M.card := by exact_mod_cast (show 0 < M.card by omega)
  have hD' : 2 ≤ D := by dsimp [D]; exact_mod_cast hD
  let V := D / M.card * Q
  let N := 4 * V * L ^ 2 + 80644 * Real.exp 4 * (V ^ 2 + V * L ^ 2) / D ^ 2
  let E := ((1 / (D - 1) + 8 * ε ^ 2) * V + (2 * ε / r) * Q) / P ^ 2
  have hV : 0 ≤ V := by dsimp [V, Q, D]; positivity
  have hfraction : D / M.card ≤ 3 / r := by
    have hrows := add_le_add (abs_le.mp hk).2 (abs_le.mp hl).2
    have hεm := mul_le_mul_of_nonneg_right hε₁ (show 0 ≤ (M.card : ℝ) / r by positivity)
    have hD_eq : D = (k : ℝ) + l := by simp [D]
    apply (div_le_iff₀ hm).mpr
    rw [hD_eq, div_mul_eq_mul_div]
    linarith only [hrows, hεm, show (3 : ℝ) * M.card / r = 3 * (M.card / r) by ring]
  have hVmax : V ≤ 3 * S ^ 2 := by
    have hq0 : 0 ≤ Q := by dsimp [Q]; positivity
    calc
      V ≤ (3 / r) * (r * S ^ 2) :=
        mul_le_mul hfraction hQ hq0 (by positivity)
      _ = _ := by field_simp
  have hN : 0 ≤ N := by dsimp [N]; positivity
  have hnoise : N ≤ (12 * L ^ 2 + 80644 * Real.exp 4 * (9 + 3 * L ^ 2)) * S ^ 2 := by
    simpa only [one_pow, div_one] using
      centered_noise_scale V D 1 S L hV (by simpa using hVmax) hS hSD le_rfl
  have hE : 0 ≤ E ∧ E ≤ (3 * B + 14) * (S / P ^ 2 + ε * S / P) := by
    have hD₁ : 0 < D - 1 := by linarith
    refine ⟨by dsimp [E]; positivity, ?_⟩
    refine le_trans ?_ (variance_drift_scale P S ε B hP hS hSP hε hB)
    dsimp only [E]
    apply div_le_div_of_nonneg_right _ (sq_nonneg P)
    have hεsq : 8 * ε ^ 2 ≤ 4 * ε := by
      nlinarith only [mul_nonneg hε (sub_nonneg.mpr hε₁)]
    calc
      _ ≤ (B / P ^ 2 + 4 * ε) * (3 * S ^ 2) + (2 * ε / r) * (r * S ^ 2) :=
        add_le_add (mul_le_mul (add_le_add hinv hεsq) hVmax hV (by positivity))
          (mul_le_mul_of_nonneg_left hQ (by positivity))
      _ = _ := by field_simp; ring
  apply uniform_absolute_variance_error _ N E S P ε B L hP hS hε hnoise hE
  have h := conditional_contrast_variance_L2 M c hc k l hkl hD r ε P L hr hε hε₁ hP' hL hcL hk hl
  change smean M (k+l) (fun A => (σ A - (2/r)*Q/P^2)^2) ≤
    8 * N / (P ^ 2) ^ 2 + 2 * E ^ 2 at h
  have hn : 8 * N ≤ 72 * N := by linarith only [hN]
  exact h.trans (add_le_add (div_le_div_of_nonneg_right hn (sq_nonneg (P ^ 2))) le_rfl)

set_option maxHeartbeats 500000 in
/-- Uniform absolute variance scale in §32.6(1) for the conditional
partner law. The reciprocal complement-size estimate is on the scale
1/(r P²), and the fluctuation retains the factor 1/r². -/
theorem conditional_partner_variance_uniform {α : Type*} [DecidableEq α]
    (M : Finset α) (c : α → ℝ) (hc : ∑ x ∈ M, c x = 0)
    (k l : ℕ) (hkl : k+l ≤ M.card) (hD : 2 ≤ M.card-k)
    (r ε P L S B : ℝ) (hr : 3 ≤ r) (hε : 0 ≤ ε) (hε₁ : ε ≤ 1/2)
    (hP : 1 ≤ P) (hL : 0 ≤ L) (hcL : ∀ x ∈ M, |c x| ≤ L)
    (hk : |(k:ℝ)-M.card/r| ≤ ε*(M.card/r))
    (hl : |(l:ℝ)-M.card/r| ≤ ε*(M.card/r))
    (hS : 1 ≤ S) (hSP : S ≤ P) (hB : 0 ≤ B)
    (hQ : (∑ x ∈ M, c x ^ 2) ≤ r * S ^ 2)
    (hSD : S ≤ ((M.card-k : ℕ) : ℝ))
    (hinv : r / (((M.card-k : ℕ) : ℝ)-1) ≤ B / P ^ 2) :
    let D := ((M.card-k : ℕ) : ℝ)
    let Q := ∑ x ∈ M, c x^2
    let φ := (l:ℝ)*(D-l)/(D*(D-1))
    let σ (A : Finset α) := φ*(∑ x ∈ A, (c x-labelAverage A c)^2)/P^2
    smean M (M.card-k) (fun A => (σ A - ((1-1/(r-1))/r)*Q/P^2)^2) ≤
      (72 * (12 * L ^ 2 + 80644 * Real.exp 4 * (9 + 3 * L ^ 2)) +
        2 * (3 * B + 14) ^ 2) * (S / P ^ 2 + ε * S / P) ^ 2 := by
  intro D Q φ σ
  have hP' : 0 < P := by linarith
  have hr' : 0 < r := by linarith
  have hm : (0 : ℝ) < M.card := by exact_mod_cast (show 0 < M.card by omega)
  have hD' : 2 ≤ D := by dsimp [D]; exact_mod_cast hD
  have hD₁ : 0 < D - 1 := by linarith
  let V := D / M.card * Q
  let N := (4 * V * L ^ 2 + 80644 * Real.exp 4 * (V ^ 2 + V * L ^ 2) / D ^ 2) / r ^ 2
  let E := ((3 * ε / r + 1 / (D - 1)) * Q) / P ^ 2
  have hV : 0 ≤ V := by dsimp [V, Q, D]; positivity
  have hVmax : V ≤ 3 * r * S ^ 2 := by
    have hDr : D ≤ (M.card : ℝ) := by dsimp [D]; exact_mod_cast (Nat.sub_le M.card k)
    calc
      V ≤ 1 * (r * S ^ 2) :=
        mul_le_mul ((div_le_one hm).mpr hDr) hQ (by dsimp [Q]; positivity) zero_le_one
      _ ≤ _ := by nlinarith only [show 0 ≤ r * S ^ 2 by positivity]
  have hnoise := centered_noise_scale V D r S L hV hVmax hS hSD (by linarith)
  have hE : 0 ≤ E ∧ E ≤ (3 * B + 14) * (S / P ^ 2 + ε * S / P) := by
    refine ⟨by dsimp [E]; positivity, ?_⟩
    refine le_trans ?_ (variance_drift_scale P S ε B hP hS hSP hε hB)
    dsimp only [E]
    apply div_le_div_of_nonneg_right _ (sq_nonneg P)
    calc
      _ ≤ (3 * ε / r + 1 / (D - 1)) * (r * S ^ 2) :=
        mul_le_mul_of_nonneg_left hQ (by positivity)
      _ = (3 * ε + r / (D - 1)) * S ^ 2 := by field_simp
      _ ≤ (3 * B / P ^ 2 + 14 * ε) * S ^ 2 := by
        have ht : 0 ≤ B / P ^ 2 := by positivity
        have hi : r / (D - 1) ≤ B / P ^ 2 := hinv
        have hmid := add_le_add (le_refl (3 * ε)) hi
        refine mul_le_mul_of_nonneg_right (hmid.trans ?_) (sq_nonneg _)
        rw [show 3 * B / P ^ 2 = 3 * (B / P ^ 2) by ring]
        linarith only [hε, ht]
  apply uniform_absolute_variance_error _ N E S P ε B L hP hS hε hnoise hE
  have h := conditional_partner_variance_L2 M c hc k l hkl hD r ε P L hr hε hε₁ hP' hL hcL hk hl
  dsimp only at h
  convert h using 2
  dsimp only [N, E, σ, φ, Q, D, V]
  ring

end
end Window.Pairs
