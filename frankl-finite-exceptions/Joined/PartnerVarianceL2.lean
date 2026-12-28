module

public import Mathlib.Tactic
public import Joined.SampledCentering
public import Joined.SplitParameterErrors

@[expose] public section

open Finset LastTools

namespace Window.Pairs
noncomputable section

/-- Finite absolute squared error for the conditional partner variance on
one free part. A bound on the relative row-size error controls the
difference from the central finite-population coefficient. The conditional
variance prefactor is at most `6/r`. -/
theorem conditional_partner_variance_L2 {α : Type*} [DecidableEq α]
    (M : Finset α) (c : α → ℝ) (hc : ∑ x ∈ M, c x = 0)
    (k l : ℕ) (hkl : k+l ≤ M.card) (hD : 2 ≤ M.card-k)
    (r ε P L : ℝ) (hr : 3 ≤ r) (hε : 0 ≤ ε) (hε₁ : ε ≤ 1/2)
    (hP : 0 < P) (hL : 0 ≤ L) (hcL : ∀ x ∈ M, |c x| ≤ L)
    (hk : |(k:ℝ)-M.card/r| ≤ ε*(M.card/r))
    (hl : |(l:ℝ)-M.card/r| ≤ ε*(M.card/r)) :
    let D := ((M.card-k : ℕ) : ℝ)
    let Q := ∑ x ∈ M, c x^2
    let V := (D/M.card)*Q
    let φ := (l:ℝ)*(D-l)/(D*(D-1))
    let σ (A : Finset α) := φ*(∑ x ∈ A, (c x-labelAverage A c)^2)/P^2
    smean M (M.card-k) (fun A => (σ A - ((1-1/(r-1))/r)*Q/P^2)^2) ≤
      (72/r^2)*(4*V*L^2 + 80644*Real.exp 4*(V^2+V*L^2)/D^2)/(P^2)^2 +
        2*(((3*ε/r + 1/(D-1))*Q)/P^2)^2 := by
  intro D Q V φ σ
  have hM : 2 ≤ M.card := by omega
  have hm : (0:ℝ) < M.card := by exact_mod_cast (show 0 < M.card by omega)
  have hr₀ : 0 < r := by linarith
  have hr₁ : 0 < r-1 := by linarith
  have hDr : 2 ≤ D := by dsimp [D]; exact_mod_cast hD
  have hD₀ : 0 < D := by linarith
  have hD₁ : 0 < D-1 := by linarith
  have hkm : k ≤ M.card := by omega
  have hD' : D = (M.card:ℝ)-k := by exact Nat.cast_sub hkm
  have hlD : (l:ℝ) ≤ D := by dsimp [D]; exact_mod_cast (show l ≤ M.card-k by omega)
  have hl₀ : 0 ≤ (l:ℝ) := Nat.cast_nonneg _
  have hlm : (l:ℝ) ≤ M.card := by exact_mod_cast (show l ≤ M.card by omega)
  have hlDm : 0 ≤ (l:ℝ)/D ∧ (l:ℝ)/D ≤ 1 :=
    ⟨div_nonneg hl₀ hD₀.le, (div_le_one hD₀).mpr hlD⟩
  have hsize (x : ℝ) (hx : |x-M.card/r| ≤ ε*(M.card/r)) : x ≤ (3/2)*(M.card/r) := by
    have hh := (abs_le.mp hx).2
    have he := mul_le_mul_of_nonneg_right hε₁ (div_nonneg hm.le hr₀.le)
    linarith only [hh,he]
  have hmr : (M.card : ℝ)/r ≤ (M.card : ℝ)/3 := by
    apply div_le_div_of_nonneg_left hm.le (by norm_num) hr
  have hmD : (M.card : ℝ) ≤ 2*D := by
    rw [hD']
    linarith only [hsize k hk,hmr]
  have hlD' : (l:ℝ) ≤ (3/r)*D := by
    have hh := mul_le_mul_of_nonneg_left hmD (show 0 ≤ (3/2:ℝ)/r by positivity)
    have he : (3/2)*((M.card:ℝ)/r) = (3/2)/r*(M.card:ℝ) := by ring
    have he₂ : (3/2)/r*(2*D) = (3/r)*D := by ring
    rw [← he,he₂] at hh
    exact (hsize l hl).trans hh
  have hφ : 0 ≤ φ ∧ φ ≤ 6/r := by
    dsimp only [φ]
    refine ⟨div_nonneg (mul_nonneg hl₀ (sub_nonneg.mpr hlD)) (mul_nonneg hD₀.le hD₁.le),?_⟩
    apply (div_le_iff₀ (mul_pos hD₀ hD₁)).mpr
    calc
      (l:ℝ)*(D-l) ≤ (3/r)*D*D := mul_le_mul hlD' (by linarith) (by linarith) (by positivity)
      _ = (3/r)*(D*D) := by ring
      _ ≤ (3/r)*(2*(D*(D-1))) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        nlinarith only [mul_nonneg hD₀.le (sub_nonneg.mpr hDr)]
      _ = _ := by ring
  have hQ : 0 ≤ Q := sum_nonneg fun _ _ => sq_nonneg _
  have hW :
      smean M (M.card-k) (fun A => ((∑ x ∈ A, (c x-labelAverage A c)^2)-V)^2) ≤
        4*V*L^2+80644*Real.exp 4*(V^2+V*L^2)/D^2 :=
    centered_sample_square_L2 M (M.card-k) (by omega) hM (by omega) c hc L hL hcL
  have hfrac₁ : |(l:ℝ)/M.card-1/r| ≤ ε/r := by
    rw [show (l:ℝ)/M.card-1/r = (l-M.card/r)/M.card by field_simp]
    rw [abs_div, abs_of_pos hm, div_le_iff₀ hm]
    convert hl using 1
    ring
  have hfrac₂ : |(l:ℝ)/D-1/(r-1)| ≤ 2*ε/(r-1) := by
    rw [hD']
    exact (split_mean_coefficient_errors r M.card k l ε hr hm hε hε₁ hk hl).2
  let γ := ((1-1/(r-1))/r)
  let A := (l:ℝ)/M.card * (1-l/D)
  have hA : 0 ≤ A ∧ A ≤ 1 := by
    refine ⟨mul_nonneg (by positivity) (by linarith [hlDm.2]), ?_⟩
    exact (mul_le_mul ((div_le_one hm).mpr hlm) (by linarith [hlDm.1])
      (by linarith [hlDm.2]) zero_le_one).trans_eq (one_mul _)
  have hAγ : |A-γ| ≤ 3*ε/r := by
    rw [show A-γ = ((l:ℝ)/M.card-1/r)*(1-l/D)
      + (1/r)*(1/(r-1)-l/D) by dsimp only [A,γ]; ring]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_nonneg (sub_nonneg.mpr hlDm.2),
      abs_of_nonneg (by positivity : 0 ≤ 1/r), abs_sub_comm (1/(r-1))]
    have h₁ := mul_le_mul hfrac₁ (show 1-(l:ℝ)/D ≤ 1 by linarith [hlDm.1])
      (sub_nonneg.mpr hlDm.2) (div_nonneg hε hr₀.le)
    have h₂ := mul_le_mul_of_nonneg_left hfrac₂ (by positivity : 0 ≤ 1/r)
    have he : 2*ε/(r-1) ≤ 2*ε := by
      apply (div_le_iff₀ hr₁).mpr
      nlinarith only [mul_nonneg hε (show 0 ≤ r-2 by linarith)]
    have h₃ := mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ 1/r)
    exact (add_le_add h₁ (h₂.trans h₃)).trans_eq (by ring)
  let B := (3*ε/r + 1/(D-1))*Q
  have hdet : |φ*V-γ*Q| ≤ B := by
    rw [show φ*V-γ*Q = ((A-γ)+A/(D-1))*Q by
      dsimp only [φ,V,A]; field_simp; ring]
    rw [abs_mul, abs_of_nonneg hQ]
    apply mul_le_mul_of_nonneg_right _ hQ
    refine (abs_add_le _ _).trans ?_
    rw [abs_of_nonneg (div_nonneg hA.1 hD₁.le)]
    exact add_le_add hAγ (div_le_div_of_nonneg_right hA.2 hD₁.le)
  let S (A : Finset α) := ∑ x ∈ A, (c x-labelAverage A c)^2
  have hdecomp (A : Finset α) :
      σ A-γ*Q/P^2 = φ/P^2*(S A-V)+(φ*V-γ*Q)/P^2 := by
    dsimp [σ,S]
    ring
  let det := (φ*V-γ*Q)/P^2
  have hsq : det^2 ≤ (B/P^2)^2 := by
    have h := pow_le_pow_left₀ (abs_nonneg (φ*V-γ*Q)) hdet 2
    rw [sq_abs] at h
    dsimp only [det]
    rw [div_pow, div_pow]
    exact div_le_div_of_nonneg_right h (by positivity)
  have hfac : (φ/P^2)^2 ≤ (6/r)^2/(P^2)^2 := by
    rw [div_pow]
    exact div_le_div_of_nonneg_right (pow_le_pow_left₀ hφ.1 hφ.2 2) (by positivity)
  let U := 4*V*L^2+80644*Real.exp 4*(V^2+V*L^2)/D^2
  change smean M (M.card-k) (fun A => (σ A-γ*Q/P^2)^2) ≤ _
  calc
    _ ≤ smean M (M.card-k) (fun A => (2*(φ/P^2)^2)*(S A-V)^2 + 2*det^2) := by
      apply smean_mono
      intro A _ _
      rw [hdecomp]
      change (φ/P^2*(S A-V)+det)^2 ≤ _
      nlinarith only [sq_nonneg (φ/P^2*(S A-V)-det)]
    _ = (2*(φ/P^2)^2)*smean M (M.card-k) (fun A => (S A-V)^2)+2*det^2 := by
      rw [smean_add,smean_mul_left,smean_const (by omega)]
    _ ≤ (2*((6/r)^2/(P^2)^2))*U + 2*((B/P^2)^2) := by
      refine add_le_add (mul_le_mul (mul_le_mul_of_nonneg_left hfac (by norm_num)) hW ?_ (by positivity))
        (mul_le_mul_of_nonneg_left hsq (by norm_num))
      exact smean_nonneg fun _ _ _ => sq_nonneg _
    _ = _ := by dsimp only [U,B]; ring

end
end Window.Pairs
