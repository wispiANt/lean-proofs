module

public import Mathlib.Tactic
public import Joined.SampledCentering
public import Joined.SplitVarianceScale

@[expose] public section

open Finset LastTools

namespace Window.Pairs
noncomputable section

/-- Absolute finite L² error of the conditional split variance in
§32.6(1), around the central contrast variance on one free part. -/
theorem conditional_contrast_variance_L2 {α : Type*} [DecidableEq α]
    (M : Finset α) (c : α → ℝ) (hc : ∑ x ∈ M, c x = 0)
    (k l : ℕ) (hkl : k+l ≤ M.card) (hD : 2 ≤ k+l)
    (r ε P L : ℝ) (hr : 3 ≤ r) (hε : 0 ≤ ε) (hε₁ : ε ≤ 1/2)
    (hP : 0 < P) (hL : 0 ≤ L) (hcL : ∀ x ∈ M, |c x| ≤ L)
    (hk : |(k:ℝ)-M.card/r| ≤ ε*(M.card/r))
    (hl : |(l:ℝ)-M.card/r| ≤ ε*(M.card/r)) :
    let D := ((k+l : ℕ) : ℝ)
    let Q := ∑ x ∈ M, c x^2
    let V := (D/M.card)*Q
    let φ := 4*(k:ℝ)*l/(D*(D-1))
    let σ (A : Finset α) := φ*(∑ x ∈ A, (c x-labelAverage A c)^2)/P^2
    smean M (k+l) (fun A => (σ A - (2/r)*Q/P^2)^2) ≤
      8*(4*V*L^2 + 80644*Real.exp 4*(V^2+V*L^2)/D^2)/(P^2)^2 +
        2*(((1/(D-1)+8*ε^2)*V+(2*ε/r)*Q)/P^2)^2 := by
  intro D Q V φ σ
  have hM : 2 ≤ M.card := hD.trans hkl
  have hm : (0:ℝ) < M.card := by exact_mod_cast (show 0 < M.card by omega)
  have hDr : 2 ≤ D := by dsimp [D]; exact_mod_cast hD
  have hr₀ : 0 < r := by linarith
  have hQ : 0 ≤ Q := sum_nonneg fun _ _ => sq_nonneg _
  have hV : 0 ≤ V := by dsimp [V,D,Q]; positivity
  have hD' : ((k:ℝ)+l)=D := by simp [D]
  have hφ : 0 ≤ φ ∧ φ ≤ 2 ∧ |φ-1| ≤ 1/(D-1)+8*ε^2 := by
    simpa only [hD'] using split_variance_prefactor_error r M.card k l ε hr hm hε hε₁ hk hl
      (by rw [hD']; exact hDr)
  have hW :
      smean M (k+l) (fun A => ((∑ x ∈ A, (c x-labelAverage A c)^2)-V)^2) ≤
        4*V*L^2+80644*Real.exp 4*(V^2+V*L^2)/D^2 :=
    centered_sample_square_L2 M (k+l) hkl hM (by omega) c hc L hL hcL
  have hs : |D-(2*M.card)/r| ≤ 2*ε*(M.card/r) := by
    rw [← hD', show (k:ℝ)+l-(2*M.card)/r = (k-M.card/r)+(l-M.card/r) by ring]
    exact (abs_add_le _ _).trans (by linarith only [hk,hl])
  have hs' : |D/M.card-2/r| ≤ 2*ε/r := by
    rw [show D/(M.card:ℝ)-2/r = (D-(2*M.card)/r)/M.card by field_simp]
    rw [abs_div, abs_of_pos hm, div_le_iff₀ hm]
    convert hs using 1
    ring
  let B := (1/(D-1)+8*ε^2)*V+(2*ε/r)*Q
  have hdet : |φ*V-(2/r)*Q| ≤ B := by
    rw [show φ*V-(2/r)*Q = (φ-1)*V+(D/M.card-2/r)*Q by dsimp only [V]; ring]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul (φ-1) V, abs_mul (D/M.card-2/r) Q, abs_of_nonneg hV, abs_of_nonneg hQ]
    exact add_le_add (mul_le_mul_of_nonneg_right hφ.2.2 hV) (mul_le_mul_of_nonneg_right hs' hQ)
  let S (A : Finset α) := ∑ x ∈ A, (c x-labelAverage A c)^2
  have hdecomp (A : Finset α) :
      σ A-(2/r)*Q/P^2 = φ/P^2*(S A-V)+(φ*V-(2/r)*Q)/P^2 := by
    dsimp [σ,S]
    ring
  let det := (φ*V-(2/r)*Q)/P^2
  have hsq : det^2 ≤ (B/P^2)^2 := by
    have h := pow_le_pow_left₀ (abs_nonneg (φ*V-(2/r)*Q)) hdet 2
    rw [sq_abs] at h
    dsimp only [det]
    rw [div_pow, div_pow]
    exact div_le_div_of_nonneg_right h (by positivity)
  have hfac : (φ/P^2)^2 ≤ 4/(P^2)^2 := by
    rw [div_pow]
    exact div_le_div_of_nonneg_right ((pow_le_pow_left₀ hφ.1 hφ.2.1 2).trans_eq (by norm_num)) (by positivity)
  let U := 4*V*L^2+80644*Real.exp 4*(V^2+V*L^2)/D^2
  have hU : 0 ≤ U := by dsimp [U]; positivity
  calc
    _ ≤ smean M (k+l) (fun A => (2*(φ/P^2)^2)*(S A-V)^2 + 2*det^2) := by
      apply smean_mono
      intro A _ _
      rw [hdecomp]
      change (φ/P^2*(S A-V)+det)^2 ≤ _
      nlinarith only [sq_nonneg (φ/P^2*(S A-V)-det)]
    _ = (2*(φ/P^2)^2)*smean M (k+l) (fun A => (S A-V)^2)+2*det^2 := by
      rw [smean_add,smean_mul_left,smean_const hkl]
    _ ≤ (2*(4/(P^2)^2))*U + 2*((B/P^2)^2) := by
      refine add_le_add (mul_le_mul (mul_le_mul_of_nonneg_left hfac (by norm_num)) hW ?_ (by positivity))
        (mul_le_mul_of_nonneg_left hsq (by norm_num))
      exact smean_nonneg fun _ _ _ => sq_nonneg _
    _ = _ := by dsimp only [U,B]; ring

end
end Window.Pairs
