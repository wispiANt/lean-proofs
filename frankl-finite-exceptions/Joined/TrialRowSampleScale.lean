module

public import Joined.TrialAffineLossBound
public import Joined.TrialAggregateScale

@[expose] public section

open Finset
open scoped NNReal BigOperators
namespace Window.Pairs
set_option maxHeartbeats 1200000

theorem trial_row_sample_scale {α : Type*} [Fintype α]
    (c : α → ℝ) (hc : ∑ x, c x = 0) (k l : ℕ) (r ε P L S B : ℝ)
    (hr : 3 ≤ r) (hε₁ : ε ≤ 1/2) (hP : 1 ≤ P) (hL : 0 ≤ L)
    (hS : 1 ≤ S) (hSP : S ≤ P) (hB : 0 ≤ B)
    (h : TrialSampling c k l r ε P L S B) :
    let V := trialAffineVar univ k c (1/P)
    0 ≤ V ∧ V ≤ 6*S^2/P^2 ∧ trialSliceVar k c = V * P^2 ∧
    trialAffineLoss univ k c (1/P) ≤ (4*L+B)*6*(S/P^2) := by
  intro V
  obtain ⟨hkl,hD,hcL,hk,hl,hQ,hSD,hinv⟩ := h
  let n := (Fintype.card α : ℝ)
  let Q := ∑ x, c x^2
  have hn : 2 ≤ n := by unfold n; exact_mod_cast hD.trans hkl
  have hn' : 0 < n := by linarith
  have hn₁ : 0 < n-1 := by linarith
  have hr' : 0 < r := by linarith
  have hp : 0 < P := by linarith
  have hk' : (k:ℝ) ≤ n := by unfold n; exact_mod_cast (by omega : k ≤ Fintype.card α)
  have hf : (k:ℝ) / n ≤ 3 / r := by
    have he := mul_le_mul_of_nonneg_right hε₁ (show 0 ≤ n/r by positivity)
    apply (div_le_iff₀ hn').mpr
    unfold n at *
    linarith only [(abs_le.mp hk).2,he,show 0 ≤ (Fintype.card α:ℝ)/r by positivity,
      show 3/r*(Fintype.card α:ℝ) = 3*((Fintype.card α:ℝ)/r) by ring]
  have hq : 0 ≤ Q := by unfold Q; positivity
  have hx : 0 ≤ (k:ℝ)*(n-k)/(n*(n-1))*Q :=
    mul_nonneg (div_nonneg (mul_nonneg (by positivity) (sub_nonneg.mpr hk')) (by positivity)) hq
  have hy : (k:ℝ)*(n-k)/(n*(n-1))*Q ≤ 6*S^2 := by
    have h₂ : (n-k)/(n-1) ≤ 2 := (div_le_iff₀ hn₁).mpr (by linarith [Nat.cast_nonneg (α := ℝ) k])
    calc
      _ = (k:ℝ)/n*((n-k)/(n-1))*Q := by field_simp
      _ ≤ 3/r*2*(r*S^2) := mul_le_mul
        (mul_le_mul hf h₂ (div_nonneg (sub_nonneg.mpr hk') hn₁.le) (by positivity)) hQ hq (by positivity)
      _ = _ := by field_simp; ring
  have he : V = (k:ℝ)*(n-k)/(n*(n-1))*Q/P^2 := by
    simp only [V,trialAffineVar,labelAverage,hc,zero_div,sub_zero,card_univ,mul_pow,← mul_sum,n,Q]
    ring
  have hv := he.le.trans (div_le_div_of_nonneg_right hy (sq_nonneg P))
  refine ⟨he.symm ▸ div_nonneg hx (sq_nonneg P),hv,?_,?_⟩
  · have ht := trialFront_size α (show (0:ℤ) ≤ k by omega) (by omega)
    unfold trialSliceVar
    rw [show (trialFront α k).card = k by omega,he,div_mul_cancel₀ _ (by positivity)]
  · have hu := (trial_affine_loss_bound univ k (by rw [card_univ]; omega)
      (by rw [card_univ]; omega) c L hL (fun x _ => hcL x) (1/P)).2
    have hi : 1/n ≤ B/P := by
      have h₂ : 2 ≤ ((k+l:ℕ):ℝ) := by exact_mod_cast hD
      have h₁ : ((k+l:ℕ):ℝ) ≤ n := by unfold n; exact_mod_cast hkl
      refine (one_div_le_one_div_of_le (by linarith : 0 < ((k+l:ℕ):ℝ)-1)
        (by linarith : ((k+l:ℕ):ℝ)-1 ≤ n)).trans (hinv.trans ?_)
      exact div_le_div_of_nonneg_left hB hp (by nlinarith)
    rw [card_univ,abs_of_pos (by positivity : (0:ℝ) < 1/P)] at hu
    have hle : 4*(1/P)*L + 1/n ≤ (4*L+B)/P := by
      rw [add_div,show 4*(1/P)*L = 4*L/P by ring]
      exact add_le_add le_rfl hi
    refine hu.trans ((mul_le_mul hle hv (he.symm ▸ div_nonneg hx (sq_nonneg P)) (by positivity)).trans ?_)
    rw [show (4*L+B)/P*(6*S^2/P^2) = (4*L+B)*6*(S/P^2)*(S/P) by ring]
    exact mul_le_of_le_one_right (by positivity) ((div_le_one hp).mpr hSP)

end Window.Pairs
