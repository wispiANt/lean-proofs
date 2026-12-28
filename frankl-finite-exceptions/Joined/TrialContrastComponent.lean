module

public import Joined.SplitMeanL2
public import Joined.TrialAffineLossBound
public import Joined.TrialContrastGaussian
public import Joined.TrialLossScale
public import Joined.UniformVarianceScale

@[expose] public section

open LastTools
open Finset
open scoped NNReal BigOperators
namespace Window.Pairs
set_option maxHeartbeats 3000000

theorem trial_contrast_component {α : Type*} [DecidableEq α]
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
    let v := (2/r)*Q/P^2
    let e := S/P^2 + ε*S/P
    let J := 72 * (12 * L ^ 2 + 80644 * Real.exp 4 * (9 + 3 * L ^ 2)) + 2 * (3 * B + 14) ^ 2
    v ≤ 2*S^2/P^2 ∧
    smean M (k+l) (fun A => (trialContrastBias A k c P)^2) ≤ 24*e^2 ∧
    smean M (k+l) (fun A => (trialAffineVar A k c (2/P) - v)^2) ≤ J*e^2 ∧
    smean M (k+l) (fun A => (trialAffineLoss A k c (2/P))^2) ≤
      (8*L+B)^2 * (2*J+8)*e^2 := by
  intro D Q v e J
  have hP' : 0 < P := by linarith
  have hr' : 0 < r := by linarith
  have hm : (0 : ℝ) < M.card := by exact_mod_cast (show 0 < M.card by omega)
  have hD' : 2 ≤ D := by dsimp [D]; exact_mod_cast hD
  have hfraction : D / M.card ≤ 3 / r := by
    have hrows := add_le_add (abs_le.mp hk).2 (abs_le.mp hl).2
    have hεm := mul_le_mul_of_nonneg_right hε₁ (show 0 ≤ (M.card : ℝ) / r by positivity)
    have hD_eq : D = (k : ℝ) + l := by simp [D]
    apply (div_le_iff₀ hm).mpr
    rw [hD_eq, div_mul_eq_mul_div]
    linarith only [hrows, hεm, show (3 : ℝ) * M.card / r = 3 * (M.card / r) by ring]
  have hq : 0 ≤ Q := by unfold Q; positivity
  have hv : v ≤ 2*S^2/P^2 := by
    unfold v
    exact div_le_div_of_nonneg_right ((mul_le_mul_of_nonneg_left hQ (by positivity :
      (0:ℝ) ≤ 2/r)).trans_eq (by field_simp)) (sq_nonneg P)
  have he : 0 ≤ e := by unfold e; positivity
  have hvar : smean M (k+l) (fun A => (trialAffineVar A k c (2/P) - v)^2) ≤ J*e^2 := by
    have h := conditional_contrast_variance_uniform M c hc k l hkl hD r ε P L S B hr hε hε₁
      hP hL hcL hk hl hS hSP hB hQ hSD hinv
    refine le_trans (le_of_eq ?_) h
    refine smean_congr fun A _ hA => ?_
    unfold trialAffineVar
    simp only [hA,mul_pow,← mul_sum,D,Nat.cast_add,add_sub_cancel_left]
    unfold v Q
    ring
  refine ⟨hv,?_,hvar,?_⟩
  · have h := conditional_contrast_mean_L2 M c hc k l hkl (by omega) r ε P hr hε hε₁ hk hl
    refine le_trans (le_of_eq ?_) (h.trans ?_)
    · refine smean_congr fun A _ hA => ?_
      have hd : 0 < (k:ℝ)+l := by simpa [D] using (show 0 < D by linarith)
      unfold trialContrastBias labelAverage
      rw [hA,Nat.cast_add]
      congr 1
      field_simp
      ring
    · have h₁ : ε*S/P ≤ e := le_add_of_nonneg_left (by positivity)
      calc
        _ = 8*ε^2*(D/M.card*Q)/P^2 := by unfold D Q; ring
        _ ≤ 8*ε^2*(3/r*(r*S^2))/P^2 := by
          gcongr
        _ = 24*(ε*S/P)^2 := by field_simp; ring
        _ ≤ _ := by gcongr
  · have hv' : v/P ≤ 2*e := by
      calc
        _ ≤ (2*S^2/P^2)/P := div_le_div_of_nonneg_right hv hP'.le
        _ = 2*(S/P^2)*(S/P) := by ring
        _ ≤ 2*(S/P^2) := mul_le_of_le_one_right (by positivity) ((div_le_one hP').mpr hSP)
        _ ≤ _ := mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by positivity)) (by norm_num)
    refine trial_loss_scale _ (powersetCard_nonempty.mpr hkl) _ _ v e (8*L+B) J P
      (by unfold v; positivity) hv' he hP (by unfold J; positivity) ?_ hvar
    intro A hA
    obtain ⟨hsub,hcard⟩ := mem_powersetCard.mp hA
    obtain ⟨hn,hb⟩ := trial_affine_loss_bound A k (by omega) (by omega) c L hL
      (fun x hx => hcL x (hsub hx)) (2/P)
    have hV : 0 ≤ trialAffineVar A k c (2/P) := by
      unfold trialAffineVar
      rw [hcard]
      have hk' : (k:ℝ) ≤ D := by simp [D]
      have hd : 0 < D-1 := by linarith
      exact mul_nonneg (div_nonneg (mul_nonneg (by positivity) (sub_nonneg.mpr hk'))
        (mul_nonneg (by linarith) hd.le)) (by positivity)
    refine ⟨hn,hb.trans (mul_le_mul_of_nonneg_right ?_ hV)⟩
    rw [abs_of_pos (by positivity : (0:ℝ) < 2/P),hcard,add_div]
    have hI : 1/D ≤ B/P := by
      refine (one_div_le_one_div_of_le (by linarith : 0 < D-1) (by linarith : D-1 ≤ D)).trans
        (hinv.trans ?_)
      exact div_le_div_of_nonneg_left hB hP' (by nlinarith)
    linarith only [hI,show 4*(2/P)*L = 8*L/P by ring]

end Window.Pairs
