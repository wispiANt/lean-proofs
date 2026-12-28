module

public import Joined.PartnerMeanL2
public import Joined.TrialContrastComponent

@[expose] public section

open LastTools
open Finset
open scoped NNReal BigOperators
namespace Window.Pairs
set_option maxHeartbeats 3000000

private theorem uniform_complement_mean {α : Type*} [DecidableEq α]
    (M : Finset α) (b : ℕ) (hb : b ≤ M.card) (F : Finset α → ℝ) :
    smean M b (fun X => F (M \ X)) = smean M (M.card - b) F := by
  apply expect_bij' (fun X _ => M \ X) (fun Y _ => M \ Y)
  · intro X hX
    obtain ⟨hXM, hcard⟩ := mem_powersetCard.mp hX
    exact mem_powersetCard.mpr ⟨sdiff_subset, by rw [card_sdiff_of_subset hXM, hcard]⟩
  · intro Y hY
    obtain ⟨hYM, hcard⟩ := mem_powersetCard.mp hY
    exact mem_powersetCard.mpr ⟨sdiff_subset, by rw [card_sdiff_of_subset hYM, hcard]; omega⟩
  · intro X hX
    exact Finset.sdiff_sdiff_eq_self (mem_powersetCard.mp hX).1
  · intro Y hY
    exact Finset.sdiff_sdiff_eq_self (mem_powersetCard.mp hY).1
  · intro X _
    rfl

noncomputable def trialPartnerBias {α : Type*} [DecidableEq α] (M A : Finset α) (l : ℕ)
    (c : α → ℝ) (r P : ℝ) :=
  (1/P)*l*labelAverage (M \ A) c + (1/(r-1))*((∑ x ∈ A, c x)/P)

theorem trial_partner_component {α : Type*} [DecidableEq α]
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
    let Q := ∑ x ∈ M, c x^2
    let v := ((1-1/(r-1))/r)*Q/P^2
    let e := S/P^2 + ε*S/P
    let J := 72 * (12 * L ^ 2 + 80644 * Real.exp 4 * (9 + 3 * L ^ 2)) + 2 * (3 * B + 14) ^ 2
    smean M k (fun A => (trialPartnerBias M A l c r P)^2) ≤ 24*e^2 ∧
    smean M k (fun A => (trialAffineVar (M \ A) l c (1/P) - v)^2) ≤ J*e^2 ∧
    smean M k (fun A => (trialAffineLoss (M \ A) l c (1/P))^2) ≤
      (4*L+B)^2 * (2*J+8)*e^2 := by
  intro Q v e J
  let D := ((M.card-k : ℕ) : ℝ)
  have hP' : 0 < P := by linarith
  have hr' : 0 < r := by linarith
  have hr₁ : 1 ≤ r-1 := by linarith
  have hm : (0 : ℝ) < M.card := by exact_mod_cast (show 0 < M.card by omega)
  have hD' : 2 ≤ D := by dsimp [D]; exact_mod_cast hD
  have hfraction : (k:ℝ) / M.card ≤ 3 / r := by
    have hεm := mul_le_mul_of_nonneg_right hε₁ (show 0 ≤ (M.card : ℝ) / r by positivity)
    apply (div_le_iff₀ hm).mpr
    linarith only [(abs_le.mp hk).2,hεm,show 0 ≤ (M.card : ℝ) / r by positivity,
      show (3 : ℝ)/r*M.card = 3 * (M.card / r) by ring]
  have hq : 0 ≤ Q := by unfold Q; positivity
  have ha : 1/(r-1) ≤ 1 := div_le_self zero_le_one hr₁
  have ha' : 0 ≤ 1/(r-1) := by
    have : 0 < r-1 := by linarith
    positivity
  have hv₀ : 0 ≤ v := div_nonneg (mul_nonneg
    (div_nonneg (sub_nonneg.mpr ha) hr'.le) hq) (sq_nonneg _)
  have hv : v ≤ 2*S^2/P^2 := by
    unfold v
    apply div_le_div_of_nonneg_right _ (sq_nonneg P)
    exact (mul_le_mul (div_le_div_of_nonneg_right (by linarith : 1-1/(r-1) ≤ 2) hr'.le)
      hQ hq (by positivity)).trans_eq (by field_simp)
  have he : 0 ≤ e := by unfold e; positivity
  have hvar : smean M (M.card-k) (fun A => (trialAffineVar A l c (1/P) - v)^2) ≤ J*e^2 := by
    have h := conditional_partner_variance_uniform M c hc k l hkl hD r ε P L S B hr hε hε₁
      hP hL hcL hk hl hS hSP hB hQ hSD hinv
    refine le_trans (le_of_eq ?_) h
    refine smean_congr fun A _ hA => ?_
    unfold trialAffineVar
    simp only [hA,mul_pow,← mul_sum]
    unfold v Q
    ring
  refine ⟨?_,(uniform_complement_mean M k (by omega)
    (fun A => (trialAffineVar A l c (1/P)-v)^2)).le.trans hvar,?_⟩
  · have h := conditional_partner_mean_L2 M c hc k l (by omega) (by omega) r ε P hr hε hε₁ hk hl
    refine le_trans (le_of_eq ?_) (h.trans ?_)
    · refine smean_congr fun A hsub hA => ?_
      unfold trialPartnerBias labelAverage
      rw [sum_sdiff_eq_sub hsub,hc,card_sdiff_of_subset hsub,hA,Nat.cast_sub (by omega : k ≤ M.card)]
      ring
    · have h₁ : ε*S/P ≤ e := le_add_of_nonneg_left (by positivity)
      have h₂ : 2*ε/(r-1) ≤ 2*ε := div_le_self (by positivity) hr₁
      calc
        _ ≤ (2*ε)^2*(2*((k:ℝ)/M.card))*Q/P^2 := by
          rw [mul_div_assoc (2:ℝ) (k:ℝ)]
          have : 0 < r-1 := by linarith
          exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
            (pow_le_pow_left₀ (by positivity) h₂ 2) (by positivity)) hq) (sq_nonneg _)
        _ = 8*ε^2*((k:ℝ)/M.card*Q)/P^2 := by ring
        _ ≤ 8*ε^2*(3/r*(r*S^2))/P^2 := by gcongr
        _ = 24*(ε*S/P)^2 := by field_simp; ring
        _ ≤ _ := by gcongr
  · refine le_trans (uniform_complement_mean M k (by omega)
      (fun A => (trialAffineLoss A l c (1/P))^2)).le ?_
    have hkl' : M.card-k ≤ M.card := Nat.sub_le _ _
    have hinv' : 1/(D-1) ≤ B/P^2 :=
      (div_le_div_of_nonneg_right (by linarith : 1 ≤ r) (by linarith : 0 ≤ D-1)).trans hinv
    have hv' : v/P ≤ 2*e := by
      calc
        _ ≤ (2*S^2/P^2)/P := div_le_div_of_nonneg_right hv hP'.le
        _ = 2*(S/P^2)*(S/P) := by ring
        _ ≤ 2*(S/P^2) := mul_le_of_le_one_right (by positivity) ((div_le_one hP').mpr hSP)
        _ ≤ _ := mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by positivity)) (by norm_num)
    refine trial_loss_scale _ (powersetCard_nonempty.mpr hkl') _ _ v e (4*L+B) J P
      hv₀ hv' he hP (by unfold J; positivity) ?_ hvar
    intro A hA
    obtain ⟨hsub,hcard⟩ := mem_powersetCard.mp hA
    obtain ⟨hn,hb⟩ := trial_affine_loss_bound A l (by omega) (by omega) c L hL
      (fun x hx => hcL x (hsub hx)) (1/P)
    have hV : 0 ≤ trialAffineVar A l c (1/P) := by
      unfold trialAffineVar
      rw [hcard]
      have hk' : (l:ℝ) ≤ D := by unfold D; exact_mod_cast (by omega : l ≤ M.card-k)
      have hd : 0 < D-1 := by linarith
      exact mul_nonneg (div_nonneg (mul_nonneg (by positivity) (sub_nonneg.mpr hk'))
        (mul_nonneg (by linarith) hd.le)) (by positivity)
    refine ⟨hn,hb.trans (mul_le_mul_of_nonneg_right ?_ hV)⟩
    rw [abs_of_pos (by positivity : (0:ℝ) < 1/P),hcard,add_div]
    have hI : 1/D ≤ B/P := by
      refine (one_div_le_one_div_of_le (by linarith : 0 < D-1) (by linarith : D-1 ≤ D)).trans
        (hinv'.trans ?_)
      exact div_le_div_of_nonneg_left hB hP' (by nlinarith)
    linarith only [hI,show 4*(1/P)*L = 4*L/P by ring]

end Window.Pairs
