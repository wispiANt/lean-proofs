module

public import Joined.SampledCentering
public import Joined.TrialAffineLossBound
public import Joined.TrialLossScale
public import Joined.TripleSamplingNoise

@[expose] public section

open LastTools
open Finset
open scoped NNReal BigOperators
namespace Window.Pairs
set_option maxHeartbeats 1200000

theorem triple_affine_scale {α : Type*} [DecidableEq α]
    (M : Finset α) (c : α → ℝ) (hc : ∑ x ∈ M, c x = 0)
    (D k : ℕ) (hk : k ≤ D) (hD : 2 ≤ D) (hd : D ≤ M.card)
    (a P L B : ℝ) (ha : |a| ≤ 2) (hP : 1 ≤ P) (hPD : P ≤ D)
    (hL : 0 ≤ L) (hcL : ∀ x ∈ M, |c x| ≤ L) :
    let V := (D:ℝ)/M.card * ∑ x ∈ M, c x^2
    let φ := k*((D:ℝ)-k)/(D*((D:ℝ)-1))*a^2
    let v := φ*V/P^2
    let J := 32*B*L^2 + 80644*Real.exp 4*(B^2+8*B*L^2)
    v ≤ B →
    0 ≤ v ∧ 0 ≤ φ ∧ φ ≤ 8 ∧
    LastTools.smean M D (fun A => (trialAffineVar A k c (a/P) - v)^2) ≤ J/P^2 ∧
    LastTools.smean M D (fun A => (trialAffineLoss A k c (a/P))^2) ≤
      (8*L+1)^2*(2*J+8)*((1+B)/P)^2 := by
  intro V φ v J hv
  have hp : 0 < P := by linarith
  have hd' : (2:ℝ) ≤ D := by exact_mod_cast hD
  have hk' : (k:ℝ) ≤ D := by exact_mod_cast hk
  have hk₀ : 0 ≤ (D:ℝ)-k := by linarith
  have hd₀ : 0 < (D:ℝ)-1 := by linarith
  have hd₁ : 0 < (D:ℝ) := by linarith
  have hφ : 0 ≤ φ := by unfold φ; positivity
  have hV : 0 ≤ V := by unfold V; positivity
  have hv₀ : 0 ≤ v := by unfold v; positivity
  have hB := hv₀.trans hv
  have hφ₁ : φ ≤ 8 := by
    have h₁ : (k:ℝ)*(D-k)/(D*((D:ℝ)-1)) ≤ 2 := by
      rw [div_le_iff₀ (by positivity)]
      nlinarith [sq_nonneg ((D:ℝ)-k),mul_nonneg (Nat.cast_nonneg (α := ℝ) k) hk₀]
    have h₂ := pow_le_pow_left₀ (abs_nonneg a) ha 2
    rw [sq_abs] at h₂
    unfold φ
    exact (mul_le_mul h₁ h₂ (sq_nonneg _) (by norm_num)).trans (by norm_num)
  have he (A : Finset α) (hA : A.card = D) :
      trialAffineVar A k c (a/P) = φ/P^2 * ∑ x ∈ A, (c x - labelAverage A c)^2 := by
    unfold trialAffineVar φ
    simp only [hA,mul_pow,← mul_sum]
    ring
  have hvar : smean M D (fun A => (trialAffineVar A k c (a/P)-v)^2) ≤ J/P^2 := by
    have hn := centered_sample_square_L2 M D hd (by omega) (by omega) c hc L hL hcL
    refine le_trans ?_ (triple_sampling_noise D P L φ V B hP hPD hφ hφ₁ hV hv)
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hn (sq_nonneg (φ/P^2)))
    rw [← smean_mul_left]
    refine le_of_eq (smean_congr fun A _ hA => ?_)
    rw [he A hA]
    unfold v V
    ring
  refine ⟨hv₀,hφ,hφ₁,hvar,?_⟩
  have hJ : 0 ≤ J := by unfold J; positivity
  refine trial_loss_scale _ (powersetCard_nonempty.mpr hd) (fun A => trialAffineVar A k c (a/P)) (fun A => trialAffineLoss A k c (a/P)) v ((1+B)/P) (8*L+1) J P
    hv₀ (by rw [← mul_div_assoc]; gcongr; linarith) (by positivity) hP hJ ?_ ?_
  · intro A hA
    obtain ⟨hsub,hcard⟩ := mem_powersetCard.mp hA
    obtain ⟨hn,hb⟩ := trial_affine_loss_bound A k (by omega) (by omega) c L hL
      (fun x hx => hcL x (hsub hx)) (a/P)
    refine ⟨hn,hb.trans (mul_le_mul_of_nonneg_right ?_ (by rw [he A hcard]; positivity))⟩
    rw [abs_div,abs_of_pos hp,hcard,add_div]
    have h₁ : 1/(D:ℝ) ≤ 1/P := one_div_le_one_div_of_le hp hPD
    refine add_le_add ?_ h₁
    calc
      _ ≤ 4*(2/P)*L := by gcongr
      _ = _ := by ring
  · refine hvar.trans ?_
    rw [div_pow,← mul_div_assoc]
    have hz : 1 ≤ (1+B)^2 := by nlinarith
    exact div_le_div_of_nonneg_right ((le_mul_of_one_le_right hJ hz).trans (by gcongr)) (by positivity)

end Window.Pairs
