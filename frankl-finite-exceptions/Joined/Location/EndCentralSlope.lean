module

public import Joined.Location.EndProduct

@[expose] public section

namespace Location

open Finset

/-- A single bound applies to both end likelihoods when the two cell
frequencies are small. The second term is the shift of the two denominators. -/
theorem end_likelihood_lower (L B d i k : ℕ) (hB : 0 < B) (hBL : B ≤ L)
    (hi : 2*i ≤ B) (hk : 4*k ≤ B) (hd : 4*d ≤ L) :
    let p := (d:ℝ)/L
    let E := 4*(i:ℝ)*|(k:ℝ)-p*B|/B+8*p*(i:ℝ)^2/B
    1-E ≤ leftEndLikelihood L B d i k ∧ 1-E ≤ rightEndLikelihood L B d i k := by
  intro p E
  let e := 2*|(k:ℝ)-p*B|/B+4*p*i/B
  have hL : 0 < L := hB.trans_le hBL
  have hBr : (0:ℝ) < B := by exact_mod_cast hB
  have hLr : (0:ℝ) < L := by exact_mod_cast hL
  have hp : 0 ≤ p := by dsimp [p]; positivity
  have hpL : p*L = d := by dsimp [p]; field_simp
  have hiR : 2*(i:ℝ) ≤ B := by exact_mod_cast hi
  have hkR : 4*(k:ℝ) ≤ B := by exact_mod_cast hk
  have hdR : 4*(d:ℝ) ≤ L := by exact_mod_cast hd
  have hBLr : (B:ℝ) ≤ L := by exact_mod_cast hBL
  have hE : (i:ℝ)*(2*e) = E := by dsimp [e,E]; ring
  have hbnd (j : ℝ) (hj : |j| ≤ i) :
      0 ≤ (1-(k:ℝ)/(B+j))/(1-(d:ℝ)/(L+j)) ∧
      0 ≤ (1-(d:ℝ)/(L+j))/(1-(k:ℝ)/(B+j)) ∧
      1-2*e ≤ (1-(k:ℝ)/(B+j))/(1-(d:ℝ)/(L+j)) ∧
      1-2*e ≤ (1-(d:ℝ)/(L+j))/(1-(k:ℝ)/(B+j)) := by
    have hj₀ := (abs_le.mp hj).1
    have hb : 0 < (B:ℝ)+j := by linarith
    have hl : 0 < (L:ℝ)+j := by linarith
    have hk' : (k:ℝ)/(B+j) ≤ 1/2 := (div_le_iff₀ hb).2 (by linarith)
    have hd' : (d:ℝ)/(L+j) ≤ 1/2 := (div_le_iff₀ hl).2 (by linarith)
    have h := end_factor_frequency_error (B:ℝ) L k p i j hBr hBLr hp (by positivity)
      (by linarith) hj
    rw [hpL] at h
    have he := end_factor_ratio_error _ _ e hk' hd' h
    exact ⟨div_nonneg (by linarith) (by linarith),div_nonneg (by linarith) (by linarith),
      by linarith [(abs_le.mp he.1).1],by linarith [(abs_le.mp he.2).1]⟩
  have he : 0 ≤ 2*e := by dsimp [e]; positivity
  constructor
  · rw [left_end_product L B d i k (by omega) (by omega)]
    have hj (j : ℕ) (h : j ∈ range i) : |-(j:ℝ)| ≤ i := by
      rw [abs_neg,abs_of_nonneg (by positivity : 0 ≤ (j:ℝ))]
      exact_mod_cast (mem_range.mp h).le
    have h := product_lower_of_factor_errors (range i)
      (fun j : ℕ => (1-(k:ℝ)/(B+ -(j:ℝ)))/(1-(d:ℝ)/(L+ -(j:ℝ))))
      (fun _ => 2*e) (fun j h => (hbnd (-(j:ℝ)) (hj j h)).1)
      (fun j h => ⟨he,(hbnd (-(j:ℝ)) (hj j h)).2.2.1⟩)
    simpa only [sum_const,card_range,nsmul_eq_mul,hE,sub_eq_add_neg] using h
  · rw [right_end_product L B d i k (by omega) (by omega)]
    have hj (j : ℕ) (h : j ∈ range i) : |(i:ℝ)-j| ≤ i := by
      have : (j:ℝ) ≤ i := by exact_mod_cast (mem_range.mp h).le
      rw [abs_of_nonneg (sub_nonneg.mpr this)]
      linarith [Nat.cast_nonneg (α:=ℝ) j]
    have h := product_lower_of_factor_errors (range i)
      (fun j : ℕ => (1-(d:ℝ)/(L+((i:ℝ)-j)))/(1-(k:ℝ)/(B+((i:ℝ)-j))))
      (fun _ => 2*e) (fun j h => (hbnd ((i:ℝ)-j) (hj j h)).2.1)
      (fun j h => ⟨he,(hbnd ((i:ℝ)-j) (hj j h)).2.2.2⟩)
    simpa only [sum_const,card_range,nsmul_eq_mul,hE,add_sub_assoc] using h

/-- A likelihood bounded below by one half gives the required central
slope of order i/B. -/
theorem end_likelihood_central_slope (L B d i k : ℕ) (hB : 0 < B)
    (hBL : B ≤ L) (hi : 2*i ≤ B) (hk : k < B-i) (hk₄ : 4*k ≤ B) (hd : 4*d ≤ L)
    (hE : let p := (d:ℝ)/L
      4*(i:ℝ)*|(k:ℝ)-p*B|/B+8*p*(i:ℝ)^2/B ≤ 1/2) :
    (i:ℝ)/(2*B) ≤ leftEndLikelihood L B d i k-leftEndLikelihood L B d i (k+1) ∧
    (i:ℝ)/(2*B) ≤ rightEndLikelihood L B d i (k+1)-rightEndLikelihood L B d i k := by
  have hk' : k < B := by omega
  have hBr : (0:ℝ) < B := by exact_mod_cast hB
  have hBk : 0 < (B:ℝ)-k := sub_pos.mpr (by exact_mod_cast hk')
  have hsmall : (i:ℝ)/B ≤ (i:ℝ)/(B-k) :=
    div_le_div_of_nonneg_left (by positivity) hBk (sub_le_self _ (by positivity))
  have hR := end_likelihood_lower L B d i k hB hBL hi hk₄ hd
  dsimp at hR hE
  have hp : (0:ℝ) ≤ (i:ℝ)/(B-k) := div_nonneg (by positivity) hBk.le
  rw [left_end_likelihood_step L B d i k hk,right_end_likelihood_step L B d i k hk']
  constructor <;> first
    | nlinarith only [mul_le_mul_of_nonneg_left (show (1:ℝ)/2 ≤ leftEndLikelihood L B d i k by linarith [hR.1]) hp, hsmall,
          show (i:ℝ)/(2*B) = ((i:ℝ)/B)/2 by ring]
    | nlinarith only [mul_le_mul_of_nonneg_left (show (1:ℝ)/2 ≤ rightEndLikelihood L B d i k by linarith [hR.2]) hp, hsmall,
          show (i:ℝ)/(2*B) = ((i:ℝ)/B)/2 by ring]

end Location
