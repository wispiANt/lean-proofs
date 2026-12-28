module

public import Joined.PartitionLowMoments

@[expose] public section

open Finset LastStretch WindowCompare
open scoped BigOperators

namespace WindowRanks

theorem deletion_expansion {V B : Finset ℕ} {k : ℕ}
    (hk : 0 < k) (hV : 2*k ≤ V.card) (hB : B ⊆ V) (hBc : B.card = k)
    (f : Finset ℕ → ℝ) :
    avg (V \ B) k f = avg V k f -
      ((k : ℝ)/(V.card-k : ℕ))*lin (coef V k f) B + avg (V \ B) k (rest V k f) := by
  have hlt : k < V.card := by omega
  have hc : (V \ B).card = V.card-k := by rw [card_sdiff_of_subset hB,hBc]
  have hc2 : k ≤ (V \ B).card := by rw [hc]; omega
  have hs := lin_univ (coef_sum hk hlt.le f)
  have h1 : lin (coef V k f) (V \ B) = -lin (coef V k f) B := by
    have H := sum_sdiff (f := coef V k f) hB
    unfold lin at *
    linarith only [H,hs]
  have h2 := mean1 (c := coef V k f) hc2
  have h3 : ps (coef V k f) (V \ B) 1 = -lin (coef V k f) B := by
    rw [← h1]
    simp [ps,lin]
  rw [h3,pi1,hc] at h2
  unfold rest
  rw [avg_sub,avg_sub,avg_const hc2,show avg (V \ B) k (fun A => lin (coef V k f) A) =
    avg (V \ B) k (lin (coef V k f)) from rfl,h2]
  ring

theorem deletion_centered_bound {V : Finset ℕ} {k : ℕ} {s : ℝ}
    (hs : 2 ≤ s) (hk : 0 < k) (hV : s*k ≤ (V.card : ℝ)-k-1)
    (f : Finset ℕ → ℝ) (hf : avg V k f = 0) :
    s^2*avg V k (fun B => avg (V \ B) k f ^ 2) ≤ avg V k (fun A => f A ^ 2) := by
  have hk₀ : (0 : ℝ) < k := by exact_mod_cast hk
  have H : (2 : ℝ)*k ≤ s*k := mul_le_mul_of_nonneg_right hs hk₀.le
  have h₂ : k+k ≤ V.card := by exact_mod_cast (show (k : ℝ)+k ≤ V.card by linarith only [H,hV,hk₀])
  have hK : k < V.card := by omega
  have hv := var_disj hk h₂ hK f (null1_of_avg hK.le hf)
  let x := avg V k (fun B => avg (V \ B) k f ^ 2)
  let y := avg V k (fun A => f A ^ 2)
  have hx : 0 ≤ x := avg_nonneg (fun B _ _ => sq_nonneg _)
  change ((V.card : ℝ)-k)*((V.card : ℝ)-k)*x ≤ (k : ℝ)*k*y at hv
  have hF : ((s*(k : ℝ))^2)*x ≤ ((V.card : ℝ)-k)*((V.card : ℝ)-k)*x := by
    rw [← pow_two ((V.card : ℝ)-k)]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity)
      (show s*(k : ℝ) ≤ (V.card : ℝ)-k by linarith only [hV]) 2) hx
  apply le_of_mul_le_mul_left _ (show 0 < (k : ℝ)^2 by positivity)
  change (k : ℝ)^2*(s^2*x) ≤ (k : ℝ)^2*y
  nlinarith only [hF,hv]

theorem deletion_remainder_bound {V : Finset ℕ} {k : ℕ} {s : ℝ}
    (hs : 2 ≤ s) (hk : 0 < k) (hV : s*k ≤ (V.card : ℝ)-k-1)
    (f : Finset ℕ → ℝ) :
    s^4*avg V k (fun B => avg (V \ B) k (rest V k f) ^ 2) ≤ avg V k (fun A => f A ^ 2) := by
  have hk₀ : (0 : ℝ) < k := by exact_mod_cast hk
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have H : (2 : ℝ)*k ≤ s*k := mul_le_mul_of_nonneg_right hs hk₀.le
  have h₂ : k+k ≤ V.card := by exact_mod_cast (show (k : ℝ)+k ≤ V.card by linarith only [H,hV,hk₀])
  have hK : k+1 < V.card := by
    exact_mod_cast (show (k : ℝ)+1 < V.card by linarith only [H,hV,hk₀])
  have hv := var_disj2 hk h₂ hK _ (rest_null hk (by omega) f)
  let x := avg V k (fun B => avg (V \ B) k (rest V k f) ^ 2)
  let y := avg V k (fun A => rest V k f A ^ 2)
  have hx : 0 ≤ x := avg_nonneg (fun B _ _ => sq_nonneg _)
  have hy : 0 ≤ y := avg_nonneg (fun A _ _ => sq_nonneg _)
  let d := (V.card : ℝ)-k-1
  have hD : 0 ≤ d := by
    dsimp [d]
    exact (mul_nonneg (by linarith only [hs]) hk₀.le).trans hV
  have hProd : 0 ≤ ((V.card : ℝ)-k)*d := mul_nonneg (by dsimp [d] at hD; linarith only [hD]) hD
  have hv' : d^4*x ≤ (k : ℝ)^4*y := by
    refine (?_ : d^4*x ≤ ((V.card : ℝ)-k)*d*(((V.card : ℝ)-k)*d)*x).trans (hv.trans ?_)
    · rw [show d^4 = d*d*(d*d) by ring]
      gcongr <;> dsimp [d] <;> linarith only [hD,hProd]
    · change (k : ℝ)*((k : ℝ)-1)*((k : ℝ)*((k : ℝ)-1))*y ≤ _
      rw [show (k : ℝ)^4 = k*k*(k*k) by ring]
      gcongr <;> linarith
  have hm : (s*(k : ℝ))^4*x ≤ d^4*x :=
    mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hV 4) hx
  have hxy : s^4*x ≤ y := by
    apply le_of_mul_le_mul_left _ (show 0 < (k : ℝ)^4 by positivity)
    nlinarith only [hm.trans hv']
  have hpyth := pythagoras hk (show k < V.card by omega) f
  have hlin : 0 ≤ avg V k (fun A => lin (coef V k f) A ^ 2) :=
    avg_nonneg fun _ _ _ => sq_nonneg _
  exact hxy.trans (by change y ≤ _; linarith only [hpyth,hlin,sq_nonneg (avg V k f)])

end WindowRanks
