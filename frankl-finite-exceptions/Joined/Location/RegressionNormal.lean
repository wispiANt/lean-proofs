module

public import Joined.Location.ConditionalNormal
public import Joined.Location.RegressionStability

@[expose] public section

namespace Location

open Finset LastTools

variable {α : Type*} [DecidableEq α]

private theorem single_link_sum (M : Finset α) (k : ℕ) (hk : k ≤ M.card)
    (i : α) (f : Finset α → ℝ) :
    (∑ J ∈ trip M k, (if J.2.1 = i then (1:ℝ) else 0)*f J.1) =
      ((M.card:ℝ)-k)*∑ X ∈ M.powersetCard k, if i ∈ X then f X else 0 := by
  rw [sum_trip (fun X x _ => (if x = i then (1:ℝ) else 0)*f X),mul_sum]
  refine sum_congr rfl fun X hX => ?_
  obtain ⟨h₁,h₂⟩ := mem_powersetCard.mp hX
  rw [show ((M.card:ℝ)-k) = ((M \ X).card : ℝ) by rw [card_sdiff_of_subset h₁, h₂, Nat.cast_sub hk]]
  simp only [sum_const,nsmul_eq_mul,← mul_sum,ite_mul,one_mul,zero_mul,sum_ite_eq']

private theorem included_label_conditional_bound (M : Finset α) (k : ℕ)
    (hk₀ : 0 < k) (hk : k < M.card) (f : Finset α → ℝ)
    {i : α} (hi : i ∈ M) (ε : ℝ) (hε : 0 ≤ ε)
    (h : ∀ y ∈ M.erase i,
      |smean ((M.erase i).erase y) (k-1) (fun Z => f (insert i Z))| ≤ ε) :
    |smean M k (fun X => if i ∈ X then f X else 0) / ((k : ℝ)/M.card)| ≤ ε := by
  let w (x _ : α) := if x = i then (1:ℝ) else 0
  let N : ℝ := M.card
  let q := (k:ℝ)/N
  have hN : 0 < N := by dsimp only [N]; exact_mod_cast (show 0 < M.card by omega)
  have hK : 0 < (k:ℝ) := by exact_mod_cast hk₀
  have hkN : (k:ℝ) < N := by dsimp only [N]; exact_mod_cast hk
  have hq : 0 < q := div_pos hK hN
  have hC : 0 < (M.card.choose k : ℝ) := by exact_mod_cast Nat.choose_pos hk.le
  have hcond := exchange_conditional_error M k hk₀ (fun X x _ => if x = i then f X else 0) w ε
    (fun x hx y hy => by
      by_cases hxi : x = i
      · subst x
        simpa using h y hy
      · simp only [ite_eq_right hxi]
        rw [smean_const ?_,abs_zero]
        · exact hε
        · apply le_trans (by omega : k-1 ≤ M.card-2)
          rw [exchange_complement_card M hx (mem_of_mem_erase hy) (mem_erase.mp hy).1.symm])

  have hA : (∑ J ∈ trip M k, w J.2.1 J.2.2*(if J.2.1 = i then f J.1 else 0)) =
      ∑ J ∈ trip M k, (if J.2.1 = i then (1:ℝ) else 0)*f J.1 := by
    apply sum_congr rfl
    intro J _
    dsimp [w]
    split_ifs <;> simp
  have hB : (∑ J ∈ trip M k, |w J.2.1 J.2.2|) =
      ∑ J ∈ trip M k, (if J.2.1 = i then (1:ℝ) else 0)*1 := by
    apply sum_congr rfl
    intro J _
    unfold w
    split_ifs <;> simp
  rw [hA,hB,single_link_sum M k hk.le i f,single_link_sum M k hk.le i (fun _ => 1)] at hcond
  have hdiv : |smean M k (fun X => if i ∈ X then f X else 0)| ≤ ε*q := by
    let J := ((M.card:ℝ)-k)
    have hJ : 0 < J := sub_pos.mpr hkN
    rw [abs_mul,abs_of_pos hJ] at hcond
    have h' : |∑ X ∈ M.powersetCard k, if i ∈ X then f X else 0| ≤
        ε * ∑ X ∈ M.powersetCard k, if i ∈ X then 1 else 0 := by
      apply le_of_mul_le_mul_left _ hJ
      linarith only [hcond]
    rw [smean_eq,abs_div,abs_of_pos hC]
    have hq' : (∑ X ∈ M.powersetCard k, if i ∈ X then (1:ℝ) else 0) / (M.card.choose k : ℝ) = q :=
      (smean_eq _ _ _).symm.trans (smean_mem hk.le hi)
    exact (div_le_div_of_nonneg_right h' hC.le).trans_eq (by rw [mul_div_assoc,hq'])
  rw [abs_div,abs_of_pos hq,div_le_iff₀ hq]
  exact hdiv


private theorem threshold_mean_error (M : Finset α) (k : ℕ) (hk : k ≤ M.card)
    (S : Finset α → ℝ) (σ E : ℝ)
    (h : ∀ u, |sprob M k (fun X => S X ≤ u)-Phi (u/σ)| ≤ E) :
    |smean M k (fun X => if 0 ≤ S X then (1:ℝ) else 0)-1/2| ≤ E := by
  classical
  have hF : Continuous (fun u => Phi (u/σ)) := continuous_Phi.comp (continuous_id.div_const σ)
  have hl := slice_strict_cdf_bound M k S _ hF E 0 h
  rw [zero_div,Phi_zero] at hl
  have hEq : smean M k (fun X => if 0 ≤ S X then (1:ℝ) else 0) =
      1-sprob M k (fun X => S X < 0) := by
    unfold sprob
    conv_rhs => lhs; rw [← smean_const hk 1]
    rw [← smean_sub]
    apply smean_congr
    intro X _ _
    dsimp only
    by_cases h : 0 ≤ S X <;> simp [h,lt_of_not_ge,not_lt_of_ge]
  rw [hEq, show 1 - sprob M k (fun X => S X < 0) - 1/2 =
    -(sprob M k (fun X => S X < 0) - 1/2) by ring, abs_neg]
  exact hl

/-- The regression coefficients of a diffuse halfspace are uniformly small,
with an explicit bound via the conditional normal comparison. -/
theorem threshold_regression_max (M : Finset α) (k : ℕ)
    (hk₀ : 2 ≤ k) (hk : k+2 ≤ M.card) (c : α → ℝ)
    (hc : ∑ x ∈ M, c x = 0) (hvar : vfac M k * ∑ x ∈ M, c x^2 = 1)
    (B : ℝ) (hB₀ : 0 ≤ B) (hB₁ : B ≤ 1/8) (hB : ∀ z ∈ M, |c z| ≤ B)
    (i : α) (hi : i ∈ M) :
    |regressionCoeff M k (fun X => if 0 ≤ ∑ x ∈ X, c x then (1:ℝ) else 0) i| ≤
      √(2*Real.pi)*(220*B) := by
  classical
  let S (X : Finset α) := ∑ x ∈ X, c x
  let H (X : Finset α) := if 0 ≤ S X then (1:ℝ) else 0
  let q := (k:ℝ)/M.card
  have hk' : k < M.card := by omega
  have hk₀' : 0 < k := by omega
  have hN : 0 < (M.card:ℝ) := by exact_mod_cast (show 0 < M.card by omega)
  have hq : 0 < q := div_pos (by positivity) hN
  have hc₂ : 0 < ∑ x ∈ M, c x^2 := by
    by_contra! h
    nlinarith only [hvar, mul_nonpos_of_nonneg_of_nonpos (vfac_pos hk₀' hk').le h]
  have hnorm := slice_cdf_natural_variance M k hk₀' hk' c hc hc₂ B 0 hB₀ hB
  dsimp only at hnorm
  rw [hvar, Real.sqrt_one, div_one, abs_zero, add_zero] at hnorm
  have hglobal : |smean M k H-1/2| ≤ 20*B :=
    threshold_mean_error M k hk'.le S 1 _ (fun u => by simpa only [S,add_zero,div_one] using hnorm u)
  have hlocal (y : α) (hy : y ∈ M.erase i) :
      |smean ((M.erase i).erase y) (k-1) (fun Z => H (insert i Z)-1/2)| ≤ 200*B := by
    obtain ⟨σ,_,hCDF⟩ := exchange_conditioned_normal M k hk₀ hk c hc hvar B
      hB₀ hB₁ hB hi (mem_of_mem_erase hy) (mem_erase.mp hy).1.symm
    rw [smean_sub,smean_const (by
      rw [exchange_complement_card M hi (mem_of_mem_erase hy) (mem_erase.mp hy).1.symm]; omega)]
    exact threshold_mean_error _ _
      (by rw [exchange_complement_card M hi (mem_of_mem_erase hy) (mem_erase.mp hy).1.symm]; omega) (fun Z => S (insert i Z)) σ _ hCDF
  have hloc := included_label_conditional_bound M k hk₀' hk' (fun X => H X-1/2)
    hi (200*B) (by positivity) hlocal
  have hEq : smean M k (fun X => if i ∈ X then H X-1/2 else 0) =
      smean M k (fun X => if i ∈ X then H X else 0) - q/2 := by
    have hq' : q = smean M k (fun X => if i ∈ X then (1:ℝ) else 0) :=
      (smean_mem hk'.le hi).symm
    rw [show (q/2) = (1/2)*q by ring, hq', ← smean_mul_left, ← smean_sub]
    apply smean_congr
    intro X _ _
    split_ifs <;> norm_num
  change |smean M k (fun X => if i ∈ X then H X-1/2 else 0)/q| ≤ _ at hloc
  have hqdiv : q/2/q = 1/2 := by field_simp
  rw [hEq, sub_div, hqdiv] at hloc
  change |regressionCoeff M k H i| ≤ _
  unfold regressionCoeff
  change |√(2*Real.pi)*(smean M k (fun X => if i ∈ X then H X else 0)/q-smean M k H)| ≤ _
  rw [abs_mul,abs_of_nonneg (Real.sqrt_nonneg _)]
  apply mul_le_mul_of_nonneg_left _ (Real.sqrt_nonneg _)
  exact (abs_sub_le _ (1/2) _).trans (by rw [abs_sub_comm (1/2 : ℝ)]; linarith only [hloc,hglobal])

end Location
