module

public import FixedProof.Corner.CubeShare
public import FixedProof.Critical.Path

@[expose] public section

/-! The scalar step of Theorem 8 for a bias `Q ∈ [1/r, 1/2]` with `r Q - 1 ≤ (t - 3 r)/(M + 1)`: if the radii
`z i ≥ 0` have sum at most `M - t + d` and `F_{M+1}(w i) = (1-Q) F_M(z i) + Q F_M(z i - d)`, then
`∑ w i ≤ M + 1 - t`. The path in `d` is that of `Critical.Path`. -/
open Set Finset Critical
namespace Corner.Cube
noncomputable section

/-- The derivative of a row is at most its share at `(z + 2)/(M + 1)`. -/
theorem slope_le {q M z τ : ℝ} (hq : 0 < q) (hq1 : q < 1) (h0 : 0 ≤ τ) (h1 : τ ≤ 1) (hz : 0 ≤ z) (hz1 : -1 < z-τ)
    (hzM : z + 1 < M) :
    q*rate q M (z-τ) / ((1-q)*rate q M z + q*rate q M (z-τ)) ≤ share ((1-q)/q) τ ((z+2)/(M+1)) := by
  have hp : 0 < 1-q := by linarith
  have hN : 0 < z+2 := by linarith
  have hS : 0 < M+1 := by linarith
  have hB : 0 < M-z-1 := by linarith
  have R := ratio_bound hq hq1 h0 h1 hz hz1 (show z+1-τ < M by linarith)
  have r1 := rate_pos hq hq1 (show -1 < z by linarith) (show z < M by linarith)
  have r2 := rate_pos hq hq1 hz1 (show z-τ < M by linarith)
  have R' : (q*(M-z-1))^τ * rate q M (z-τ) ≤ ((1-q)*(z+2))^τ * rate q M z := by
    have a1 : (q*(M-z-1))^τ ≤ (q*(M-z+τ-1))^τ := Real.rpow_le_rpow (by positivity) (by gcongr; linarith) h0
    have a2 : ((1-q)*(z+1+2/3*(1-τ)))^τ ≤ ((1-q)*(z+2))^τ :=
      Real.rpow_le_rpow (mul_nonneg hp.le (by linarith)) (mul_le_mul_of_nonneg_left (by linarith) hp.le) h0
    exact (mul_le_mul_of_nonneg_right a1 r2.le).trans (R.trans (mul_le_mul_of_nonneg_right a2 r1.le))
  rw [Real.mul_rpow hq.le hB.le, Real.mul_rpow hp.le hN.le] at R'
  have e : 1 - (z+2)/(M+1) = (M-z-1)/(M+1) := by field_simp; ring
  unfold share
  rw [e, Real.div_rpow hN.le hS.le, Real.div_rpow hB.le hS.le, Real.div_rpow hp.le hq.le]
  have P1 := Real.rpow_pos_of_pos hN τ
  have P2 := Real.rpow_pos_of_pos hB τ
  have P3 := Real.rpow_pos_of_pos hS τ
  have P4 := Real.rpow_pos_of_pos hp (1-τ)
  have P5 := Real.rpow_pos_of_pos hp τ
  have P6 := Real.rpow_pos_of_pos hq (1-τ)
  have P7 := Real.rpow_pos_of_pos hq τ
  have L1 : (1-q)^(1-τ)*(1-q)^τ = 1-q := by rw [← Real.rpow_add hp]; simp
  have L2 : q^(1-τ)*q^τ = q := by rw [← Real.rpow_add hq]; simp
  have e2 : (z+2)^τ/(M+1)^τ / ((z+2)^τ/(M+1)^τ + (1-q)^(1-τ)/q^(1-τ)*((M-z-1)^τ/(M+1)^τ)) =
      (q^(1-τ)*(z+2)^τ) / (q^(1-τ)*(z+2)^τ + (1-q)^(1-τ)*(M-z-1)^τ) := by field_simp
  rw [e2, div_le_div_iff₀ (by positivity) (by positivity)]
  have k : q*((1-q)^(1-τ)*(M-z-1)^τ)*rate q M (z-τ) ≤ (1-q)*(q^(1-τ)*(z+2)^τ)*rate q M z := by
    calc _ = q^(1-τ)*(1-q)^(1-τ)*(q^τ*(M-z-1)^τ*rate q M (z-τ)) := by nth_rw 1 [← L2]; ring
      _ ≤ q^(1-τ)*(1-q)^(1-τ)*((1-q)^τ*(z+2)^τ*rate q M z) := by gcongr
      _ = ((1-q)^(1-τ)*(1-q)^τ)*(q^(1-τ)*(z+2)^τ)*rate q M z := by ring
      _ = _ := by rw [L1]
  linarith

theorem scalar_step {r : ℕ} (hr : 3 ≤ r) {q t M d : ℝ} (hqr : 1/(r:ℝ) ≤ q) (hq2 : q ≤ 1/2) (ht : 3*(r:ℝ) < t)
    (hx : r*q-1 ≤ (t-3*r)/(M+1)) (hM : t ≤ M)
    (hd0 : 0 ≤ d) (hd : d < 1) {z w : Fin r → ℝ} (hz : ∀ i, 0 ≤ z i)
    (hs : ∑ i, z i ≤ M-t+d) (hw : ∀ i, -1 < w i) (hwM : ∀ i, w i < M+1)
    (he : ∀ i, cdf q (M+1) (w i) = (1-q)*cdf q M (z i) + q*cdf q M (z i - d)) :
    ∑ i, w i ≤ M+1-t := by
  have r3 : (3:ℝ) ≤ r := by exact_mod_cast hr
  have hq : 0 < q := lt_of_lt_of_le (by positivity) hqr
  have hq1 : q < 1 := by linarith
  have rq : 1 ≤ r*q := by rw [div_le_iff₀ (by linarith)] at hqr; linarith
  have zM (i) : z i ≤ M-t+d := by
    have := single_le_sum (f := z) (fun j _ => hz j) (mem_univ i)
    linarith
  choose Z P Zd Z1 using fun i => path_exists hq hq1 (hz i) hd0 hd (show z i + 1 < M by linarith [zM i]) (hw i) (hwM i) (he i)
  have dI : d ∈ Icc d 1 := ⟨le_rfl,hd.le⟩
  have low (i) (τ) (h : τ ∈ Icc d 1) : 0 ≤ Z i τ := by
    have := ((P i).mono hq hq1 hd0 dI h h.1).1; rw [Zd] at this; exact (hz i).trans this
  have high (i) (τ) (h : τ ∈ Icc d 1) : Z i τ ≤ M-t+τ := by
    have := ((P i).mono hq hq1 hd0 dI h h.1).2; rw [Zd] at this; linarith [zM i]
  have S0 : 0 < M+1 := by linarith
  obtain ⟨x, hxd⟩ : ∃ x, x = r*q-1 := ⟨_, rfl⟩
  obtain ⟨s, hsd⟩ : ∃ s, s = (t-3*r)/(M+1) := ⟨_, rfl⟩
  have x0 : 0 ≤ x := by linarith
  have xs : x ≤ s := by rw [hxd, hsd]; exact hx
  have xr : x ≤ r/2-1 := by rw [hxd]; nlinarith
  let T : ℝ → ℝ := fun τ => ∑ i, Z i τ - (M-t+τ)
  let T' : ℝ → ℝ := fun τ => ∑ i, q*rate q M (Z i τ - τ) / ((1-q)*rate q M (Z i τ) + q*rate q M (Z i τ - τ)) - 1
  have Tc : ContinuousOn T (Icc d 1) :=
    (continuousOn_finsetSum _ fun i _ => (P i).cont hq hq1 hd0).sub (by fun_prop)
  have Td : ∀ τ ∈ Ico d 1, HasDerivWithinAt T (T' τ) (Ici τ) τ := fun τ hτ =>
    (HasDerivWithinAt.fun_sum fun i _ => (P i).deriv hq hq1 hd0 hτ).sub (((hasDerivAt_id τ).const_add (M-t)).hasDerivWithinAt)
  let B : ℝ → ℝ := fun τ => x*(τ-d) - (x+s)/2*(τ^2-d^2)
  have key (ε : ℝ) (h0 : 0 < ε) (h1 : ε ≤ 1) : T 1 ≤ B 1 + ε := by
    have h := image_le_of_deriv_right_lt_deriv_boundary (a := d) (b := 1) Tc Td
      (B := fun τ => B τ + ε*(τ-d)) (B' := fun τ => x*1 - (x+s)/2*(2*τ) + ε*1)
      (by simp only [T, B, Zd, sub_self, mul_zero]; linarith)
      (fun τ => ?_)
      (fun τ hτ hc => ?_) (right_mem_Icc.mpr hd.le)
    · refine h.trans ?_
      have : ε*(1-d) ≤ ε := mul_le_of_le_one_right h0.le (by linarith)
      linarith
    · have e := (((hasDerivAt_id τ).sub_const d).const_mul x).sub (((hasDerivAt_pow 2 τ).sub_const (d^2)).const_mul ((x+s)/2))
      refine (e.add (((hasDerivAt_id τ).sub_const d).const_mul ε)).congr_deriv ?_
      norm_num
    have hτ' : τ ∈ Icc d 1 := ⟨hτ.1,hτ.2.le⟩
    have t0 : 0 ≤ τ := hd0.trans hτ.1
    have small : T τ ≤ r := by
      rw [hc]
      simp only [B]
      have e1 : ε*(τ-d) ≤ 1 := by nlinarith [hτ.1, hτ.2]
      have e2 : x*(τ-d) ≤ x := mul_le_of_le_one_right x0 (by linarith [hτ.2])
      have e3 : 0 ≤ (x+s)/2*(τ^2-d^2) := mul_nonneg (by linarith) (by nlinarith [hτ.1])
      linarith
    have sl : T' τ + 1 ≤ ∑ i, share ((1-q)/q) τ ((Z i τ + 2)/(M+1)) := by
      simp only [T', sub_add_cancel]
      exact sum_le_sum fun i _ => slope_le hq hq1 t0 hτ.2.le (low i τ hτ') ((P i).low τ hτ')
        (by linarith [high i τ hτ', hτ.2])
    have tS : ∑ i, (Z i τ + 2)/(M+1) = (T τ + (M-t+τ) + 2*r)/(M+1) := by
      rw [← sum_div, sum_add_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
      simp only [T]; ring
    have S1 : (T τ + (M-t+τ) + 2*r)/(M+1) ≤ 1-s := by
      rw [hsd, div_le_iff₀ S0, sub_mul, div_mul_cancel₀ _ S0.ne']; linarith [hτ.2]
    rcases t0.eq_or_lt with h | t0'
    · -- at `τ = 0` every share is `q`
      have : ∀ i, share ((1-q)/q) τ ((Z i τ + 2)/(M+1)) = q := fun i => by
        unfold share; rw [← h]; simp only [Real.rpow_zero, sub_zero, Real.rpow_one, mul_one]; field_simp; ring
      simp only [this, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at sl
      rw [← h] at sl ⊢
      linarith
    have tot := share_sum (by omega) hqr hq2 t0' hτ.2.le (y := fun i => (Z i τ + 2)/(M+1))
      (fun i => div_nonneg (by linarith [low i τ hτ']) S0.le) tS (by linarith)
    have : τ * ((T τ + (M-t+τ) + 2*r)/(M+1)) ≤ τ*(1-s) := mul_le_mul_of_nonneg_left S1 t0
    rw [show (r:ℝ)*q = x+1 by linarith] at tot
    linarith
  have fin : T 1 ≤ 0 := by
    have b1 : B 1 ≤ 0 := by
      have : B 1 = (1-d)*(-x*d + (x-s)*(1+d)/2) := by simp only [B]; ring
      rw [this]
      refine mul_nonpos_of_nonneg_of_nonpos (by linarith) ?_
      nlinarith [mul_nonneg x0 hd0]
    refine le_of_forall_pos_le_add fun ε hε => ?_
    have := key (min ε 1) (lt_min hε one_pos) (min_le_right _ _)
    linarith [min_le_left ε 1]
  simp only [T, Z1] at fin
  linarith
end
end Corner.Cube
