module

import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import FixedProof.Critical.Share
public import Mathlib.Analysis.Convex.Deriv
public import Mathlib.Algebra.BigOperators.Field

@[expose] public section

/-! Theorem 8 (d) of the paper proof. The share `A(y) = y^u / (y^u + L^(1-u) (1-y)^u)` with
`L = (1-Q)/Q`. The sum of `r` shares is at most `r` times the share of the mean (weights chosen once in the power
mean, so no differential equation in the bias is needed), and the share of a point `y ≤ 1/2` is at most
`u y + (1-u) Q`, because the logarithm of the odds is concave on `(0, 1/2]`. -/
open Set Finset Critical
namespace Corner.Cube
noncomputable section
variable {u y Q L : ℝ}

theorem logit_concave : ConcaveOn ℝ (Ioc (0:ℝ) (1/2)) fun x => Real.log x - Real.log (1-x) := by
  have d (x : ℝ) (hx : x ∈ Ioo (0:ℝ) (1/2)) : HasDerivAt (fun x => Real.log x - Real.log (1-x)) (1/(x*(1-x))) x := by
    have h0 : x ≠ 0 := hx.1.ne'
    have h1 : 1-x ≠ 0 := by have := hx.2; exact ne_of_gt (by linarith)
    refine ((Real.hasDerivAt_log h0).sub (((hasDerivAt_id x).const_sub 1).log h1)).congr_deriv ?_
    simp only [id]; field_simp; ring
  refine AntitoneOn.concaveOn_of_deriv (convex_Ioc _ _) ?_ ?_ ?_
  · intro x hx
    have h0 : x ≠ 0 := hx.1.ne'
    have h1 : 1-x ≠ 0 := by have := hx.2; exact ne_of_gt (by linarith)
    exact ((Real.continuousAt_log h0).sub ((continuousAt_const.sub continuousAt_id).log h1)).continuousWithinAt
  · rw [interior_Ioc]; exact fun x hx => (d x hx).differentiableAt.differentiableWithinAt
  · rw [interior_Ioc]
    intro x hx z hz hxz
    rw [(d x hx).deriv, (d z hz).deriv]
    have := hx.1; have := hx.2; have := hz.2
    exact one_div_le_one_div_of_le (mul_pos hx.1 (by linarith)) (by nlinarith)

/-- One share below one half. -/
theorem share_mix (hu0 : 0 ≤ u) (hu1 : u ≤ 1) (hy : 0 < y) (hy1 : y ≤ 1/2) (hQ : 0 < Q) (hQ1 : Q ≤ 1/2) :
    share ((1-Q)/Q) u y ≤ u*y + (1-u)*Q := by
  have y1 : 0 < 1-y := by linarith
  have q1 : 0 < 1-Q := by linarith
  obtain ⟨z, hz⟩ : ∃ z, z = u*y + (1-u)*Q := ⟨_, rfl⟩
  have zI : z ∈ Ioc (0:ℝ) (1/2) := by
    have := (convex_Ioc (0:ℝ) (1/2)) ⟨hy,hy1⟩ ⟨hQ,hQ1⟩ hu0 (show 0 ≤ 1-u by linarith) (by ring)
    rwa [smul_eq_mul, smul_eq_mul, ← hz] at this
  have z1 : 0 < 1-z := by have := zI.2; linarith
  have c := logit_concave.2 ⟨hy,hy1⟩ ⟨hQ,hQ1⟩ hu0 (show 0 ≤ 1-u by linarith) (by ring)
  simp only [smul_eq_mul] at c
  rw [← hz] at c
  have a1 := Real.rpow_pos_of_pos hy u
  have a2 := Real.rpow_pos_of_pos y1 u
  have a3 : 0 < ((1-Q)/Q)^(1-u) := Real.rpow_pos_of_pos (by positivity) _
  -- the odds of `z` dominate
  have key : (1-z) * y^u ≤ z * (((1-Q)/Q)^(1-u) * (1-y)^u) := by
    refine (Real.log_le_log_iff (by positivity) (by have := zI.1; positivity)).mp ?_
    rw [Real.log_mul z1.ne' a1.ne', Real.log_mul zI.1.ne' (by positivity), Real.log_mul a3.ne' a2.ne',
      Real.log_rpow hy, Real.log_rpow y1, Real.log_rpow (by positivity), Real.log_div q1.ne' hQ.ne']
    linarith
  rw [← hz]
  unfold share
  rw [div_le_iff₀ (by positivity)]
  linarith

/-- Tangent of `v ↦ v / (a v + b)`. -/
theorem tangent {a b v w : ℝ} (ha : 0 ≤ a) (hb : 0 < b) (hv : 0 ≤ v) (hw : 0 ≤ w) :
    v/(a*v+b) ≤ w/(a*w+b) + b/(a*w+b)^2*(v-w) := by
  have h1 : 0 < a*v+b := by positivity
  have h2 : 0 < a*w+b := by positivity
  have : w/(a*w+b) + b/(a*w+b)^2*(v-w) - v/(a*v+b) = a*b*(v-w)^2/((a*v+b)*(a*w+b)^2) := by
    field_simp; ring
  have : 0 ≤ a*b*(v-w)^2/((a*v+b)*(a*w+b)^2) := by positivity
  linarith

/-- **The sum of `r` shares is at most `r` times the share of the mean.** -/
theorem share_mean {r : ℕ} (hr : 2 ≤ r) (hL : 0 < L) (hLr : L ≤ r-1) (h0 : 0 < u) (h1 : u ≤ 1)
    {y : Fin r → ℝ} (hy : ∀ i, 0 ≤ y i) {S : ℝ} (hS : ∑ i, y i = S) (S0 : 0 < S) (S1 : S ≤ 1) :
    ∑ i, share L u (y i) ≤ r * share L u (S/r) := by
  have r2 : (2:ℝ) ≤ r := by exact_mod_cast hr
  have r0 : (0:ℝ) < r := by linarith
  obtain ⟨m, hm⟩ : ∃ m, m = S/r := ⟨_, rfl⟩
  have m0 : 0 < m := by rw [hm]; positivity
  have rm : r*m = S := by rw [hm]; field_simp
  have V0 : 0 < 1-m := by nlinarith
  obtain ⟨c, hc⟩ : ∃ c, c = L^(1-u) * (1-m)^(u-1) := ⟨_, rfl⟩
  have c0 : 0 < c := by rw [hc]; have := Real.rpow_pos_of_pos hL (1-u); have := Real.rpow_pos_of_pos V0 (u-1); positivity
  obtain ⟨Θ, hΘ⟩ : ∃ Θ, Θ = c * m^(1-u) := ⟨_, rfl⟩
  have Θ0 : 0 < Θ := by rw [hΘ]; have := Real.rpow_pos_of_pos m0 (1-u); positivity
  have Θ1 : Θ ≤ 1 := by
    have : Θ = (L*m/(1-m))^(1-u) := by
      rw [hΘ, hc, Real.div_rpow (by positivity) V0.le, Real.mul_rpow hL.le m0.le, show u-1 = -(1-u) by ring,
        Real.rpow_neg V0.le]
      ring
    rw [this]
    refine Real.rpow_le_one (by positivity) ?_ (by linarith)
    rw [div_le_one V0]; nlinarith
  obtain ⟨P, hP⟩ : ∃ P, P = ∑ i, y i^u := ⟨_, rfl⟩
  have v0 (i) : 0 ≤ y i^u := Real.rpow_nonneg (hy i) _
  have P0 : 0 < P := by
    rw [hP]
    obtain ⟨i,_,hi⟩ : ∃ i ∈ (univ : Finset (Fin r)), 0 < y i := by
      by_contra! hh
      have := sum_nonpos hh
      linarith
    exact sum_pos' (fun i _ => v0 i) ⟨i,mem_univ _,Real.rpow_pos_of_pos hi _⟩
  have mu : m^(1-u) * m^u = m := by rw [← Real.rpow_add m0]; simp
  have vu : (1-m)^(u-1) * (1-m) = (1-m)^u := by rw [← Real.rpow_add_one V0.ne']; ring_nf
  -- one denominator
  have den (i) : Θ*(P - y i^u) + c*(1-S) ≤ L^(1-u) * (1-y i)^u := by
    have yi : y i ≤ S := by rw [← hS]; exact single_le_sum (fun j _ => hy j) (mem_univ i)
    have J := (Real.concaveOn_rpow h0.le h1).map_add_sum_le (t := univ.erase i) (w := fun _ => m/(1-m))
      (p := fun j => y j/m) (v := (1-S)/(1-m)) (q := 1) (fun _ _ => by positivity)
      (by
        rw [sum_const, card_erase_of_mem (mem_univ i), card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_sub (by omega)]
        field_simp; push_cast; linarith)
      (fun j _ => div_nonneg (hy j) m0.le) (div_nonneg (by linarith) V0.le) (by simp)
    simp only [smul_eq_mul, mul_one, Real.one_rpow] at J
    have e1 : (1-S)/(1-m) + ∑ j ∈ univ.erase i, m/(1-m) * (y j/m) = (1-y i)/(1-m) := by
      have : ∀ j, m/(1-m) * (y j/m) = y j/(1-m) := fun j => by field_simp
      simp only [this, ← sum_div]
      have := add_sum_erase univ y (mem_univ i)
      rw [← add_div, ← hS]; congr 1; linarith
    have e2 : ∑ j ∈ univ.erase i, m/(1-m) * (y j/m)^u = m^(1-u)/(1-m) * (P - y i^u) := by
      rw [hP, ← add_sum_erase _ (fun j => y j^u) (mem_univ i), add_sub_cancel_left, mul_sum]
      refine sum_congr rfl fun j _ => ?_
      rw [Real.div_rpow (hy j) m0.le]
      have := (Real.rpow_pos_of_pos m0 u).ne'
      calc _ = m^(1-u)*m^u/(1-m) * (y j^u/m^u) := by rw [mu]
        _ = _ := by field_simp
    rw [e1, e2, Real.div_rpow (by linarith) V0.le, div_add' _ _ _ V0.ne'] at J
    have V1 := Real.rpow_pos_of_pos V0 u
    rw [div_le_div_iff₀ V0 V1] at J
    have L1 := Real.rpow_pos_of_pos hL (1-u)
    have V2 := Real.rpow_pos_of_pos V0 (u-1)
    refine le_of_mul_le_mul_right ?_ V0
    calc _ = L^(1-u) * ((1 - S + m^(1-u)/(1-m)*(P - y i^u)*(1-m)) * ((1-m)^(u-1)*(1-m))) := by
            rw [hΘ, hc]; field_simp; ring
      _ ≤ L^(1-u) * ((1-y i)^u * (1-m)) := by rw [vu]; gcongr
      _ = _ := by ring
  have b0 : 0 < Θ*P + c*(1-S) := by
    have : 0 ≤ 1-S := by linarith
    positivity
  have one (i) : share L u (y i) ≤ y i^u / ((1-Θ)*y i^u + (Θ*P + c*(1-S))) := by
    unfold share
    refine div_le_div_of_nonneg_left (v0 i) ?_ (by linarith [den i])
    have : 0 ≤ (1-Θ)*y i^u := mul_nonneg (by linarith) (v0 i)
    linarith
  have two : ∑ i, share L u (y i) ≤ r * (P/r/((1-Θ)*(P/r) + (Θ*P + c*(1-S)))) := by
    refine (sum_le_sum fun i _ => (one i).trans (tangent (w := P/r) (by linarith) b0 (v0 i) (by positivity))).trans ?_
    rw [sum_add_distrib, ← mul_sum, sum_sub_distrib, ← hP]
    simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [mul_div_cancel₀ P r0.ne', sub_self, mul_zero, add_zero]
  refine two.trans (mul_le_mul_of_nonneg_left ?_ r0.le)
  have pm := power_mean (L := (r:ℝ)) (τ := u) univ y (fun i _ => hy i) (by simp) r0 h0.le h1
  rw [hS, ← hP] at pm
  have pm' : P/r ≤ m^u := by
    rw [div_le_iff₀ r0, hm, Real.div_rpow S0.le r0.le]
    refine pm.trans_eq ?_
    rw [Real.rpow_sub r0, Real.rpow_one]; ring
  have M1 := Real.rpow_pos_of_pos m0 u
  have V1 := Real.rpow_pos_of_pos V0 u
  have L1 := Real.rpow_pos_of_pos hL (1-u)
  unfold share
  rw [← hm]
  obtain ⟨w, hw⟩ : ∃ w, w = P/r := ⟨_, rfl⟩
  have Pw : P = r*w := by rw [hw]; field_simp
  have w0 : 0 < w := by rw [hw]; positivity
  rw [← hw] at pm' ⊢
  rw [Pw] at b0 ⊢
  have e : L^(1-u)*(1-m)^u = (r-1)*Θ*m^u + c*(1-S) := by
    rw [hΘ, ← vu]
    have : (r-1)*(c*m^(1-u))*m^u = (r-1)*c*m := by
      calc _ = (r-1)*c*(m^(1-u)*m^u) := by ring
        _ = _ := by rw [mu]
    rw [this, hc, ← rm]; ring
  rw [e, div_le_div_iff₀ (by have : 0 ≤ (1-Θ)*w := mul_nonneg (by linarith) w0.le; linarith)
    (by rw [← e]; positivity)]
  have : 0 ≤ c*(1-S) := mul_nonneg c0.le (by linarith)
  nlinarith [mul_le_mul_of_nonneg_left pm' this]

/-- **Theorem 8 (d).** -/
theorem share_sum {r : ℕ} (hr : 2 ≤ r) (hQr : 1/(r:ℝ) ≤ Q) (hQ1 : Q ≤ 1/2) (h0 : 0 < u) (h1 : u ≤ 1)
    {y : Fin r → ℝ} (hy : ∀ i, 0 ≤ y i) {S : ℝ} (hS : ∑ i, y i = S) (S1 : S ≤ 1) :
    ∑ i, share ((1-Q)/Q) u (y i) ≤ u*S + (1-u)*(r*Q) := by
  have r2 : (2:ℝ) ≤ r := by exact_mod_cast hr
  have r0 : (0:ℝ) < r := by linarith
  have hQ : 0 < Q := lt_of_lt_of_le (by positivity) hQr
  have S0 : 0 ≤ S := by rw [← hS]; exact sum_nonneg fun i _ => hy i
  rcases S0.eq_or_lt with h | S0
  · have z (i) : y i = 0 := (sum_eq_zero_iff_of_nonneg fun i _ => hy i).mp (hS.trans h.symm) i (mem_univ i)
    have : ∀ i, share ((1-Q)/Q) u (y i) = 0 := fun i => by unfold share; rw [z i, Real.zero_rpow h0.ne', zero_div]
    simp only [this, sum_const_zero]
    rw [← h]; have : 0 ≤ 1-u := by linarith
    positivity
  have rQ : 1 ≤ r*Q := by rw [div_le_iff₀ r0] at hQr; linarith
  have hL : (1-Q)/Q ≤ r-1 := by rw [div_le_iff₀ hQ]; linarith
  refine (share_mean hr (div_pos (by linarith) hQ) hL h0 h1 hy hS S0 S1).trans ?_
  have := share_mix h0.le h1 (y := S/r) (by positivity) (by rw [div_le_iff₀ r0]; linarith) hQ hQ1
  calc _ ≤ r * (u*(S/r)+(1-u)*Q) := by gcongr
    _ = _ := by field_simp
end
end Corner.Cube
