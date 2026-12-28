module

public import FixedProof.PrescribedErrorAtCut
public import FixedProof.RangeThreeUniformScales
public import FixedProof.RangeThreeCutoffApproximation
public import FixedProof.Lemma62Statements
public import FixedProof.CompositionRangeThree
public import FixedProof.SignAtCut

@[expose] public section

open Finset Nonlinear
open scoped BigOperators Classical

namespace Last.Signs

private theorem residual_indicator (b e : ℝ) :
    ii (b < e) = (if e ≤ b then 0 else 1) := by
  by_cases h : b < e
  · simp [ii, h, not_le.mpr h]
  · simp [ii, h, le_of_not_gt h]

private theorem pin_cap_at_cut {r n t u d m K : ℕ} {h η : ℝ}
    {F : Finset (Finset (Fin n))} (cut : Cut r n t u d m K h η F) (ht : 2 ≤ t) :
    ∀ p, pinCap p n m t u ≤ 4 * (m : ℝ) := by
  have hm : 1 ≤ h * (m : ℝ) := cut.large.trans
    (mul_le_of_le_one_left (mul_nonneg cut.hh.le cut.m0'.le) (by linarith only [cut.η1]))
  have hhalf : (1 : ℝ) / 2 ≤ (1 - η) * r := by
    have h := mul_le_mul_of_nonneg_right (show (1 : ℝ) / 2 ≤ 1 - η by linarith only [cut.η1])
      (Nat.cast_nonneg r)
    linarith only [h, cut.r3]
  have outside := mul_le_mul_of_nonneg_right hhalf
    (mul_nonneg cut.hh.le (Nat.cast_nonneg (n - m)))
  intro p
  cases p
  · change (m : ℝ) / ((t - 1 : ℕ) : ℝ) ≤ _
    have tpos : (0 : ℝ) < ((t - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < t - 1)
    rw [div_le_iff₀ tpos]
    nlinarith only [mul_le_mul_of_nonneg_left (show 1 ≤ ((t - 1 : ℕ) : ℝ) by exact_mod_cast
      (by omega : 1 ≤ t - 1)) cut.m0'.le, cut.m0']
  · change ((n - m : ℕ) : ℝ) / ((u + t - 1 : ℕ) : ℝ) ≤ _
    have tpos : (0 : ℝ) < ((u + t - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < u + t - 1)
    have t' : (t : ℝ) + u ≤ 2 * ((u + t - 1 : ℕ) : ℝ) := by
      exact_mod_cast (by omega : t + u ≤ 2 * (u + t - 1))
    have hu := cut.tu_ge
    rw [← cut.N_cast] at hu
    have b : h * ((n - m : ℕ) : ℝ) ≤ 4 * ((u + t - 1 : ℕ) : ℝ) := by
      nlinarith only [hu, outside, t']
    rw [div_le_iff₀ tpos]
    have i := mul_le_mul_of_nonneg_right hm (show (0 : ℝ) ≤ (n - m : ℕ) by positivity)
    have j := mul_le_mul_of_nonneg_right b cut.m0'.le
    nlinarith only [i, j]

set_option maxHeartbeats 2500000 in
/-- The prescribed-label case of Proposition 63 at a range-III cut.
R62 fixes the weighted residual bound before the clipping parameter,
and the designation charge uses the unconditioned Lemma 62(a) bound. -/
theorem range_three_prescribed_at_cut {r : ℕ} (hr : 3 ≤ r) {ξ : ℝ}
    (ξ0 : 0 < ξ) (ξ1 : ξ ≤ 1) (exceptions : RangeThree62A r ξ)
    (residual : RangeThree62D r ξ) : RangeThreePrescribedComparison r ξ := by
  obtain ⟨C₁, δR, C10, δR0, r62⟩ := residual
  obtain ⟨M, M0, residual_at_clip⟩ := r62 C₁ le_rfl δR δR0 le_rfl
  obtain ⟨κ, κ0, κ4, compare⟩ := prescribed_comparison_for_rounding hr
  obtain ⟨Cclip, Cclip0, finite⟩ := compare C10.le M0.le
  obtain ⟨Cn, δn, Cn0, δn0, norm⟩ := location_cutoff_projection hr ξ0 ξ1
  obtain ⟨Cc, Td, γd, Cc0, γd0, direction⟩ := normalized_location_scores hr ξ0 ξ1
  obtain ⟨M4, δ4, M40, δ40, m4⟩ := range_three_cutoff_moments hr ξ0 ξ1 3
  obtain ⟨M6, δ6, M60, δ60, m6⟩ := range_three_cutoff_moments hr ξ0 ξ1 5
  obtain ⟨M16, δ16, M160, δ160, m16⟩ := range_three_cutoff_moments hr ξ0 ξ1 15
  obtain ⟨δa, δa0, approximate⟩ := range_three_modified_score_approximation hr ξ0 ξ1
  obtain ⟨γf, γf0, geom⟩ := long_clip_at_cut hr
  have rf : (3 : ℝ) ≤ r := by exact_mod_cast hr
  have r0 : (0 : ℝ) < r := by linarith
  refine ⟨min (min δn δa) (min δ4 (min δ6 δ16)), κ,
    lt_min (lt_min δn0 δa0) (lt_min δ40 (lt_min δ60 δ160)), κ0, by linarith, ?_⟩
  intro δ₀ δ00 δbase τ τ0
  refine ⟨Cclip, Cclip0, ?_⟩
  intro δ θ δ0 band θ0
  obtain ⟨qmax, A₀, C, C0, qmax0, A00, apply_finite⟩ := finite δ0
  obtain ⟨E4, Tr, γr, E40, γr0, input⟩ := residual_at_clip δ δ0 band 6
  obtain ⟨a, Mex, Te, γe, a0, Mex0, γe0, designation⟩ := exceptions δ δ0 band 0
  let A := 1 + A₀ + 2 * (r : ℝ) + Cn ^ 2 + Cc + (5 * (r : ℝ)) * M16
  have A0 : 0 ≤ A := by dsimp [A]; positivity
  have A62 : 2 * (r : ℝ) ≤ A := by
    dsimp [A]
    linarith only [A00, Cc0, sq_nonneg Cn, mul_nonneg (by positivity : 0 ≤ 5 * (r : ℝ)) M160.le]
  have A₀A : A₀ ≤ A := by
    dsimp [A]
    linarith only [r0, Cc0, sq_nonneg Cn, mul_nonneg (by positivity : 0 ≤ 5 * (r : ℝ)) M160.le]
  have CnA : Cn ^ 2 ≤ A := by
    dsimp [A]
    linarith only [r0, A00, Cc0, mul_nonneg (by positivity : 0 ≤ 5 * (r : ℝ)) M160.le]
  have CcA : Cc ≤ A := by
    dsimp [A]
    linarith only [r0, A00, sq_nonneg Cn, mul_nonneg (by positivity : 0 ≤ 5 * (r : ℝ)) M160.le]
  have M16A : 5 * (r : ℝ) * M16 ≤ A := by
    dsimp [A]
    linarith only [r0, A00, Cc0, sq_nonneg Cn]
  obtain ⟨D, D0, error⟩ := prescribed_error_at_cut hr (C₁ := C₁) (τ := τ)
    κ0.le κ4 δ0 C0.le A0 M40.le M60.le Cn0.le M0.le E40.le (sq_nonneg A) τ0
  let z := min 1 (θ / D)
  have z0 : 0 < z := lt_min one_pos (by positivity)
  have z1 : z ≤ 1 := min_le_left _ _
  have Dz : D * z ≤ θ := by
    have b := (le_div_iff₀ D0).mp (min_le_right _ _ : z ≤ θ / D)
    linarith only [b, mul_comm D z]
  let J := 2 * (4 * Mex) * (Nat.factorial 5 : ℝ) / a ^ 5
  let q₁ := min z (qmax / (1 + A))
  let q₂ := min (1 / (192 * A * (r : ℝ) ^ 2)) (1 / (8 * (r : ℝ) ^ 2))
  let q := min (min q₁ q₂) (z / (1 + J))
  have J0 : 0 ≤ J := by dsimp [J]; positivity
  have q0 : 0 < q := by
    have Ap : 0 < A := by linarith only [A62, r0]
    dsimp [q, q₁, q₂]
    positivity
  have qz : q ≤ z := (min_le_left _ _).trans ((min_le_left _ _).trans (min_le_left _ _))
  have q1 : q ≤ 1 := qz.trans z1
  obtain ⟨Ts, γs, γs0, scales⟩ := range_three_uniform_scales hr ξ0 δ00 q0 q1
  have δl := δbase.trans (min_le_left _ _)
  have δm := δbase.trans (min_le_right _ _)
  have band4 : 4 * ((r : ℝ) - 1) * δ ≤ 1 := by linarith only [band]
  obtain ⟨Tn, γn, γn0, nc⟩ := norm δ₀ δ00 (δl.trans (min_le_left _ _)) 1 one_pos
  obtain ⟨Ta, γa, γa0, app⟩ := approximate δ₀ δ00 (δl.trans (min_le_right _ _))
    δ (z ^ 2) δ0 band4 (by positivity)
  obtain ⟨T4, γ4, γ40, mom4⟩ := m4 δ₀ δ00 (δm.trans (min_le_left _ _))
  obtain ⟨T6, γ6, γ60, mom6⟩ := m6 δ₀ δ00 (δm.trans ((min_le_right _ _).trans (min_le_left _ _)))
  obtain ⟨T16, γ16, γ160, mom16⟩ := m16 δ₀ δ00 (δm.trans ((min_le_right _ _).trans (min_le_right _ _)))
  let T := max (max (max Tn Ta) (max T4 (max T6 T16))) (max (max Td Te) (max Tr (max Ts 2)))
  let γ := min (min (min γn γa) (min γ4 (min γ6 γ16))) (min (min γd γe) (min γr (min γs γf)))
  refine ⟨T, γ, lt_min (lt_min (lt_min γn0 γa0) (lt_min γ40 (lt_min γ60 γ160)))
    (lt_min (lt_min γd0 γe0) (lt_min γr0 (lt_min γs0 γf0))), ?_⟩
  intro x K₀ m K η ht hl hw hn hη cut L c S scale cross f p G hG large
  let P := √(m : ℝ)
  let ε := Mex * Real.exp (-a * P)
  have P0 : 0 < P := cut.P0
  have P1 : 1 ≤ P := by
    simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt (show (1 : ℝ) ≤ m by exact_mod_cast cut.m0)
  have P2 : P ^ 2 = (m : ℝ) := Real.sq_sqrt cut.m0'.le
  have h0 := cut.hh.le
  have tL := (le_max_left _ _).trans ht
  have tR := (le_max_right _ _).trans ht
  have gL := hη.trans (min_le_left _ _)
  have gR := hη.trans (min_le_right _ _)
  have ht2 : 2 ≤ x.t := by
    exact_mod_cast ((le_max_right _ _ : (2 : ℝ) ≤ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans tR)))
  obtain ⟨_, frame, fit, _⟩ := geom cut (gR.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))))
  obtain ⟨_, coords, centre, _, _, _⟩ := direction x K₀ m K η ((le_max_left _ _).trans ((le_max_left _ _).trans tR))
    hl hw hn (gR.trans ((min_le_left _ _).trans (min_le_left _ _))) cut
  obtain ⟨S1, _, sp, hs, _, pi, ηq⟩ := scales x K₀ m K η
    ((le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans tR)))
    hl hw hn (gR.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))) cut
  have S0 : 0 < S := zero_lt_one.trans_le S1
  have SP : S ≤ P := (div_le_one P0).mp (sp.trans q1)
  have nrm := (nc x K₀ m K η ((le_max_left _ _).trans ((le_max_left _ _).trans tL))
    hl hw hn (gL.trans ((min_le_left _ _).trans (min_le_left _ _))) cut).1
  have cBig : normSq c ≤ A * S ^ 2 := by
    have s := (Real.sqrt_le_left (show 0 ≤ Cn * S by positivity)).mp nrm
    rw [mul_pow] at s
    exact s.trans (mul_le_mul_of_nonneg_right CnA (sq_nonneg S))
  have ηsmall : 192 * A * (r : ℝ) ^ 2 * η ≤ 1 := by
    have b : η ≤ 1 / (192 * A * (r : ℝ) ^ 2) :=
      ηq.trans ((min_le_left _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
    have Ap : 0 < A := by linarith only [A62, r0]
    simpa only [mul_comm η] using (le_div_iff₀ (by positivity : 0 < 192 * A * (r : ℝ) ^ 2)).mp b
  have Pbig : 8 * (r : ℝ) ^ 2 ≤ P := by
    apply le_of_one_div_le_one_div P0
    exact pi.trans ((min_le_left _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  have long := cut.composition_long frame A62 S1 SP ηsmall Pbig centre
    (fun i => (coords i).trans CcA) cBig
  have repS : range 2 ⊆ range r := range_mono (by omega)
  have exc := (designation x K₀ m K η ((le_max_right _ _).trans ((le_max_left _ _).trans tR))
    hl hw hn (gR.trans ((min_le_left _ _).trans (min_le_right _ _))) cut cross).1 _ repS (card_range 2)
  have four := (mom4 x K₀ m K η ((le_max_left _ _).trans ((le_max_right _ _).trans tL))
    hl hw hn (gL.trans ((min_le_right _ _).trans (min_le_left _ _))) cut δ δ0.le band4 cross).1
  have six := (mom6 x K₀ m K η ((le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans tL)))
    hl hw hn (gL.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))))
      cut δ δ0.le band4 cross |>.1
  have sixteen := (mom16 x K₀ m K η ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans tL)))
    hl hw hn (gL.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))))
      cut δ δ0.le band4 cross |>.1
  have ap := app x K₀ m K η ((le_max_right _ _).trans ((le_max_left _ _).trans tL))
    hl hw hn (gL.trans ((min_le_left _ _).trans (min_le_right _ _))) cut cross
  have even4 (v : ℝ) : |v| ^ 4 = v ^ 4 := by
    rw [show (4 : ℕ) = 2 * 2 by decide, pow_mul, sq_abs, ← pow_mul]
  have even16 (v : ℝ) : |v| ^ 16 = v ^ 16 := by
    rw [show (16 : ℕ) = 2 * 8 by decide, pow_mul, sq_abs, ← pow_mul]
  have data : ClippedMomentData (r := r) f c S M4 M6 Cn (z ^ 2 * S ^ 2) :=
    ⟨M40.le, M60.le, Cn0.le, by simpa only [Nat.reduceAdd, even4] using four,
      six, nrm, ap⟩
  have moment : 5 * (r : ℝ) * avg x.n m (fun σ => (f.cut σ : ℝ) ^ 16) ≤ A * S ^ 16 := by
    simp only [Nat.reduceAdd, even16] at sixteen
    calc
      _ ≤ (5 * (r : ℝ)) * (M16 * S ^ 16) :=
        mul_le_mul_of_nonneg_left sixteen (by positivity)
      _ ≤ _ := by rw [← mul_assoc]; gcongr
  have designated {k : ℕ} {N : ℝ} (N0 : 0 < N) (hk : (k : ℝ) ≤ A * x.h * N) :
      (k : ℝ) / N * normSq c ≤ A ^ 2 := by
    have density : (k : ℝ) / N ≤ A * x.h := (div_le_iff₀ N0).mpr hk
    have cn0 : 0 ≤ normSq c := by unfold normSq; positivity
    calc
      _ ≤ (A * x.h) * (A * S ^ 2) := mul_le_mul density cBig cn0 (by positivity)
      _ = A ^ 2 * (x.h * S ^ 2) := by ring
      _ ≤ _ := mul_le_of_le_one_right (sq_nonneg A) scale
  have Vi := designated cut.m0' ((by exact_mod_cast Nat.sub_le x.t 1 : ((x.t - 1 : ℕ) : ℝ) ≤ x.t).trans long.ht)
  have Vo := designated (show 0 < ((x.n - m : ℕ) : ℝ) by exact_mod_cast cut.N0) (show
      ((x.u + x.t - 1 : ℕ) : ℝ) ≤ A * x.h * ((x.n - m : ℕ) : ℝ) from
    (by exact_mod_cast (by omega : x.u + x.t - 1 ≤ x.t + x.u) :
      ((x.u + x.t - 1 : ℕ) : ℝ) ≤ (x.t : ℝ) + x.u).trans long.hu)
  obtain ⟨rare, wt⟩ := input x K₀ m K η ((le_max_left _ _).trans ((le_max_right _ _).trans tR))
    hl hw hn (gR.trans ((min_le_right _ _).trans (min_le_left _ _))) cut cross
  have rare' : avg x.n m (fun σ =>
      if |(f.cut σ : ℝ) / P - lin c (chain m x.d σ K) / P| ≤ 3 * ((r : ℝ) - 1) * δ
      then 0 else 1) ≤ E4 / P ^ 6 := by
    simpa only [residual_indicator] using rare
  have wt' : clippedWeightMoment f c (lam r x.n m) C₁ ≤ M := by
    unfold clippedWeightMoment Curved.moment Curved.weight
    exact wt
  have den : normSq c / m ≤ qmax := by
    have sq : (S / P) ^ 2 ≤ q := by
      have h := pow_le_pow_left₀ (by positivity : 0 ≤ S / P) sp 2
      nlinarith only [h, mul_le_of_le_one_left q0.le q1]
    have qQ : q ≤ qmax / (1 + A) :=
      (min_le_left _ _).trans ((min_le_left _ _).trans (min_le_right _ _))
    have g := (le_div_iff₀ (by positivity : 0 < 1 + A)).mp qQ
    calc
      _ ≤ A * (S / P) ^ 2 := by rw [div_pow, P2, ← mul_div_assoc]; gcongr
      _ ≤ A * q := by gcongr
      _ ≤ qmax := by nlinarith only [g, q0]
  have δ2 : 2 * δ ≤ 1 := by
    have h := mul_le_mul_of_nonneg_right (show 2 ≤ 8 * ((r : ℝ) - 1) by linarith) δ0.le
    linarith only [h, band]
  have δ3 : 3 * ((r : ℝ) - 1) * δ ≤ 1 := by
    nlinarith only [band, mul_nonneg (show 0 ≤ (r : ℝ) - 1 by linarith) δ0.le]
  have width : (((r - 1) * L : ℕ) : ℝ) ≤ P ^ 2 := by
    rw [P2]
    exact fit.trans (div_le_self cut.m0'.le (by nlinarith only [rf]))
  have cap := pin_cap_at_cut cut ht2
  have exz : (P + ((r - 1) * L : ℕ)) * ((4 * (m : ℝ)) * ε) ≤ z := by
    have hwidth : P + ((r - 1) * L : ℕ) ≤ 2 * P ^ 2 := by
      nlinarith only [width, mul_nonneg (sub_nonneg.mpr P1) P0.le]
    have e := composition_exponential_power a0 (show 0 ≤ 4 * Mex by positivity) P0 4
    have qp : J * (1 / P) ≤ z := by
      have b : q ≤ z / (1 + J) := min_le_right _ _
      have h := (le_div_iff₀ (by positivity : 0 < 1 + J)).mp b
      have j := mul_le_mul_of_nonneg_left pi J0
      nlinarith only [j, h, q0]
    calc
      _ ≤ (2 * P ^ 2) * ((4 * (m : ℝ)) * ε) := by gcongr
      _ = 2 * (P ^ 4 * ((4 * Mex) * Real.exp (-a * P))) := by rw [← P2]; dsimp [ε]; ring
      _ ≤ _ := by
        have e' := mul_le_mul_of_nonneg_left e (by norm_num : (0 : ℝ) ≤ 2)
        exact (e'.trans_eq (by dsimp [J]; norm_num; ring)).trans qp
  have err := error c cut.m0' S1 h0 z0.le z1 (sp.trans qz) (hs.trans qz) (pi.trans qz) cBig
    cut.lam_ge cut.lam_le (show 0 ≤ (4 * (m : ℝ)) * ε by dsimp [ε]; positivity) exz
  have main := apply_finite long f ht2 A₀A den cut.m0 cut.lam_ge cut.lam_le δ2 δ3 repS (card_range 2)
    moment exc data Vi Vo E40.le (show 0 < τ * S ^ 2 by positivity)
    (show 0 ≤ ε by dsimp [ε]; positivity) cap wt' rare' p G hG large
  have mean : chainTestAvg f c (scalarGaussian r (2 * lam r x.n m * (((r : ℝ) - 1) / r))) =
      (curvedCutMeans cut f c).2 := by
    have gaussian (y : ℝ) :
        scalarGaussian r (2 * lam r x.n m * (((r : ℝ) - 1) / r)) y =
          Real.exp (-2 * lam r x.n m * y ^ 2) := by
      unfold scalarGaussian
      congr 1
      field_simp [r0.ne', (show (r : ℝ) - 1 ≠ 0 by linarith only [rf])]
    simp only [chainTestAvg, curvedCutMeans, gaussian]
  rw [mean] at main
  have B1 : 1 ≤ 1 + x.h * S ^ 2 := by
    linarith only [mul_nonneg h0 (sq_nonneg S)]
  exact main.trans (add_le_add (le_refl (Cclip * δ))
    (err.trans (Dz.trans (le_mul_of_one_le_right θ0.le B1))))

end Last.Signs
