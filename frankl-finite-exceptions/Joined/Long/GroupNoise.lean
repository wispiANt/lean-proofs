module

public import Joined.Long.FactorTraversal
public import Joined.RoundingBoxNoiseRate
public import Joined.RoundingTerminalResidual

@[expose] public section

/-! The noise of one group of fields at an arbitrary stop, for any split. The proof follows
`rounding_actual_noise_limit` of ranks, which is stated for the ordinary law. -/

open Finset Window WindowRanks
open scoped BigOperators

namespace WindowLong

/-- Upper bound for the mean square noise error of one group. `e` is the normalized central
error and `q = R²/K`. -/
noncomputable def noiseBudget (C κ c₁ e q : ℝ) : ℝ :=
  96 * ((4 * (∑' j : ℕ, (2 * (j : ℝ)) * (Real.sqrt (1 / (1 + κ/2)))^j)) * C +
      4 * Real.sqrt (4 * C)) *
    Real.sqrt (4 * (e + (256 * (1/κ + 1/(κ * c₁)) * C^2 + 8 * C * (1 + 1/c₁)) * q)) +
  3072 * C * ((1 + 1/c₁) * q)

set_option maxHeartbeats 1600000 in
theorem group_noise {a : Parameters} {b : Split a} {M : ℕ} {L : ℤ} {W : ℕ}
    {R κ c₁ C S : ℝ} (f : PrivateRankTests b M L) (hf : f.Valid) (hb : BoxRoom b W R κ c₁)
    (hκ : 0 < κ) (hc₁ : 0 < c₁) (hC : 0 ≤ C) (hS : 1 ≤ S) (hSR : S ≤ R)
    {J : ℕ} (G : Fin J → HiddenField a) (hG1 : ∀ j X, |(G j).test X| ≤ 1)
    (hroom : ∀ j, FieldRoom b (G j) κ R) (hdev : ∑ j, (G j).deviation b ≤ C * S)
    (hcut : ∀ o u, |f.cutoff o u| ≤ (W : ℤ)) (β : ℝ) (v : Fin a.n → ℝ)
    (hv : CenteredOnParts b v) (hcoef : ∑ x, (v x)^2 ≤ C * (a.r : ℝ) * S^2)
    (hrI : (a.r : ℝ) * ((b.K : ℝ) / b.m) ≤ 2) (hrO : (a.r : ℝ) * ((b.g : ℝ) / b.N) ≤ 2) :
    let Φ (X : Row a.n) := ∑ j, (G j).value b X
    let Z (o : ChainOrders b) := score v ((chainOfOrders o).row 0)
    let E (o σ : ChainOrders b) (u : Fin f.count) :=
      let o' := pairRoundingRelabel o σ
      let s := max (f.cutoff o u) (f.cutoff o' u)
      Φ ((chainOfOrders o').row s) - Φ ((chainOfOrders o).row s) - (Z o' - Z o)
    (∑ x : PairRoundingOutcome b f.count, pairRoundingOutcomeWeight f (1/(((4 : ℕ) : ℝ)*S^2)) x *
      (E x.1 x.2.2.1 x.2.2.2)^2) ≤
      noiseBudget C κ c₁ ((𝔼 o : ChainOrders b,
        (Φ ((chainOfOrders o).row 0) - β - Z o)^2) / S^2) (R^2 / b.K) := by
  classical
  intro Φ Z E
  set q := R^2 / (b.K : ℝ) with hq
  set e := (𝔼 o : ChainOrders b, (Φ ((chainOfOrders o).row 0) - β - Z o)^2) / S^2 with he
  let H := 4*(∑' j : ℕ, (2*(j : ℝ))*(Real.sqrt (1/(1+κ/2)))^j)
  let Q := H*C+4*Real.sqrt (4*C)
  let Lc := 256*(1/κ+1/(κ*c₁))*C^2+8*C*(1+1/c₁)
  have hLc : 0 ≤ Lc := by unfold Lc; positivity
  have hSI : 0 < S := by linarith
  have hm := hb.m_le
  have hI := hb.inside
  have hO := hb.outside
  have hin := hb.inner
  have hWp : (W : ℝ) ≤ R^2 := hb.W_le.trans (by nlinarith only [hS, hSR])
  have hK' : (0 : ℝ) < b.K := by exact_mod_cast hb.K_pos
  have hG' : (0 : ℝ) < b.g := by exact_mod_cast hb.g_pos
  have hI' : (0 : ℝ) < b.m := by exact_mod_cast (show 0 < b.m by omega)
  have hO' : (0 : ℝ) < b.N := by exact_mod_cast (show 0 < b.N by omega)
  have hq0 : 0 ≤ q := by positivity
  have hWidthI : (W : ℝ)/(b.K : ℝ) ≤ q := div_le_div_of_nonneg_right hWp hK'.le
  have hWidthO : (W : ℝ)/(b.g : ℝ) ≤ (1/c₁)*q := by
    refine (div_le_div_of_nonneg_left (Nat.cast_nonneg (α := ℝ) W) (mul_pos hc₁ hK')
      hb.gap).trans ((div_le_div_of_nonneg_right hWp (mul_pos hc₁ hK').le).trans_eq ?_)
    rw [hq]; field_simp
  let d₁ (x : Fin b.m) := v (rankPairInside b hm x)
  let d₂ (x : Fin b.N) := v (rankPairOutside b hm x)
  let r := roundingTerminalResidual b hm G W β d₁ d₂
  let A := Real.sqrt (𝔼 V ∈ slice b.N (b.g+W), 𝔼 U ∈ slice b.m (b.K+W), (r U V)^2)
  have hEnI : (∑ x, (d₁ x)^2) ≤ C*(a.r : ℝ)*S^2 := by
    have hMap : (univ : Row b.m).map (rankPairInside b hm) = initialSegment a.n b.m :=
      map_orderEmbOfFin_univ _ _
    rw [show (∑ x, (d₁ x)^2) = ∑ x ∈ initialSegment a.n b.m, (v x)^2 by rw [← hMap,sum_map]]
    exact (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => sq_nonneg _)).trans hcoef
  have hEnO : (∑ x, (d₂ x)^2) ≤ C*(a.r : ℝ)*S^2 := by
    have hMap : (univ : Row b.N).map (rankPairOutside b hm) = (initialSegment a.n b.m)ᶜ :=
      map_orderEmbOfFin_univ _ _
    rw [show (∑ x, (d₂ x)^2) = ∑ x ∈ (initialSegment a.n b.m)ᶜ, (v x)^2 by rw [← hMap,sum_map]]
    exact (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => sq_nonneg _)).trans hcoef
  have hTerm := rounding_terminal_residual_norm b hm G W R κ hκ hb.W_le
    (by omega) (by omega) ⟨by omega,by omega⟩ hI hO hb.margin hG1 hroom β v hv
  have hOrder : (𝔼 o : ChainOrders b,
      (r (orderedPrefix o.1 (b.K+W)) (orderedPrefix o.2 (b.g+W)))^2) =
      𝔼 V ∈ slice b.N (b.g+W), 𝔼 U ∈ slice b.m (b.K+W), (r U V)^2 := by
    rw [← univ_product_univ,expect_product]
    dsimp only [Prod.fst,Prod.snd]
    rw [rounding_product_prefix_expectation (show b.K+W ≤ b.m by omega)
      (show b.g+W ≤ b.N by omega) (fun U V => (r U V)^2),
      slice_point_product_expectation (fun U V => (r U V)^2),expect_comm]
  change (𝔼 o : ChainOrders b,
    (r (orderedPrefix o.1 (b.K+W)) (orderedPrefix o.2 (b.g+W)))^2) ≤ _ at hTerm
  rw [hOrder] at hTerm
  have hA₀ : 0 ≤ A := Real.sqrt_nonneg _
  have hAS : A/S ≤ Real.sqrt (4*(e+Lc*q)) := by
    let Hs := 2*((2*(W : ℝ))/(κ*(b.K : ℝ))+(2*(W : ℝ))/(κ*(b.g : ℝ)))
    let D₀ := ∑ j, (G j).deviation b
    have hSq : A^2 ≤ 4*(e*S^2+64*Hs*D₀^2+
        (4*(W : ℝ)/b.m)*(∑ x, (d₁ x)^2)+(4*(W : ℝ)/b.N)*(∑ x, (d₂ x)^2)) := by
      unfold A
      rw [Real.sq_sqrt (expect_nonneg fun _ _ => expect_nonneg fun _ _ => sq_nonneg _),
        he, div_mul_cancel₀ _ (sq_pos_of_pos hSI).ne']
      exact hTerm
    have hHs : 64*Hs*D₀^2 ≤ (256*(1/κ+1/(κ*c₁))*C^2*q)*S^2 := by
      have hRaw : 64*Hs ≤ 256*(1/κ+1/(κ*c₁))*q := by
        unfold Hs
        have hh := add_le_add (mul_le_mul_of_nonneg_left hWidthI (show 0 ≤ 256/κ by positivity))
          (mul_le_mul_of_nonneg_left hWidthO (show 0 ≤ 256/κ by positivity))
        convert hh using 1 <;> field_simp <;> ring
      have hD₀ : 0 ≤ D₀ := sum_nonneg fun _ _ => Real.sqrt_nonneg _
      have HH := mul_le_mul hRaw (pow_le_pow_left₀ hD₀ hdev 2) (sq_nonneg _)
        (show 0 ≤ 256*(1/κ+1/(κ*c₁))*q by positivity)
      convert HH using 1 <;> ring
    have hRatio (n t : ℕ) (hn : 0 < (n : ℝ)) (ht : 0 < (t : ℝ)) (d : Fin n → ℝ)
        (hd : (∑ x, (d x)^2) ≤ C*(a.r : ℝ)*S^2)
        (hR : (a.r : ℝ)*((t : ℝ)/n) ≤ 2) :
        (4*(W : ℝ)/(n : ℝ))*(∑ x, (d x)^2) ≤ (8*C*((W : ℝ)/t))*S^2 := by
      refine (mul_le_mul_of_nonneg_left hd (by positivity)).trans ?_
      have HH := mul_le_mul_of_nonneg_left hR
        (show 0 ≤ 4*C*((W : ℝ)/t)*S^2 by positivity)
      convert HH using 1 <;> field_simp <;> ring
    have hLI := (hRatio b.m b.K hI' hK' d₁ hEnI hrI).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hWidthI
        (show 0 ≤ 8*C by positivity)) (sq_nonneg _))
    have hLO := (hRatio b.N b.g hO' hG' d₂ hEnO hrO).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hWidthO
        (show 0 ≤ 8*C by positivity)) (sq_nonneg _))
    have hFinal : A^2 ≤ (4*(e+Lc*q))*S^2 := by
      unfold Lc; nlinarith only [hSq,hHs,hLI,hLO]
    have hDiv : (A/S)^2 ≤ 4*(e+Lc*q) := by
      rw [div_pow]
      exact (div_le_iff₀ (sq_pos_of_pos hSI)).mpr hFinal
    exact (Real.sqrt_sq (div_nonneg hA₀ hSI.le)).symm.le.trans (Real.sqrt_le_sqrt hDiv)
  have hRateBox := rounding_box_noise_rate f hf hm G W R κ S hκ hS hb.W_le
    ⟨by omega,by omega⟩ hI hO hb.margin hG1 hroom hcut β v hv C hC hdev hcoef hrI hrO
  refine hRateBox.trans ?_
  unfold noiseBudget
  have hQ : 0 ≤ Q := by unfold Q H; positivity
  have HH := mul_le_mul_of_nonneg_left hAS (show 0 ≤ 96*Q by positivity)
  have H₁ := mul_le_mul_of_nonneg_left (add_le_add hWidthI hWidthO) (show 0 ≤ 3072*C by positivity)
  refine add_le_add HH (H₁.trans_eq (by ring))

end WindowLong
