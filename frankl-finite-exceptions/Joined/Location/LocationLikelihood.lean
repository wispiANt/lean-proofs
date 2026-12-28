module

public import Joined.Location.LocationCentralData
public import Joined.Location.RankFeasibility
public import Joined.Location.ScaledLikelihood

@[expose] public section

namespace Window.Location

open Finset Filter
open scoped Topology

set_option maxHeartbeats 1500000 in
/-- The relative rank likelihood estimate (20.2) for the original
and auxiliary widths, uniformly on the common central band. -/
theorem location_central_likelihood {s : Sequence} (hs : s.Base) (hCase : LocationCase s)
    {K h : ℕ → ℕ} (hLoc : LocationWidths s K) (B : ℝ) (hB : 0 ≤ B)
    (hh : ∀ᶠ i in atTop, h i ≤ (s.params i).t ∧
      (((s.params i).t-h i:ℕ):ℝ)/(s.params i).r ≤ B) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ i in atTop,
      let a := s.params i
      let b := Split.pure a (K i)
      let b' := Split.pure (auxiliaryParameters a (h i)) (K i)
      ∀ j : ℤ, |(j:ℝ)| ≤ b.P*Real.log b.P →
        |b.W j/b'.W j-1| ≤ C*a.lam*(a.lam+|(j:ℝ)|)/(K i:ℝ) := by
  have hH := hh.mono fun _ hi => hi.1
  obtain ⟨C,hC,hGeo⟩ := central_likelihood_geometry hs hCase hLoc hH
  obtain ⟨c,D₀,hc,hD₀,hComp⟩ := location_rank_comparison hs hCase hLoc
  let D := 3+3*B+B^2
  let c₁ := 3*D+2*(100*C*D+(4*C^2+200*C)*D)
  let c₂ := 2*(C+(4*C^2+200*C))
  have hD : 0 < D := by dsimp [D]; positivity
  have hc₁ : 0 < c₁ := by dsimp [c₁]; positivity
  have hc₂ : 0 < c₂ := by dsimp [c₂]; positivity
  refine ⟨c₁+c₂,add_pos hc₁ hc₂,?_⟩
  let P (i : ℕ) := (Split.pure (s.params i) (K i)).P
  have hP : Tendsto P atTop atTop :=
    Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop.comp (location_rank_tendsto hs hCase hLoc))
  have hExp := log_square_tail_littleO P hP (1/32) 2 (by norm_num)
  obtain ⟨hBand,hProd⟩ := location_band_scale hs hCase hLoc
  let Cn := D+100*C*D+(4*C^2+200*C)*D
  have hK := location_rank_tendsto hs hCase hLoc
  have hProd' : Tendsto (fun i => (2*C)*(((s.params i).lam/(K i:ℝ))*
    (locationBandRadius (K i):ℝ))) atTop (𝓝 0) := by
    simpa only [mul_zero] using hProd.const_mul (2*C)
  have hNorm : Tendsto (fun i => Cn*((s.params i).lam^2/(K i:ℝ))) atTop (𝓝 0) := by
    simpa only [mul_zero] using (location_lambda_sq_div_rank hs hCase hLoc).const_mul Cn
  filter_upwards [hGeo,hComp,location_central_rank_data hs hCase hLoc B hB hh,
    central_likelihood_ranks hs hCase hLoc hH,hH,hBand,
    hK.eventually_gt_atTop 0, hP.eventually_ge_atTop 1,
    hProd.eventually_lt_const zero_lt_one,hProd'.eventually_lt_const zero_lt_one,
    hNorm.eventually_lt_const (by norm_num : (0:ℝ) < 1/4),
    hExp.bound (show 0 < D/20000 by positivity), hLoc.1,
    hs.2.1.eventually_ge_atTop 8] with
    i hg hc' hdata hranks hh' hBand' hk hp hprod hprod' hnorm hexp hL hR
  dsimp only
  let a := s.params i
  let a' := auxiliaryParameters a (h i)
  let b := Split.pure a (K i)
  let b' := Split.pure a' (K i)
  let J := locationBandRadius (K i)
  let E := 2*Real.exp (-(1/32:ℝ)*(Real.log (P i))^2)
  let m₁ := (a.r:ℝ)*b.K/4
  let m₂ := (a.r:ℝ)*b.g/4
  have hl : (1/100:ℝ) ≤ a.lam := Sequence.lambda_lower hs i
  have hk' : (0:ℝ) < K i := by exact_mod_cast hk
  have hP' := zero_lt_one.trans_le hp
  have hP₂ : (P i)^2 = (K i:ℝ) := Real.sq_sqrt (by positivity)
  have hQ : 0 ≤ (P i)*Real.log (P i) := mul_nonneg hP'.le (Real.log_nonneg hp)
  have hr : (8:ℝ) ≤ a.r := by exact_mod_cast hR
  have hG : (K i:ℝ)/3 ≤ (b.g:ℝ) := hc'.2.2.1
  have hK₁ : (K i:ℝ)/2 ≤ m₁ := by
    change (K i:ℝ)/2 ≤ (a.r:ℝ)*(K i:ℝ)/4
    nlinarith only [mul_nonneg hk'.le (show 0 ≤ (a.r:ℝ)-8 by linarith)]
  have hK₂ : (K i:ℝ)/2 ≤ m₂ := by
    change (K i:ℝ)/2 ≤ (a.r:ℝ)*b.g/4
    have hg' : 0 ≤ (b.g:ℝ) := by positivity
    nlinarith only [hG,mul_nonneg hg' (show 0 ≤ (a.r:ℝ)-8 by linarith)]
  have hJ₁ : (J:ℝ) ≤ m₁ := by
    exact hBand'.2.trans ((by linarith only [hk'] : (K i:ℝ)/12 ≤ (K i:ℝ)/2).trans hK₁)
  have hJ₂ : (J:ℝ) ≤ m₂ := by
    exact hBand'.2.trans ((by linarith only [hk'] : (K i:ℝ)/12 ≤ (K i:ℝ)/2).trans hK₂)
  have hIn (j : ℤ) (hj : |j| ≤ J) : |(j:ℝ)| ≤ min ((K i:ℝ)/4) ((b.g:ℝ)/4) := by
    have hj' : |(j:ℝ)| ≤ J := by exact_mod_cast hj
    exact hj'.trans (hBand'.2.trans (le_min (by linarith only [hk']) (by linarith only [hG])))
  have hRanks (j : ℤ) (hj : |j| ≤ J) : (b.rank j).Nonempty ∧ (b'.rank j).Nonempty := hranks j (hIn j hj)
  have hBases (j : ℤ) (hj : |j| ≤ J) : m₁ ≤ (b'.m:ℝ)-b'.K-j ∧ m₂ ≤ (b.N:ℝ)-b.g+j+1 :=
    hg.2.2.2.2.2 j (hIn j hj)
  have hN : a.n ≤ a'.n := by
    have hu := (hs.1 i).2.2.1
    change a.n ≤ a.r*a.d
    exact_mod_cast sub_nonneg.mp hu
  have hM : b.m ≤ a.n := hL.2.le
  have hM' : b'.m ≤ a'.n := (hg.2.2.1.trans hM).trans hN
  have hD₁ : B+1 ≤ D := by dsimp [D]; nlinarith only [hB,sq_nonneg B]
  have hD₂ : 2+2*B+B^2 ≤ D := by dsimp [D]; linarith
  have hE : 0 ≤ E := by dsimp [E]; positivity
  have hE₁ : E ≤ D*(a.lam^2/(K i:ℝ)) := by
    simp only [Real.norm_eq_abs] at hexp
    rw [abs_of_nonneg (Real.exp_pos _).le,abs_of_nonneg (Real.rpow_nonneg hP'.le _),
      Real.rpow_neg hP'.le,Real.rpow_ofNat,hP₂] at hexp
    have hx : (1/100:ℝ)^2 ≤ a.lam^2 := (sq_le_sq₀ (by norm_num) (by linarith)).2 hl
    have h1 := mul_le_mul_of_nonneg_right hx (show 0 ≤ D/(K i:ℝ) by positivity)
    dsimp [E]
    calc
      _ ≤ 2*(D/20000*(K i:ℝ)⁻¹) := mul_le_mul_of_nonneg_left hexp (by norm_num)
      _ = (1/100:ℝ)^2*(D/(K i:ℝ)) := by ring
      _ ≤ _ := h1.trans_eq (by ring)
  have hScaled := hypergeometric_likelihood_at_scale b b' (rfl : a.d = a'.d) (rfl : b.K = b'.K)
    hM hM' hL.1 hBand'.1 m₁ m₂ E (K i:ℝ) a.lam C D hg.1 hg.2.1 hE hk' hl hC hD.le
    hg.2.2.1 hg.2.2.2.1 hJ₁ hJ₂ hprod.le hK₁ hK₂ hRanks hBases hdata.1 hdata.2.1 hE₁
    (hdata.2.2.1.trans hD₁)
    (hdata.2.2.2.trans (mul_le_mul_of_nonneg_right hD₂ hk'.le))
    hg.2.2.2.2.1 (by
      change 2*C*(a.lam/(K i:ℝ)*J) < 1 at hprod'
      convert hprod'.le using 1 <;> dsimp [J] <;> ring)
    hnorm.le
  intro j hj
  have hjS : j ∈ rankBand J := (rank_cast_abs_floor hQ j).2 hj
  have hn₁ : 0 ≤ a.lam^2/(K i:ℝ) := by positivity
  have hn₂ : 0 ≤ a.lam*|(j:ℝ)| /(K i:ℝ) := by positivity
  refine (hScaled j hjS).trans ?_
  change c₁*(a.lam^2/(K i:ℝ))+c₂*(a.lam*|(j:ℝ)| /(K i:ℝ)) ≤ _
  have ha := mul_nonneg hc₂.le hn₁
  have hb := mul_nonneg hc₁.le hn₂
  change _ ≤ (c₁+c₂)*a.lam*(a.lam+|(j:ℝ)|)/(K i:ℝ)
  calc
    _ ≤ (c₁+c₂)*(a.lam^2/(K i:ℝ))+(c₁+c₂)*(a.lam*|(j:ℝ)|/(K i:ℝ)) := by
      rw [add_mul,add_mul]
      linarith only [ha,hb]
    _ = _ := by ring

end Window.Location
