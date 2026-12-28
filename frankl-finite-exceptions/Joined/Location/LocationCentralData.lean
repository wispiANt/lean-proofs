module

public import Joined.Location.LocationBandScale
public import Joined.Location.PrecisionBandMoments

@[expose] public section

namespace Window.Location

open Finset Filter LastTools
open scoped Topology

set_option maxHeartbeats 1200000 in
/-- The auxiliary parameters give a bounded signed rank mean, an O(K)
second moment, and superpolynomially small omitted mass. -/
theorem location_central_rank_data {s : Sequence} (hs : s.Base) (hCase : LocationCase s)
    {K h : ℕ → ℕ} (hLoc : LocationWidths s K) (B : ℝ) (hB : 0 ≤ B)
    (hh : ∀ᶠ i in atTop, h i ≤ (s.params i).t ∧
      (((s.params i).t-h i:ℕ):ℝ)/(s.params i).r ≤ B) :
    ∀ᶠ i in atTop,
      let a := s.params i
      let b := Split.pure a (K i)
      let b' := Split.pure (auxiliaryParameters a (h i)) (K i)
      let S := rankBand (locationBandRadius (K i))
      let E := 2*Real.exp (-(1/32:ℝ)*(Real.log b.P)^2)
      |(∑ j ∈ S, b.W j)-1| ≤ E ∧ |(∑ j ∈ S, b'.W j)-1| ≤ E ∧
      |∑ j ∈ S, b'.W j*(j:ℝ)| ≤ B+1 ∧
      (∑ j ∈ S, b'.W j*(j:ℝ)^2) ≤ (2+2*B+B^2)*(K i:ℝ) := by
  let P (i : ℕ) := (Split.pure (s.params i) (K i)).P
  let C := 2+2*B+B^2
  have hC : 0 < C := by dsimp [C]; positivity
  have hK := location_rank_tendsto hs hCase hLoc
  have hP : Tendsto P atTop atTop :=
    Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop.comp hK)
  have hE := log_square_tail_littleO P hP (1/32) 2 (by norm_num)
  have hSmall := hE.bound (show 0 < (1:ℝ)/(2*C) by positivity)
  have htails := location_rank_tail_bounds hs hCase hLoc (hh.mono fun i h => h.1)
  filter_upwards [htails,hh,hLoc.1,hK.eventually_ge_atTop 1,hP.eventually_ge_atTop 1,hSmall] with
    i hT hH hLoc' hK₀ hP₁ hS
  let a := s.params i
  let a' := auxiliaryParameters a (h i)
  let b := Split.pure a (K i)
  let b' := Split.pure a' (K i)
  let q := P i*Real.log (P i)
  let E := 2*Real.exp (-(1/32:ℝ)*(Real.log (P i))^2)
  have hE' : 0 ≤ E := by dsimp [E]; positivity
  have hB' : (K i:ℝ) ≥ 1 := by exact_mod_cast hK₀
  have hP' := zero_lt_one.trans_le hP₁
  have hP₂ : (P i)^2 = (K i:ℝ) := Real.sq_sqrt (by positivity)
  have hQ : 0 ≤ q := mul_nonneg hP'.le (Real.log_nonneg hP₁)
  have hV : a.Valid := (hs.1 i).1
  have hr : 0 < a.r := lt_of_lt_of_le (by decide : 0 < 3) hV.1
  have hd : 0 < a.d := hK₀.trans hLoc'.1
  have hn : a.n ≤ a'.n := by
    have hu : 0 ≤ a.u := (hs.1 i).2.2.1
    change a.n ≤ a.r*a.d
    exact_mod_cast sub_nonneg.mp hu
  have htd := hV.2.2
  have htd₁ := hV.2.1
  have hN : 2 ≤ a'.n := by omega
  have hd₁ : a.d ≤ a.n := by omega
  have hd₂ : a'.d ≤ a'.n := hd₁.trans hn
  have hM : b'.m ≤ a'.n := by
    change width a' (K i) ≤ a'.n
    rw [show width a' (K i) = width a (K i)-h i from auxiliary_width_eq a _ _ hH.1]
    exact ((Nat.sub_le _ _).trans hLoc'.2.le).trans hn
  have hAux : a'.p*b'.m = (K i:ℝ)+((a.t-h i:ℕ):ℝ)/a.r :=
    auxiliary_prefix_mean a (K i) (h i) hr hd
  let z := ((a.t-h i:ℕ):ℝ)/a.r
  have hz : 0 ≤ z := by dsimp [z]; positivity
  have hz₁ : z ≤ B := hH.2
  have hAux' : a'.p*b'.m-b'.K = z := by
    rw [hAux,show b'.K = K i from rfl]; dsimp [z]; ring
  change sprob _ _ _ ≤ E ∧ sprob _ _ _ ≤ E at hT
  have hMass := rank_band_mass_error b hd₁ hQ
  have hMass' := rank_band_mass_error b' hd₂ hQ
  have hBounds := precision_band_moments b' hN hd₂ hM hQ E hE' hT.2
  dsimp only at hBounds
  have hVar : 2*a'.p*b'.m+(a'.p*b'.m-b'.K)^2 ≤ C*(K i:ℝ) := by
    rw [hAux',mul_assoc,hAux]
    change 2*((K i:ℝ)+z)+z^2 ≤ C*(K i:ℝ)
    dsimp [C]
    nlinarith only [hz₁,(sq_le_sq₀ hz hB).2 hz₁,
      mul_nonneg (show 0 ≤ 2*B+B^2 by positivity) (show 0 ≤ (K i:ℝ)-1 by linarith)]
  have hSmall' : E*(C*(K i:ℝ)) ≤ 1 := by
    simp only [Real.norm_eq_abs] at hS
    change |Real.exp (-(1/32:ℝ)*(Real.log (P i))^2)| ≤ _ at hS
    rw [abs_of_nonneg (Real.exp_pos _).le,abs_of_nonneg (Real.rpow_nonneg hP'.le _),
      Real.rpow_neg hP'.le,Real.rpow_ofNat,hP₂] at hS
    have hh := mul_le_mul_of_nonneg_right hS (show 0 ≤ 2*C*(K i:ℝ) by positivity)
    have he : 1/(2*C)*(K i:ℝ)⁻¹*(2*C*(K i:ℝ)) = 1 := by field_simp
    dsimp [E]
    nlinarith only [he,hh]
  have hMean : |∑ j ∈ rankBand ⌊q⌋₊, b'.W j*(j:ℝ)| ≤ B+1 := by
    rw [hAux',abs_of_nonneg hz] at hBounds
    refine hBounds.1.trans (add_le_add hz₁ ?_)
    rw [← Real.sqrt_one]
    have hv := (mul_le_mul_of_nonneg_left hVar hE').trans hSmall'
    rw [hAux'] at hv
    exact Real.sqrt_le_sqrt hv
  exact ⟨hMass.trans_le hT.1,hMass'.trans_le hT.2,hMean,hBounds.2.trans hVar⟩

end Window.Location
