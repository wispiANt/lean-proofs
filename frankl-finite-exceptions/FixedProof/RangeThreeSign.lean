module

public import FixedProof.RangeThreeUniformScales
public import FixedProof.SignAtCut
public import FixedProof.SignUniformUpper
public import FixedProof.Lemma44InRangeThree
public import FixedProof.LocationNormalize

@[expose] public section

open Finset
open scoped BigOperators Classical

namespace Last.Signs

/-- Uniform lower bounds for the signed mean on either side, with
the margin specified before the clipping threshold. -/
def RangeThreeSignedSets (r : ℕ) (ξ : ℝ) : Prop :=
  ∃ δ₁ : ℝ, 0 < δ₁ ∧ ∀ δ₀ : ℝ, 0 < δ₀ → δ₀ ≤ δ₁ →
  ∀ margin τ : ℝ, 0 < margin → 0 < τ →
    ∃ β : ℝ, 0 < β ∧ RangeThreeUniform r ξ (fun x m K _ _ =>
      let S : ℝ := transition r m x.d K x.F δ₀
      let c := normalizedScore m (Locate.dir x.d (ind x.F))
      x.h * S ^ 2 ≤ β →
      (∀ G ⊆ inside x.n m, τ * S ^ 2 ≤ (G.card : ℝ) →
        -margin * G.card ≤ ∑ i ∈ G, Sc.ysign m c i) ∧
      (∀ G ⊆ (inside x.n m)ᶜ, τ * S ^ 2 ≤ (G.card : ℝ) →
        -margin * G.card ≤ ∑ i ∈ G, Sc.ysign m c i))

set_option maxHeartbeats 1400000 in
/-- Choose the clipping and curvature tolerances from the desired signed margin. -/
theorem range_three_sign_of_uniform_readout {r : ℕ} (hr : 3 ≤ r) {ξ : ℝ}
    (ξ0 : 0 < ξ) (ξ1 : ξ ≤ 1) (readout : RangeThreePrescribedComparison r ξ)
    (uniformUpper : RangeThreeSignUniformUpper r ξ) : RangeThreeSignedSets r ξ := by
  obtain ⟨δc, κ, δc0, κ0, κ1, cmp⟩ := readout
  obtain ⟨δu, δu0, upper⟩ := uniformUpper
  obtain ⟨δl, δl0, lower⟩ := range_three_cutoff_lower hr ξ0 ξ1
  obtain ⟨M, δm, M0, δm0, second⟩ := range_three_cutoff_moments hr ξ0 ξ1 1
  obtain ⟨A₀, Td, γd, A₀0, γd0, dir⟩ := normalized_location_scores hr ξ0 ξ1
  obtain ⟨γf, γf0, geom⟩ := long_clip_at_cut hr
  have rf : (3 : ℝ) ≤ r := by exact_mod_cast hr
  have r0 : (0 : ℝ) < r := by linarith only [rf]
  have v0 : 0 < v r := v_pos rf
  let A := A₀ + 2 * (r : ℝ)
  have A0 : 0 < A := by dsimp [A]; positivity
  let δ₁ := min (min δc δu) (min δl δm)
  refine ⟨δ₁, lt_min (lt_min δc0 δu0) (lt_min δl0 δm0), ?_⟩
  intro δ₀ δ00 δbase margin τ margin0 τ0
  have baseL := δbase.trans (min_le_left _ _)
  have baseR := δbase.trans (min_le_right _ _)
  obtain ⟨C, C0, compare⟩ := cmp δ₀ δ00 (baseL.trans (min_le_left _ _)) τ τ0
  let a := (1 - κ) * margin / 8
  have a0 : 0 < a := by dsimp [a]; exact div_pos (mul_pos (sub_pos.mpr κ1) margin0) (by norm_num)
  let δ := min (1 / (8 * ((r : ℝ) - 1))) (a / C)
  let β := min 1 (a / (1 + 2 * A ^ 2 + (r : ℝ) * M / v r))
  have r1 : 0 < (r : ℝ) - 1 := by linarith only [rf]
  have δ0 : 0 < δ := lt_min (by positivity) (by positivity)
  have β0 : 0 < β := lt_min one_pos (by positivity)
  have band : 8 * ((r : ℝ) - 1) * δ ≤ 1 := by
    have p := (le_div_iff₀ (show 0 < 8 * ((r : ℝ) - 1) by positivity)).mp
      (min_le_left _ _ : δ ≤ 1 / (8 * ((r : ℝ) - 1)))
    linarith only [p, mul_comm δ (8 * ((r : ℝ) - 1))]
  have band4 : 4 * ((r : ℝ) - 1) * δ ≤ 1 := by linarith only [band]
  obtain ⟨Tc, γc, γc0, comparison⟩ := compare δ (a / 2) δ0 band (by positivity)
  obtain ⟨Tu, γu, γu0, uniform⟩ :=
    upper δ₀ δ00 (baseL.trans (min_le_right _ _)) δ a δ0 band a0
  obtain ⟨Tl, γl, γl0, low⟩ :=
    lower δ₀ δ00 (baseR.trans (min_le_left _ _)) (a / (2 * (r : ℝ)))
      (by positivity) δ δ0 band
  obtain ⟨Tm, γm, γm0, moment⟩ := second δ₀ δ00 (baseR.trans (min_le_right _ _))
  obtain ⟨Ts, γs, γs0, width⟩ := range_three_uniform_scales hr ξ0 δ00 one_pos le_rfl
  let T := max (max (max Tc Tu) (max Tl Tm)) (max (max Td Ts) 2)
  let γ := min (min (min γc γu) (min γl γm)) (min (min γd γs) γf)
  refine ⟨β, β0, T, γ, lt_min (lt_min (lt_min γc0 γu0) (lt_min γl0 γm0))
    (lt_min (lt_min γd0 γs0) γf0), ?_⟩
  intro x K₀ m K η ht hlog hw hn hη cut S c scale
  have tL := (le_max_left _ _).trans ht
  have tR := (le_max_right _ _).trans ht
  have gL := hη.trans (min_le_left _ _)
  have gR := hη.trans (min_le_right _ _)
  have tc := (le_max_left _ _).trans tL
  have tm := (le_max_right _ _).trans tL
  have gc := gL.trans (min_le_left _ _)
  have gm := gL.trans (min_le_right _ _)
  have td := (le_max_left _ _).trans tR
  have gd := gR.trans (min_le_left _ _)
  have ht₂ : 2 ≤ x.t := by exact_mod_cast ((le_max_right _ _ : (2 : ℝ) ≤ _).trans tR)
  have ⟨_, coords, centre, _, cross, _⟩ := dir x K₀ m K η
    ((le_max_left _ _).trans td) hlog hw hn (gd.trans (min_le_left _ _)) cut
  have ⟨_, frame, _, _⟩ := geom cut (gR.trans (min_le_right _ _))
  have S1 : 1 ≤ S := (width x K₀ m K η ((le_max_right _ _).trans td)
    hlog hw hn (gd.trans (min_le_right _ _)) cut).1
  have S0 : 0 < S := zero_lt_one.trans_le S1
  let L := ⌊(m : ℝ) ^ (3 / 5 : ℝ)⌋₊
  let f := Test.scoreClip r m x.d K L (δ * √(m : ℝ)) c x.F cut.shifted cross
  let leading := (r : ℝ) * (curvedCutMeans cut f c).1
  let weighted := (r : ℝ) * (curvedCutMeans cut f c).2
  let B := 1 + x.h * S ^ 2
  have h0 := cut.hh.le
  have β1 : β ≤ 1 := min_le_left _ _
  have scale1 := scale.trans β1
  have B2 : B ≤ 2 := by dsimp [B]; linarith only [scale1]
  have hβ : x.h ≤ β := by
    have S2 : (1 : ℝ) ≤ S ^ 2 := by nlinarith only [S1, sq_nonneg (S - 1)]
    exact (by simpa only [mul_one] using mul_le_mul_of_nonneg_left S2 h0 : x.h ≤ _).trans scale
  have allowance : β * (1 + 2 * A ^ 2 + (r : ℝ) * M / v r) ≤ a :=
    (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
  have drift : (r : ℝ) * M / v r * β ≤ a := by
    nlinarith only [allowance, mul_nonneg β0.le (show 0 ≤ 1 + 2 * A ^ 2 by positivity)]
  have shift : 2 * A ^ 2 * x.h ≤ a := by
    have h := mul_le_mul_of_nonneg_left hβ (show 0 ≤ 2 * A ^ 2 by positivity)
    nlinarith only [h, allowance, mul_nonneg β0.le (show 0 ≤ 1 + (r : ℝ) * M / v r by positivity)]
  have cutcl : C * δ ≤ a := by
    have h := (le_div_iff₀ C0).mp (min_le_right _ _ : δ ≤ a / C)
    linarith only [h, mul_comm C δ]
  have halfB : (a / 2) * B ≤ a := by nlinarith only [mul_le_mul_of_nonneg_left B2 a0.le]
  have upper' : weighted ≤ a := uniform x K₀ m K η ((le_max_right _ _).trans tc)
    hlog hw hn (gc.trans (min_le_right _ _)) cut scale1 cross
  have comp' := comparison x K₀ m K η ((le_max_left _ _).trans tc)
    hlog hw hn (gc.trans (min_le_left _ _)) cut scale1 cross
  have lower' := low x K₀ m K η ((le_max_left _ _).trans tm)
    hlog hw hn (gm.trans (min_le_left _ _)) cut cross
  have moment' : avg x.n m (fun σ => (f.cut σ : ℝ) ^ 2) ≤ M * S ^ 2 := by
    simpa only [Nat.reduceAdd, sq_abs] using
      (moment x K₀ m K η ((le_max_right _ _).trans tm) hlog hw hn
        (gm.trans (min_le_right _ _)) cut δ δ0.le band4 cross).1
  have lower'' : -(2 * a) ≤ leading := by
    have q := mul_le_mul_of_nonneg_left lower' r0.le
    have driftMoment := mul_le_mul_of_nonneg_left moment' (show 0 ≤ (r : ℝ) * (x.h / v r) by positivity)
    have b := mul_le_mul_of_nonneg_left scale (show 0 ≤ (r : ℝ) * M / v r by positivity)
    have driftScale : (r : ℝ) * (x.h / v r) * (M * S ^ 2) ≤ (r : ℝ) * M / v r * β := by
      calc
        _ = (r : ℝ) * M / v r * (x.h * S ^ 2) := by ring
        _ ≤ _ := b
    have e : (r : ℝ) * (a / (2 * (r : ℝ))) = a / 2 := by field_simp
    change (r : ℝ) * (-(x.h / v r) * avg x.n m (fun σ => (f.cut σ : ℝ) ^ 2) -
      (a / (2 * (r : ℝ))) * B) ≤ leading at q
    calc
      -(2 * a) ≤ -(r * M / v r * β) - (a / 2) * B := by linarith only [drift, halfB]
      _ ≤ -(r * (x.h / v r) * (M * S ^ 2)) - (a / 2) * B := by linarith only [driftScale]
      _ ≤ r * (-(x.h / v r) * avg x.n m (fun σ => (f.cut σ : ℝ) ^ 2) -
          (a / (2 * (r : ℝ))) * B) := by rw [mul_sub, ← mul_assoc _ _ B, e]; linarith only [driftMoment]
      _ ≤ leading := q
  have htS : (x.t : ℝ) ≤ A * x.h * m := by
    apply cut.t_le.trans
    have h := mul_le_mul_of_nonneg_right (show 1 + η ≤ 2 by linarith only [cut.η1])
      (show 0 ≤ (r : ℝ) * x.h by positivity)
    have hh := mul_le_mul_of_nonneg_right (show 2 * (r : ℝ) ≤ A by dsimp [A]; linarith) h0
    exact mul_le_mul_of_nonneg_right (by linarith only [h, hh]) cut.m0'.le
  have huS : (x.t : ℝ) + x.u ≤ A * x.h * (x.n - m : ℕ) := by
    rw [cut.N_cast]
    have hh := mul_le_mul_of_nonneg_right (show 2 * (r : ℝ) ≤ A by dsimp [A]; linarith)
      (mul_nonneg h0 cut.N0'.le)
    exact cut.t_small.2.1.trans (by linarith only [hh])
  apply sign_mean_at_cut cut frame ht₂ centre A0.le
    (fun i => (coords i).trans (by dsimp [A]; linarith only [r0])) htS huS
    (mul_pos τ0 (sq_pos_of_pos S0)) κ0.le κ1 lower'' upper' comp'
  have sh := mul_le_mul_of_nonneg_left shift (sub_pos.mpr κ1).le
  have ka : κ * a ≤ a := mul_le_of_le_one_left a0.le κ1.le
  have oa : (1 - κ) * a ≤ a := mul_le_of_le_one_left a0.le (by linarith only [κ0])
  have scaled : 8 * a = (1 - κ) * margin := by dsimp [a]; ring
  linarith only [cutcl, halfB, sh, ka, oa, scaled, a0]

end Last.Signs

namespace Last

/-- The prescribed comparison implies the signed margin consumed by rounding. -/
theorem range_three_sign_test {r : ℕ} (hr : 3 ≤ r) {ξ : ℝ}
    (ξ0 : 0 < ξ) (ξ1 : ξ ≤ 1) (comparison : Signs.RangeThreePrescribedComparison r ξ) :
    RangeThreeSignTest r ξ := by
  obtain ⟨δ₁, δ₁0, sign⟩ := Signs.range_three_sign_of_uniform_readout hr ξ0 ξ1 comparison
    (Signs.range_three_sign_uniform_upper hr ξ0 ξ1)
  exact ⟨δ₁, δ₁0, fun δ₀ δ₀0 δbound τ τ0 => sign δ₀ δ₀0 δbound (1 / 16) τ (by norm_num) τ0⟩

end Last
