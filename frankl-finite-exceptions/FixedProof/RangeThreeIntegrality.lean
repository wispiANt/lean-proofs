module

public import FixedProof.Proposition64Interfaces
public import FixedProof.RoundNormalizedScore
public import FixedProof.TerminalScoreVariance
public import FixedProof.RangeThreeUniformScales
public import FixedProof.LongClipFraction
public import FixedProof.LongRoomAtCut
public import FixedProof.CompositionCutGeometry
public import FixedProof.RangeThreeCutoffApproximation

@[expose] public section

open Finset
open scoped BigOperators Classical

namespace Last

/-- The central absolute-slack conclusion required of Proposition 60
in the vanishing-scale case. The clipping threshold is fixed before
the finite data. -/
def RangeThreeCentralSlack (r : ℕ) (ξ : ℝ) : Prop :=
  ∃ δ₁ : ℝ, 0 < δ₁ ∧ ∀ δ₀ : ℝ, 0 < δ₀ → δ₀ ≤ δ₁ → ∀ ε : ℝ, 0 < ε →
    ∃ δ β : ℝ, 0 < δ ∧ 8 * ((r : ℝ) - 1) * δ ≤ 1 ∧ 0 < β ∧
    RangeThreeUniform r ξ (fun x m K η cut =>
      let L := ⌊(m : ℝ) ^ (3 / 5 : ℝ)⌋₊
      let S : ℝ := transition r m x.d K x.F δ₀
      let c := normalizedScore m (Locate.dir x.d (ind x.F))
      x.h * S ^ 2 ≤ β →
      ∀ (cross : ∀ i j : Fin x.n, i.val < m → m ≤ j.val → c i - c j ≤ 1),
      let f := Test.scoreClip r m x.d K L (δ * √(m : ℝ)) c x.F cut.shifted cross
      let B := (r - 1) * L
      let e := (x.d : ℤ) - K
      let I := IU x.n m
      let O := OV x.n m
      let X := XT (U := I) (V := O) f.onOrders K e B L
      let Y := YT (U := I) (V := O) f.onOrders K e B L
      let T := co (U := I) (V := O) f.onOrders K e B L
      E2 I O (fun w v => if |lin c (X w v ∪ Y w v) / √(m : ℝ)| ≤ 1 then
        |(T w v : ℝ) - FF r I O f.onOrders K e B L (X w v) (Y w v)| else 0) ≤ ε)

set_option maxHeartbeats 1750000 in
/-- From central absolute slack to integrality on the original labels,
using the actual log-free Lemma 45 and uniform modified-cutoff moments. -/
theorem range_three_integrality_of_slack {r : ℕ} (hr : 3 ≤ r) {ξ : ℝ}
    (hξ0 : 0 < ξ) (hξ1 : ξ ≤ 1) (slack : RangeThreeCentralSlack r ξ) :
    RangeThreeIntegrality r ξ := by
  obtain ⟨δs, δs0, central⟩ := slack
  obtain ⟨C, δn, C0, δn0, norm⟩ := location_cutoff_projection hr hξ0 hξ1
  obtain ⟨M, δm, M0, δm0, moments⟩ := range_three_cutoff_moments hr hξ0 hξ1 11
  obtain ⟨δa, δa0, approximation⟩ := range_three_modified_score_approximation hr hξ0 hξ1
  obtain ⟨γf, γf0, geom⟩ := long_clip_at_cut hr
  obtain ⟨γr, γr0, room⟩ := long_clip_room_at_cut hr
  obtain ⟨_, Td, γd, _, γd0, direction⟩ := normalized_location_scores hr hξ0 hξ1
  let δ₁ := min (min δs δn) (min δm δa)
  refine ⟨δ₁, lt_min (lt_min δs0 δn0) (lt_min δm0 δa0), ?_⟩
  intro δ₀ δ00 ds τ τ0
  have dl := ds.trans (min_le_left _ _)
  have dr := ds.trans (min_le_right _ _)
  let A := 1 + C + M
  have A1 : 1 ≤ A := by dsimp [A]; linarith
  have A0 : 0 < A := by linarith
  obtain ⟨ζ, ζ0, round⟩ := rounding_of_normalized_order_slack hr (show 0 < τ / A ^ 2 by positivity)
  obtain ⟨δ, β, δ0, band, β0, Tc, γc, γc0, centr⟩ :=
    central δ₀ δ00 (dl.trans (min_le_left _ _)) (ζ / 2) (by positivity)
  obtain ⟨Tn, γn, γn0, norms⟩ := norm δ₀ δ00 (dl.trans (min_le_right _ _)) 1 one_pos
  obtain ⟨Tm, γm, γm0, mom⟩ := moments δ₀ δ00 (dr.trans (min_le_left _ _))
  have band4 : 4 * ((r : ℝ) - 1) * δ ≤ 1 := by linarith only [band]
  obtain ⟨Ta, γa, γa0, approx⟩ := approximation δ₀ δ00 (dr.trans (min_le_right _ _)) δ ζ δ0 band4 ζ0
  obtain ⟨γL, γL0, frac⟩ := long_clip_fraction (1 / ζ)
  let z := min 1 (min (ζ / A) ((ζ / 2) / (1026 * C ^ 2)))
  have z0 : 0 < z := lt_min one_pos (lt_min (by positivity) (by positivity))
  have z1 : z ≤ 1 := min_le_left _ _
  obtain ⟨Ts, γs, γs0, scales⟩ := range_three_uniform_scales hr hξ0 δ00 z0 z1
  let γe := 1 / (16 * (r : ℝ) ^ 2)
  have r0 : (0 : ℝ) < r := by exact_mod_cast (show 0 < r by omega)
  have γe0 : 0 < γe := by dsimp [γe]; positivity
  let T := max (max (max Tc Tn) (max Tm Ta)) (max Td Ts)
  let γ := min (min (min γc γn) (min γm γa)) (min (min γd γs) (min (min γf γr) (min γL γe)))
  refine ⟨β, β0, T, γ, lt_min (lt_min (lt_min γc0 γn0) (lt_min γm0 γa0))
    (lt_min (lt_min γd0 γs0) (lt_min (lt_min γf0 γr0) (lt_min γL0 γe0))), ?_⟩
  intro x K₀ m K η hT hl hw hn hη cut S c hβ
  have tl := (le_max_left _ _).trans hT
  have tr := (le_max_right _ _).trans hT
  have t₁ := (le_max_left _ _).trans tl
  have t₂ := (le_max_right _ _).trans tl
  have gl := hη.trans (min_le_left _ _)
  have gr := hη.trans (min_le_right _ _)
  have g₁ := gl.trans (min_le_left _ _)
  have g₂ := gl.trans (min_le_right _ _)
  have gd := gr.trans (min_le_left _ _)
  have gf := gr.trans (min_le_right _ _)
  have g₃ := gf.trans (min_le_left _ _)
  have g₄ := gf.trans (min_le_right _ _)
  obtain ⟨_, _, cent, _, cross, _⟩ := direction x K₀ m K η ((le_max_left _ _).trans tr)
    hl hw hn (gd.trans (min_le_left _ _)) cut
  let L := ⌊(m : ℝ) ^ (3 / 5 : ℝ)⌋₊
  let f := Test.scoreClip r m x.d K L (δ * √(m : ℝ)) c x.F cut.shifted cross
  let P := √(m : ℝ)
  let D := A * S
  have P0 : 0 < P := cut.P0
  have ⟨_, frame, fit, _⟩ := geom cut (g₃.trans (min_le_left _ _))
  have long := room cut (g₃.trans (min_le_right _ _))
  have Lm := frac cut (g₄.trans (min_le_left _ _))
  have ηv : (r : ℝ) ^ 2 * η ≤ 1 / 16 := by
    have b := g₄.trans (min_le_right _ _)
    change η ≤ 1 / (16 * (r : ℝ) ^ 2) at b
    have g := (le_div_iff₀ (by positivity : 0 < 16 * (r : ℝ) ^ 2)).mp b
    nlinarith only [g]
  have num := cut.composition_numbers ηv frame.hL long
  have rroom := num.room
  obtain ⟨S1, _, SP, _, _, _, ηz⟩ := scales x K₀ m K η ((le_max_right _ _).trans tr)
    hl hw hn (gd.trans (min_le_right _ _)) cut
  have S0 : 0 ≤ S := by linarith
  have D1 : 1 ≤ D := by
    dsimp [D]
    nlinarith only [S1, A1, mul_nonneg (sub_nonneg.mpr A1) (sub_nonneg.mpr S1)]
  have SP' : S ≤ z * P := (div_le_iff₀ P0).mp SP
  have zA : A * z ≤ ζ := by
    have h := (le_div_iff₀ A0).mp ((min_le_right _ _).trans (min_le_left _ _) : z ≤ ζ / A)
    linarith only [h]
  have zζ : z ≤ ζ := (le_mul_of_one_le_left z0.le A1).trans zA
  have dP : D ≤ ζ * P := by
    dsimp only [D]
    exact (mul_le_mul_of_nonneg_left SP' A0.le).trans
      ((by rw [mul_assoc] : A * (z * P) = (A * z) * P).le.trans
        (mul_le_mul_of_nonneg_right zA P0.le))
  have lM : (L : ℝ) ≤ ζ * m := by
    change (1 / ζ) * (L : ℝ) ≤ m at Lm
    rw [one_div_mul_eq_div, div_le_iff₀ ζ0] at Lm
    linarith only [Lm, mul_comm ζ (m : ℝ)]
  have cn := (norms x K₀ m K η ((le_max_right _ _).trans t₁)
    hl hw hn (g₁.trans (min_le_right _ _)) cut).1
  have Cnorm : normSq c ≤ C ^ 2 * S ^ 2 := by
    have z := (Real.sqrt_le_left (show 0 ≤ C * S by positivity)).mp cn
    rwa [mul_pow] at z
  have cnD : normSq c ≤ D ^ 2 := (le_trans (by
    simpa only [mul_pow] using Cnorm : normSq c ≤ (C * S) ^ 2)
    (pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_right (by dsimp [A]; linarith) S0) 2))
  have dS : S ≤ D := le_mul_of_one_le_left S0 A1
  have hA := approx x K₀ m K η ((le_max_right _ _).trans t₂)
    hl hw hn (g₂.trans (min_le_right _ _)) cut cross
  have hA' := hA.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ S0 dS 2) ζ0.le)
  have mom12 := (mom x K₀ m K η ((le_max_left _ _).trans t₂)
    hl hw hn (g₂.trans (min_le_left _ _)) cut δ δ0.le band4 cross).2.2
  have momD :
      E2 (IU x.n m) (OV x.n m) (fun w v =>
        |(co f.onOrders K ((x.d : ℤ) - K) ((r - 1) * L : ℕ) L w v : ℝ)| ^ 12) ≤ D ^ 12 := by
    refine mom12.trans ?_
    rw [show (11 : ℕ) + 1 = 12 by decide, show D ^ 12 = A ^ 12 * S ^ 12 by dsimp [D]; rw [mul_pow]]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    have s : M ≤ A := by dsimp [A]; linarith
    exact s.trans (by simpa only [pow_one] using pow_le_pow_right₀ A1 (by norm_num : (1 : ℕ) ≤ 12))
  have tail := score_clip_terminal_variance cut frame fit f cent
  have tail' : 1026 * normSq c / (m : ℝ) ≤ ζ / 2 := by
    have eP : P ^ 2 = (m : ℝ) := Real.sq_sqrt cut.m0'.le
    have sq := pow_le_pow_left₀ S0 SP' 2
    rw [mul_pow, eP] at sq
    have sm : S ^ 2 / (m : ℝ) ≤ z := by
      apply (div_le_iff₀ cut.m0').mpr
      nlinarith only [sq, mul_le_mul_of_nonneg_right (mul_le_of_le_one_left z0.le z1) cut.m0'.le]
    have zm := (min_le_right _ _ : z ≤ _).trans (min_le_right _ _ : min (ζ / A) ((ζ / 2) / (1026 * C ^ 2)) ≤ _)
    have b := (le_div_iff₀ (show 0 < 1026 * C ^ 2 by positivity)).mp zm
    calc
      _ ≤ 1026 * (C ^ 2 * S ^ 2) / (m : ℝ) := div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left Cnorm (by norm_num)) cut.m0'.le
      _ = (1026 * C ^ 2) * (S ^ 2 / (m : ℝ)) := by ring
      _ ≤ _ := (mul_le_mul_of_nonneg_left sm (show 0 ≤ 1026 * C ^ 2 by positivity)).trans
        (by simpa only [mul_comm (1026 * C ^ 2)] using b)
  have centralBound := centr x K₀ m K η ((le_max_left _ _).trans t₁) hl hw hn
    (g₁.trans (min_le_left _ _)) cut hβ cross
  have cents : ζ / 2 + ζ / 2 ≤ ζ := by linarith
  have ηr : 5 * (r : ℝ) ^ 2 * η ≤ 1 := by linarith only [ηv]
  have round' := round cut frame f cent D1 cnD ηr long
    (cut.hhη.trans (ηz.trans zζ)) dP lM hA' rroom momD cents centralBound (tail.trans tail')
  exact round'.trans_eq (by dsimp [D]; field_simp [A0.ne'] <;> ring)

end Last
