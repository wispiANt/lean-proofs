module

public import FixedProof.Proposition64Cases
public import FixedProof.Proposition64Interfaces
public import FixedProof.RangeThreeShortProjection
public import FixedProof.RangeThreeSecondMoment
public import FixedProof.Lemma44InRangeThree

@[expose] public section

open Finset
open scoped BigOperators Classical

namespace Last

set_option maxHeartbeats 1800000 in
/-- First branch of Proposition 64, with the two scalar comparison
inputs stated separately. The mass and second-moment conclusions and
the short-cut projected comparison use the checked range-(III) estimates. -/
theorem range_three_nonvanishing_of_comparisons {r : ℕ} (hr : 3 ≤ r) {ξ : ℝ}
    (hξ0 : 0 < ξ) (hξ1 : ξ ≤ 1)
    (curved : RangeThreeCurvedComparison r ξ) (capUpper : RangeThreeCapUpper r ξ) :
    RangeThreeNonvanishingStep r ξ := by
  obtain ⟨C, δp, C0, δp0, proj⟩ := range_three_short_projection hr hξ0 hξ1
  obtain ⟨δl, δl0, lower⟩ := range_three_cutoff_lower hr hξ0 hξ1
  obtain ⟨δm, δm0, moment⟩ := range_three_modified_second_upper hr hξ0 hξ1
  obtain ⟨_, Td, γd, _, γd0, direction⟩ := normalized_location_scores hr hξ0 hξ1
  obtain ⟨δc, κ, δc0, κ0, κ1, cmp⟩ := curved
  obtain ⟨δu, δu0, upper⟩ := capUpper
  let δ₁ := min (min δp δl) (min δm (min δc δu))
  refine ⟨δ₁, lt_min (lt_min δp0 δl0) (lt_min δm0 (lt_min δc0 δu0)), ?_⟩
  intro δ₀ δ00 δsmall ε D ε0 β β0
  have δleft := δsmall.trans (min_le_left _ _)
  have δright := δsmall.trans (min_le_right _ _)
  have δfar := δright.trans (min_le_right _ _)
  let e := min (1 / 8) (ε / (4 * (1 + 4 * C)))
  have e0 : 0 < e := lt_min (by norm_num) (by positivity)
  have e1 : e ≤ 1 / 8 := min_le_left _ _
  have budget : e * (1 + 4 * C) ≤ ε / 4 := by
    have a := min_le_right (1 / 8 : ℝ) (ε / (4 * (1 + 4 * C)))
    have k := (le_div_iff₀ (show 0 < 4 * (1 + 4 * C) by positivity)).mp a
    linarith only [k]
  obtain ⟨A, A0, comparison⟩ := cmp e e0 e1
  let θ := e * β / (8 * (1 + β))
  have θ0 : 0 < θ := by dsimp [θ]; positivity
  have r0 : 0 < (r : ℝ) - 1 := by
    have h : (3 : ℝ) ≤ r := by exact_mod_cast hr
    linarith only [h]
  let δ := min (1 / (8 * ((r : ℝ) - 1))) (θ / (2 * A))
  have δ0 : 0 < δ := lt_min (by positivity) (by positivity)
  have δ8 : 8 * ((r : ℝ) - 1) * δ ≤ 1 := by
    have t := (le_div_iff₀ (by positivity : 0 < 8 * ((r : ℝ) - 1))).mp (min_le_left _ _ : δ ≤ _)
    linarith only [t]
  have δ4 : 4 * ((r : ℝ) - 1) * δ ≤ 1 := by linarith only [δ8]
  have θA : A * δ ≤ θ / 2 := by
    have t := (le_div_iff₀ (by positivity : 0 < 2 * A)).mp (min_le_right _ _ : δ ≤ _)
    linarith only [t]
  obtain ⟨Tp, γp, γp0, p⟩ := proj δ₀ δ00 (δleft.trans (min_le_left _ _))
    (ε / 4) D (by positivity)
  obtain ⟨Tl, γl, γl0, l⟩ := lower δ₀ δ00 (δleft.trans (min_le_right _ _)) θ θ0 δ δ0 δ8
  obtain ⟨Tm, γm, γm0, m⟩ := moment δ₀ δ00 (δright.trans (min_le_left _ _))
    δ (e / 2) δ0 δ4 (by positivity)
  obtain ⟨Tc, γc, γc0, q⟩ := comparison δ₀ δ00 (δfar.trans (min_le_left _ _))
    δ (θ / 2) δ0 δ8 (by positivity)
  obtain ⟨Tu, γu, γu0, u⟩ := upper δ₀ δ00 (δfar.trans (min_le_right _ _))
    δ e θ δ0 δ8 e0 e1 θ0
  let T := max (max Tp Td) (max (max Tl Tm) (max Tc Tu))
  let γ := min (min γp γd) (min (min γl γm) (min γc γu))
  refine ⟨T, γ, lt_min (lt_min γp0 γd0) (lt_min (lt_min γl0 γm0) (lt_min γc0 γu0)), ?_⟩
  intro x K₀ M K η hT hl hw hn hη cut scale
  have tl := (le_max_left _ _).trans hT
  have tr := (le_max_right _ _).trans hT
  have t₁ := (le_max_left _ _).trans tr
  have t₂ := (le_max_right _ _).trans tr
  have gl := hη.trans (min_le_left _ _)
  have gr := hη.trans (min_le_right _ _)
  have g₁ := gr.trans (min_le_left _ _)
  have g₂ := gr.trans (min_le_right _ _)
  obtain ⟨_, _, _, mono, cross, yes⟩ := direction x K₀ M K η ((le_max_right _ _).trans tl)
    hl hw hn (gl.trans (min_le_right _ _)) cut
  let c := normalizedScore M (Locate.dir x.d (ind x.F))
  let L := ⌊(M : ℝ) ^ (3 / 5 : ℝ)⌋₊
  let f := Test.scoreClip r M x.d K L (δ * √(M : ℝ)) c x.F cut.shifted cross
  let S : ℝ := transition r M x.d K x.F δ₀
  let means := curvedCutMeans cut f c
  obtain ⟨normc, J, jmin, jw, near⟩ := p x K₀ M K η ((le_max_left _ _).trans tl)
    hl hw hn (gl.trans (min_le_left _ _)) cut
  have low := l x K₀ M K η ((le_max_left _ _).trans t₁) hl hw hn (g₁.trans (min_le_left _ _)) cut cross
  have mom := m x K₀ M K η ((le_max_right _ _).trans t₁) hl hw hn (g₁.trans (min_le_right _ _)) cut cross
  have capBound := u x K₀ M K η ((le_max_right _ _).trans t₂) hl hw hn (g₂.trans (min_le_right _ _)) cut cross
  have cv := q x K₀ M K η ((le_max_left _ _).trans t₂) hl hw hn (g₂.trans (min_le_left _ _)) cut
    cross (cap M e c) (.inl rfl)
  have cv' : means.1 - κ * means.2 ≤ -(1 - κ) * (x.h * ∑ i, cap M e c i * c i) +
      θ * (1 + x.h * S ^ 2) := by
    change means.1 - κ * means.2 ≤ -(1 - κ) * (x.h * ∑ i, cap M e c i * c i) +
      A * δ + (θ / 2) * (1 + x.h * S ^ 2) at cv
    nlinarith only [cv, θA, mul_nonneg x.h_pos.le (sq_nonneg S), θ0]
  apply proposition64_step_nonvanishing c cut.mn mono e0 e1 C0.le β0 κ0.le κ1.le
    (v_pos cut.r3) jmin jw yes budget scale normc near cv' capBound _ mom
  exact low

set_option maxHeartbeats 1200000 in
/-- Second branch of Proposition 64 after the log-free integrality
estimate and the two prescribed-label sign conclusions. -/
theorem range_three_vanishing_of_rounding {r : ℕ} (hr : 3 ≤ r) {ξ : ℝ}
    (hξ0 : 0 < ξ) (hξ1 : ξ ≤ 1)
    (integral : RangeThreeIntegrality r ξ) (signs : RangeThreeSignTest r ξ) :
    RangeThreeVanishingStep r ξ := by
  obtain ⟨_, δp, _, δp0, proj⟩ := range_three_short_projection hr hξ0 hξ1
  obtain ⟨C, Td, γd, C0, γd0, direction⟩ := normalized_location_scores hr hξ0 hξ1
  obtain ⟨δi, δi0, i⟩ := integral
  obtain ⟨δs, δs0, s⟩ := signs
  refine ⟨min δp (min δi δs), lt_min δp0 (lt_min δi0 δs0), ?_⟩
  intro δ₀ δ00 δsmall ε D ε0
  let τ := ε / (4 * (2 + 16 * C ^ 2))
  have τ0 : 0 < τ := by dsimp [τ]; positivity
  have budget : τ * (2 + 16 * C ^ 2) ≤ ε / 4 := by
    dsimp [τ]
    apply le_of_eq
    field_simp
  obtain ⟨βi, βi0, Ti, γi, γi0, integ⟩ :=
    i δ₀ δ00 ((δsmall.trans (min_le_right _ _)).trans (min_le_left _ _)) τ τ0
  obtain ⟨βs, βs0, Ts, γs, γs0, sign⟩ :=
    s δ₀ δ00 ((δsmall.trans (min_le_right _ _)).trans (min_le_right _ _)) τ τ0
  obtain ⟨Tp, γp, γp0, p⟩ := proj δ₀ δ00 (δsmall.trans (min_le_left _ _)) (ε / 4) D (by positivity)
  obtain ⟨γS, γS0, trans⟩ := Cut.trans_spec hr δ00 one_pos le_rfl
  let T := max (max Tp Td) (max Ti Ts)
  let γ := min (min γp γd) (min (min γi γs) γS)
  refine ⟨min βi βs, lt_min βi0 βs0, T, γ,
    lt_min (lt_min γp0 γd0) (lt_min (lt_min γi0 γs0) γS0), ?_⟩
  intro x K₀ m K η hT hl hw hn hη cut hcase
  have tl := (le_max_left _ _).trans hT
  have tr := (le_max_right _ _).trans hT
  have gl := hη.trans (min_le_left _ _)
  have gr := hη.trans (min_le_right _ _)
  have gs := gr.trans (min_le_left _ _)
  obtain ⟨_, co, _, mono, _, yes⟩ := direction x K₀ m K η ((le_max_right _ _).trans tl)
    hl hw hn (gl.trans (min_le_right _ _)) cut
  let c := normalizedScore m (Locate.dir x.d (ind x.F))
  let S : ℝ := transition r m x.d K x.F δ₀
  have hS : 1 ≤ S := Nat.one_le_cast.mpr (trans cut (gr.trans (min_le_right _ _))).1
  obtain ⟨_, J, jmin, jw, near⟩ := p x K₀ m K η ((le_max_left _ _).trans tl)
    hl hw hn (gl.trans (min_le_left _ _)) cut
  have ints := integ x K₀ m K η ((le_max_left _ _).trans tr)
    hl hw hn (gs.trans (min_le_left _ _)) cut (hcase.trans (min_le_left _ _))
  obtain ⟨pin, pout⟩ := sign x K₀ m K η ((le_max_right _ _).trans tr)
    hl hw hn (gs.trans (min_le_right _ _)) cut (hcase.trans (min_le_right _ _))
  have low (i : Fin x.n) : -C ≤ Sc.ysign m c i := by
    rw [Sc.ysign]
    split_ifs
    · exact (abs_le.mp (co i)).1
    · linarith only [(abs_le.mp (co i)).2]
  exact proposition64_step_vanishing cut.mn mono jmin jw τ0 budget yes low hS near ints pin pout

end Last
