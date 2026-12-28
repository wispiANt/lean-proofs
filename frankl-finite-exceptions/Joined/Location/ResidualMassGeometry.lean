module

public import Joined.Location.LocationResidualPayment

@[expose] public section

namespace Window.Location

open Filter
open scoped Topology

noncomputable def locationResidualZ (a : Parameters) (ε : ℝ) : ℝ :=
  2*√(locationResidualA a ε*locationResidualB a ε/a.d)

noncomputable def locationResidualX (a : Parameters) (ε : ℝ) : ℝ :=
  locationResidualA a ε/(locationResidualA a ε+locationResidualB a ε)

/-- Rounding the end-step count removes the same mass from both
budgets. Its relative size is uniformly O(ε). -/
theorem residual_mass_geometry {s : Sequence} (hs : s.Base) (hCase : LocationCase s)
    (ε : ℝ) (hε : 0 < ε) (hε₁ : ε ≤ 1/2400) :
    let α := 1200*ε
    ∀ᶠ j in atTop, let a := s.params j
      (1-α)*a.locationA ≤ locationResidualA a ε ∧ locationResidualA a ε ≤ a.locationA ∧
      (1-α)*a.locationB ≤ locationResidualB a ε ∧ locationResidualB a ε ≤ a.locationB ∧
      0 < locationResidualA a ε ∧ 0 < locationResidualB a ε := by
  intro α
  have hR : Tendsto (fun i => ((s.params i).r:ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hs.2.1
  filter_upwards [location_lam_eventually_above_two_thirds hCase,
    location_parameters_positive hs hCase,hR.eventually_ge_atTop (1/ε),
    location_end_step_properties hs hCase ε hε (hε₁.trans (by norm_num))] with i hlam hAB hRi hEnd
  let a := s.params i
  let h := locationEndSteps a ε
  let J := locationExpansionCount a ε
  have hR' : (0:ℝ) < a.r := (div_pos zero_lt_one hε).trans_le hRi
  have hRe : 1 ≤ ε*(a.r:ℝ) := by
    have hi := (div_le_iff₀ hε).1 hRi
    linarith only [hi]
  have hT : (a.t:ℝ)-3*ε*a.r < (h:ℝ)+1 := Nat.lt_floor_add_one _
  let e := ((a.t:ℝ)-h)/(a.r:ℝ)
  have he₀ : 0 ≤ e := div_nonneg (sub_nonneg.mpr (by exact_mod_cast hEnd.1)) hR'.le
  have he : e ≤ 4*ε := (div_le_iff₀ hR').2 (by linarith only [hT,hRe])
  have hA : (1/300:ℝ) ≤ a.locationA := by unfold Parameters.locationA; linarith only [hlam]
  have hB := hA.trans hAB.2
  have hEA : e ≤ α*a.locationA := he.trans (by
    unfold α
    nlinarith only [mul_le_mul_of_nonneg_left hA hε.le])
  have hEB : e ≤ α*a.locationB := he.trans (by
    unfold α
    nlinarith only [mul_le_mul_of_nonneg_left hB hε.le])
  have hα : 0 < 1-α := by unfold α; linarith only [hε₁]
  obtain ⟨hN,hL,_,_,_,_⟩ := location_path_widths hs ε hε.le i
  have hJ : (J:ℝ) = (h:ℝ)+a.u := by
    change locationCoreWidth a ε+h = a.n at hN
    change locationCoreWidth a ε+J = a.r*a.d at hL
    have hn := congrArg (fun i : ℕ => (i:ℝ)) hN
    have hl := congrArg (fun i : ℕ => (i:ℝ)) hL
    push_cast at hn hl
    unfold Parameters.u
    push_cast
    linarith only [hn,hl]
  have hAeq : locationResidualA a ε = a.locationA-e := by
    unfold locationResidualA Parameters.locationA Parameters.lam e
    rw [sub_div]
    ring
  have hBeq : locationResidualB a ε = a.locationB-e := by
    unfold locationResidualB Parameters.locationB Parameters.lam Parameters.U e
    change (J:ℝ)/a.r-1/3 = _
    rw [hJ,add_div,sub_div]
    ring
  dsimp only
  rw [hAeq,hBeq]
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · linarith only [hEA]
  · linarith only [he₀]
  · linarith only [hEB]
  · linarith only [he₀]
  · have hp := mul_pos hα hAB.1
    linarith only [hp,hEA]
  · have hp := mul_pos hα (hAB.1.trans_le hAB.2)
    linarith only [hp,hEB]

/-- The residual objective and optimal prefix fraction are
multiplicatively close to the benchmark counterparts. -/
theorem residual_objective_and_fraction {s : Sequence} (hs : s.Base) (hCase : LocationCase s)
    (ε : ℝ) (hε : 0 < ε) (hε₁ : ε ≤ 1/2400) :
    let α := 1200*ε
    ∀ᶠ j in atTop, let a := s.params j
      (1-α)*a.locationZ ≤ locationResidualZ a ε ∧ locationResidualZ a ε ≤ a.locationZ ∧
      (1-α)*a.locationX ≤ locationResidualX a ε ∧
      locationResidualX a ε ≤ a.locationX/(1-α) := by
  intro α
  have hα : 0 < 1-α := by unfold α; linarith only [hε₁]
  filter_upwards [residual_mass_geometry hs hCase ε hε hε₁,
    location_parameters_positive hs hCase,(parameter_growth hs).2.eventually_gt_atTop 0] with
    i hi hAB hd
  let a := s.params i
  let A := a.locationA
  let B := a.locationB
  let A' := locationResidualA a ε
  let B' := locationResidualB a ε
  obtain ⟨hA₀,hA₁,hB₀,hB₁,hAp,hBp⟩ := hi
  have hA : 0 < A := hAB.1
  have hB : 0 < B := hA.trans_le hAB.2
  have hD : (0:ℝ) < a.d := by exact_mod_cast hd
  have hLow : (1-α)^2*(A*B/(a.d:ℝ)) ≤ A'*B'/a.d := by
    have h := mul_le_mul hA₀ hB₀ (mul_pos hα hB).le hAp.le
    exact (show (1-α)^2*(A*B/(a.d:ℝ)) = (((1-α)*A)*((1-α)*B))/(a.d:ℝ) by ring).le.trans
      (div_le_div_of_nonneg_right h hD.le)
  have hh : (1-α)*√(A*B/(a.d:ℝ)) ≤ √(A'*B'/a.d) := by
    have hh := Real.sqrt_le_sqrt hLow
    rw [Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq hα.le] at hh
    exact hh
  refine ⟨?_,?_,?_,?_⟩
  · change (1-α)*(2*√(A*B/(a.d:ℝ))) ≤ 2*√(A'*B'/a.d)
    linarith only [hh]
  · exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right
      (mul_le_mul hA₁ hB₁ hBp.le hA.le) hD.le)) (by norm_num)
  · change (1-α)*(A/(A+B)) ≤ A'/(A'+B')
    rw [← mul_div_assoc]
    exact (div_le_div_of_nonneg_left (mul_pos hα hA).le (add_pos hAp hBp)
      (add_le_add hA₁ hB₁)).trans (div_le_div_of_nonneg_right hA₀ (add_pos hAp hBp).le)
  · change A'/(A'+B') ≤ A/(A+B)/(1-α)
    rw [div_div,mul_comm (A+B)]
    have he : (1-α)*(A+B) ≤ A'+B' := by linarith only [hA₀,hB₀]
    exact (div_le_div_of_nonneg_right hA₁ (add_pos hAp hBp).le).trans
      (div_le_div_of_nonneg_left hA.le (mul_pos hα (add_pos hA hB)) he)

end Window.Location
