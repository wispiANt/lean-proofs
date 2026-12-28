module

public import Joined.Location.CombinedPayment
public import Joined.Location.LocationGainBound
public import Joined.Location.LocationWeightedPayment

@[expose] public section

namespace Window.Location

open Filter Finset
open scoped Topology

noncomputable def locationResidualA (a : Parameters) (ε : ℝ) : ℝ :=
  (locationEndSteps a ε:ℝ)/a.r-2/3

noncomputable def locationResidualB (a : Parameters) (ε : ℝ) : ℝ :=
  (locationExpansionCount a ε:ℝ)/a.r-1/3

def locationPrefixBudget (a : Parameters) (ε ρ : ℝ) (v : Fin (a.r*a.d) → ℝ) : Prop :=
  ∀ j : Fin (a.r*a.d), let x := ((j.val+1:ℕ):ℝ)/((a.r*a.d:ℕ):ℝ)
    ρ*(-(∑ i ∈ univ.filter (fun i => i ≤ j),v i)/a.r) ≤
      locationResidualA a ε*(1-x)+locationResidualB a ε*x

private theorem end_steps_le_t (a : Parameters) {ε : ℝ} (hε : 0 ≤ ε) :
    locationEndSteps a ε ≤ a.t := by
  unfold locationEndSteps
  exact (Nat.floor_mono (sub_le_self _ (by positivity : 0 ≤ 3*ε*(a.r:ℝ)))).trans_eq (Nat.floor_natCast _)

private theorem location_residual_masses {s : Sequence} (hs : s.Base) (hCase : LocationCase s)
    (ε : ℝ) (hε : 0 < ε) (hε₁ : ε ≤ 1/1000) :
    ∀ᶠ i in atTop, (2/3:ℝ) ≤ (locationEndSteps (s.params i) ε:ℝ)/(s.params i).r ∧
      (1/3:ℝ) ≤ (locationExpansionCount (s.params i) ε:ℝ)/(s.params i).r := by
  filter_upwards [location_remaining_payment_mass hs hCase ε hε hε₁] with i hi
  let a := s.params i
  let h := locationEndSteps a ε
  let k := locationExtremeSteps a ε
  have h' : h-k ≤ h := Nat.sub_le _ _
  have hA : (2/3:ℝ) ≤ (h:ℝ)/a.r := hi.1.trans
    (div_le_div_of_nonneg_right (by exact_mod_cast h') (Nat.cast_nonneg _))
  have hB : (h:ℝ)/a.r ≤ (locationExpansionCount a ε:ℝ)/a.r := by
    obtain ⟨hN,hL,_,_,_,_⟩ := location_path_widths hs ε hε.le i
    have hn : a.n ≤ a.r*a.d := by exact_mod_cast sub_nonneg.mp (hs.1 i).2.2.1
    have he : h ≤ locationExpansionCount a ε := by
      change locationCoreWidth a ε+h = a.n at hN
      change locationCoreWidth a ε+locationExpansionCount a ε = a.r*a.d at hL
      omega
    exact div_le_div_of_nonneg_right (by exact_mod_cast he) (Nat.cast_nonneg _)
  exact ⟨hA,(by norm_num : (1/3:ℝ) ≤ 2/3).trans (hA.trans hB)⟩

private theorem location_prefix_budget_zero {a : Parameters} (ε : ℝ)
    (hA : 0 ≤ locationResidualA a ε) (hB : 0 ≤ locationResidualB a ε)
    (v : Fin (a.r*a.d) → ℝ) : locationPrefixBudget a ε 0 v := by
  intro j x
  have hx : 0 ≤ x := by unfold x; positivity
  have hL : (0:ℝ) < (a.r*a.d:ℕ) := by exact_mod_cast (Nat.zero_le j.val).trans_lt j.isLt
  have h₁ : x ≤ 1 := (div_le_one hL).2 (by exact_mod_cast j.isLt)
  rw [zero_mul]
  exact add_nonneg (mul_nonneg hA (sub_nonneg.mpr h₁)) (mul_nonneg hB hx)

/-- Every bounded sequence of proposed residual payments is subject
to the gain bound at the indices where all prefix budgets hold. -/
theorem location_residual_payment_lower (H : Stmt_H) {s : Sequence} (hs : s.Base) (hCase : LocationCase s)
    (hf : DiffuseClose s (fun i => familyTest (s.family i))) (ε : ℝ) (hε : 0 < ε) (hε₁ : ε ≤ 1/1000)
    (K : ℕ → ℕ) (hLoc : LocationWidths s K)
    (v : (i : ℕ) → Fin ((s.params i).r*(s.params i).d) → ℝ) (C : ℝ) (hC : 0 < C)
    (hV : ∀ᶠ i in atTop, Monotone (v i) ∧ (∑ x,v i x) = 0 ∧
      (∑ x,(v i x)^2) = (s.params i).r ∧ maxAbs (v i) ≤ C*firstClipBudget hs ε i ∧
      (∀ x y, cellIndex (locationCellWidth (s.params i) ε) x =
        cellIndex (locationCellWidth (s.params i) ε) y → v i x = v i y))
    (hS : (locationClipped hs ε v).Valid ε) (ρ : ℕ → ℝ)
    (hρ : ∀ᶠ i in atTop, 0 ≤ ρ i ∧ ρ i ≤ 2*(s.params i).locationZ) :
    ∀ δ > 0, ∀ᶠ i in atTop, locationPrefixBudget (s.params i) ε (ρ i) (v i) →
      paymentCubic (s.params i).r (v i)+ρ i-δ*firstClipBudget hs ε i ≤
        √(2*Real.pi)*locationGain hs ε i := by
  classical
  let T i := (locationEndSteps (s.params i) ε:ℝ)/(s.params i).r
  let U i := (locationExpansionCount (s.params i) ε:ℝ)/(s.params i).r
  let B := firstClipBudget hs ε
  let D := 2*(C^2+22500+4)
  have hD : 0 < D := by unfold D; positivity
  let R i := if locationPrefixBudget (s.params i) ε (ρ i) (v i) then ρ i else 0
  let Property i (u w : Fin ((s.params i).r*(s.params i).d) → ℝ) :=
    let a := s.params i
    let L := a.r*a.d
    (∀ x, 0 ≤ u x ∧ 0 ≤ w x) ∧ Antitone u ∧ Monotone w ∧
      (∑ x,u x) = T i ∧ (∑ x,w x) = U i ∧
      (∀ x y, v i x = v i y → w x = w y) ∧
      (∑ x,v i x*(w x-u x)) = paymentCubic a.r (v i)+R i ∧
      (a.r:ℝ)*(∑ x,(u x-T i/L)^2) ≤ D*(B i)^2 ∧
      (a.r:ℝ)*(∑ x,(w x-U i/L)^2) ≤ D*(B i)^2
  have hY : Tendsto (locationGain hs ε) atTop (𝓝 0) :=
    location_end_gain_limit H hs hCase hf ε hε hε₁ K hLoc
  obtain ⟨hB,hB₀,_,_⟩ := location_first_clipping_scale H hs hCase hf ε hε hε₁ K hLoc
  have hY₀ : ∀ᶠ j in atTop, 0 ≤ locationGain hs ε j := by
    filter_upwards [location_end_tests_valid hs hCase hf ε hε hε₁] with i hi
    apply sub_nonneg.mpr
    unfold HomogeneousSequence.average expectation
    exact div_le_div_of_nonneg_right (sum_le_sum hi.2.2.1) (Nat.cast_nonneg _)
  have hExists : ∀ᶠ i in atTop, ∃ u w, Property i u w := by
    filter_upwards [hV,hρ,hB₀,location_residual_masses hs hCase ε hε hε₁,
      (location_benchmark_scale_limit hs hCase).2,hY₀,
      (parameter_growth hs).2.eventually_gt_atTop 0,
      location_payment_inverse_rank hs hCase ε hY₀] with i hv hρ hb hM hz hy hd hInv
    let a := s.params i
    let L := a.r*a.d
    have hr₀ : 0 < a.r := (by decide : 0 < 3).trans_le (hs.1 i).1.1
    have hr : (0:ℝ) < a.r := by exact_mod_cast hr₀
    have hL : 0 < L := Nat.mul_pos hr₀ hd
    have hMax (x : Fin L) : |v i x| ≤ C*B i := by
      have hh := le_sup (f := fun y => (|v i y|).toNNReal) (mem_univ x)
      have hx : |v i x| ≤ maxAbs (v i) := by
        unfold maxAbs
        rw [← Real.coe_toNNReal _ (abs_nonneg (v i x))]
        exact NNReal.coe_le_coe.mpr hh
      exact hx.trans hv.2.2.2.1
    have hR : 0 ≤ R i ∧ R i ≤ 2*a.locationZ ∧ locationPrefixBudget a ε (R i) (v i) := by
      unfold R
      split
      · exact ⟨hρ.1,hρ.2,‹locationPrefixBudget a ε (ρ i) (v i)›⟩
      · exact ⟨le_rfl,by positivity,location_prefix_budget_zero ε
          (sub_nonneg.mpr hM.1) (sub_nonneg.mpr hM.2) (v i)⟩
    obtain ⟨u,w,hN,hu,hw,ht,hh,hC,hPair,he₁,he₂⟩ := combined_payment_properties
      hL (v i) hv.1 hv.2.1 (a.r:ℝ) (T i) (U i) (R i) (C*B i) hr hM.1 hM.2 hR.1
      (mul_nonneg hC.le hb.le) hMax hv.2.2.1 hR.2.2
    have he : (a.r:ℝ)/(L:ℝ) = 1/(a.d:ℝ) := by
      have hd' : (0:ℝ) < a.d := by exact_mod_cast hd
      unfold L
      rw [Nat.cast_mul]
      field_simp
    have hEq : R i ≤ 2*B i := hR.2.1.trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left hy) (by norm_num))
    have hSq := (sq_le_sq₀ hR.1 (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) hb.le)).2 hEq
    have hd' : 2*((C*B i)^2+(a.r:ℝ)/L+(R i)^2) ≤ D*(B i)^2 := by
      rw [he,mul_pow] at *
      unfold D
      nlinarith only [hInv,hSq]
    exact ⟨u,w,hN,hu,hw,ht,hh,fun x y h => (hC x y h).2,hPair,he₁.trans hd',he₂.trans hd'⟩
  let pair (i : ℕ) : (Fin ((s.params i).r*(s.params i).d) → ℝ) ×
      (Fin ((s.params i).r*(s.params i).d) → ℝ) :=
    if hi : ∃ u w, Property i u w then
      (Classical.choose hi,Classical.choose (Classical.choose_spec hi))
    else (fun _ => 0, fun _ => 0)
  let u i := (pair i).1
  let w i := (pair i).2
  have hp : ∀ᶠ i in atTop, Property i (u i) (w i) := by
    filter_upwards [hExists] with i hi
    simpa only [u,w,pair,dite_eq_left hi] using Classical.choose_spec (Classical.choose_spec hi)
  have hu i : Antitone (u i) := by
    unfold u pair
    split
    · rename_i hi
      have hs' : Property i (Classical.choose hi) (Classical.choose (Classical.choose_spec hi)) :=
        Classical.choose_spec (Classical.choose_spec hi)
      exact hs'.2.1
    · exact antitone_const
  have hw i : Monotone (w i) := by
    unfold w pair
    split
    · rename_i hi
      have hs' : Property i (Classical.choose hi) (Classical.choose (Classical.choose_spec hi)) :=
        Classical.choose_spec (Classical.choose_spec hi)
      exact hs'.2.2.1
    · exact monotone_const
  obtain ⟨hq,hwf⟩ := location_payment_mesh_flat hs hCase ε hε hε₁
    (fun i => locationEndSteps (s.params i) ε) (fun i => end_steps_le_t _ hε.le) w
    ((hp.and hV).mono fun i hi x y h => hi.1.2.2.2.2.2.1 x y (hi.2.2.2.2.2 x y h))
  have hMax : Tendsto (fun i => maxAbs (v i)) atTop (𝓝 0) :=
    squeeze_zero' (.of_forall fun _ => by unfold maxAbs; positivity)
      (hV.mono fun _ hi => hi.2.2.2.1) (by simpa only [mul_zero] using hB.const_mul C)
  have hFit := location_path_initial_fit hs ε hε.le v (hV.mono fun _ hi => hi.2.2.2.2)
    (location_clipped_reference_fit hs hCase hf ε hε hε₁ v hS hY)
  have hPay := location_weighted_payment hs hCase ε hε hε₁ hf.1 u w v hu hw
    (hV.mono fun _ hi => ⟨hi.1,hi.2.1,hi.2.2.1⟩) hMax hFit hY B hB₀ D hD
    (hp.mono fun _ hi => ⟨hi.1,hi.2.2.2.1,hi.2.2.2.2.1,hi.2.2.2.2.2.2.2.1,hi.2.2.2.2.2.2.2.2⟩)
    _ hq hwf
  intro δ hδ
  filter_upwards [hPay δ hδ,hp] with i hi hj
  intro hBudget
  rw [hj.2.2.2.2.2.2.1,show R i = ρ i from ite_eq_left hBudget] at hi
  exact hi

end Window.Location
