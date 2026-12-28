module

public import Joined.Location.GeneralWeightedPayment
public import Joined.Location.LocationPaymentMesh
public import Joined.Location.LocationSpentFit

@[expose] public section

namespace Window.Location

open Filter Finset
open scoped Topology

/-- The benchmark lower bound absorbs the finite-width term in the
centered dual norm of each endpoint payment. -/
theorem location_payment_inverse_rank {s : Sequence} (hs : s.Base) (hCase : LocationCase s)
    (ε : ℝ) (hY : ∀ᶠ i in atTop, 0 ≤ locationGain hs ε i) :
    ∀ᶠ i in atTop, (1:ℝ)/(s.params i).d ≤ 22500*(firstClipBudget hs ε i)^2 := by
  filter_upwards [location_benchmark_scale_lower hs hCase,
    (location_benchmark_scale_limit hs hCase).2,hY,
    (parameter_growth hs).2.eventually_gt_atTop 0] with i hScale hz hy hd
  let D := (s.params i).d
  let B := firstClipBudget hs ε i
  have hB : (s.params i).locationZ ≤ B := le_add_of_nonneg_left hy
  have h := hScale.trans (mul_le_mul_of_nonneg_right hB (Real.sqrt_nonneg (D:ℝ)))
  have hSq := mul_le_mul h h (by norm_num : (0:ℝ) ≤ 1/150) (by positivity : 0 ≤ B*√(D:ℝ))
  rw [show (B*√(D:ℝ))*(B*√(D:ℝ)) = B^2*(√(D:ℝ))^2 by ring,Real.sq_sqrt (Nat.cast_nonneg _)] at hSq
  exact (div_le_iff₀ (by exact_mod_cast hd)).2 (by nlinarith only [hSq])

/-- The two residual legs pay the exact unscaled first-clip cubics
once the initial spend is already represented by the seed. -/
theorem location_baseline_weighted_payment {s : Sequence} (hs : s.Base) (hCase : LocationCase s)
    (ε : ℝ) (hε : 0 < ε) (hε₁ : ε ≤ 1/1000)
    (g : (i : ℕ) → Test (s.params i).n)
    (hg : ∀ i, ShiftedTest (d := (s.params i).d) (g i))
    (v : (i : ℕ) → Fin ((s.params i).r*(s.params i).d) → ℝ)
    (C : ℝ) (hC : 0 < C)
    (hV : ∀ᶠ i in atTop, Monotone (v i) ∧ (∑ x,v i x) = 0 ∧
      (∑ x,(v i x)^2) = (s.params i).r ∧ maxAbs (v i) ≤ C*firstClipBudget hs ε i ∧
      (∀ x y, cellIndex (locationCellWidth (s.params i) ε) x =
        cellIndex (locationCellWidth (s.params i) ε) y → v i x = v i y))
    (hMax : Tendsto (fun i => maxAbs (v i)) atTop (𝓝 0))
    (hFit : Tendsto (fun i => testDistance (s.params i).d (g i)
      (insertionTest (halfspaceScore (v i)))) atTop (𝓝 0))
    (hY : ∀ᶠ i in atTop, 0 ≤ locationGain hs ε i)
    (hCap : Tendsto (fun i => pathCapGain hs i (locationRemainingSteps (s.params i) ε)
      (min_le_right _ _) (g i)) atTop (𝓝 0))
    (hB : ∀ᶠ i in atTop, 0 < firstClipBudget hs ε i) :
    ∀ δ > 0, ∀ᶠ i in atTop, paymentCubic (s.params i).r (v i)-δ*firstClipBudget hs ε i ≤
      √(2*Real.pi)*pathCapGain hs i (locationRemainingSteps (s.params i) ε)
        (min_le_right _ _) (g i) := by
  classical
  let H i := locationRemainingSteps (s.params i) ε
  have hH (i : ℕ) : H i ≤ (s.params i).t := min_le_right _ _
  let T i := (H i:ℝ)/(s.params i).r
  let U i := (pathExpansionCount (s.params i) (H i):ℝ)/(s.params i).r
  let B := firstClipBudget hs ε
  let u i := if Monotone (v i) then lowerPayment (v i) (s.params i).r (T i) else fun _ => 0
  let w i := if Monotone (v i) then upperPayment (v i) (s.params i).r (U i) else fun _ => 0
  have hMass : ∀ᶠ i in atTop, (2/3:ℝ) ≤ T i ∧ T i ≤ U i := by
    filter_upwards [location_remaining_payment_mass hs hCase ε hε hε₁,
      location_end_step_properties hs hCase ε hε hε₁] with i hi ht
    have he : H i = locationEndSteps (s.params i) ε-locationExtremeSteps (s.params i) ε :=
      min_eq_left ((Nat.sub_le _ _).trans ht.1)
    simpa only [T,U,he] using hi
  have hH₀ : ∀ᶠ i in atTop, 0 < H i := by
    filter_upwards [hMass] with i hi
    by_contra! hh
    have h0 : H i = 0 := by omega
    have h := hi.1
    simp only [T,h0,Nat.cast_zero,zero_div] at h
    norm_num at h
  have hu (i : ℕ) : Antitone (u i) := by
    unfold u
    split
    · exact lower_payment_antitone _ _ _ (Nat.cast_nonneg _) ‹Monotone _›
    · exact antitone_const
  have hw (i : ℕ) : Monotone (w i) := by
    unfold w
    split
    · exact upper_payment_monotone _ _ _ (Nat.cast_nonneg _) ‹Monotone _›
    · exact monotone_const
  let D := C^2+22500
  have hD : 0 < D := by unfold D; positivity
  have hProps : ∀ᶠ i in atTop, let a := s.params i
      let L := a.r*a.d
      (∀ x, 0 ≤ u i x ∧ 0 ≤ w i x) ∧ (∑ x,u i x) = T i ∧ (∑ x,w i x) = U i ∧
      (a.r:ℝ)*(∑ x,(u i x-T i/L)^2) ≤ D*(B i)^2 ∧
      (a.r:ℝ)*(∑ x,(w i x-U i/L)^2) ≤ D*(B i)^2 ∧
      (∑ x,v i x*(w i x-u i x)) = paymentCubic a.r (v i) ∧
      (∀ x y, v i x = v i y → w i x = w i y) := by
    filter_upwards [hV,hMass,hB,(parameter_growth hs).2.eventually_gt_atTop 0,
      location_payment_inverse_rank hs hCase ε hY] with i hi hM hb hd hInv
    let a := s.params i
    let L := a.r*a.d
    have hr : (0:ℝ) < a.r := by exact_mod_cast ((by decide : 0 < 3).trans_le (hs.1 i).1.1)
    have hL : 0 < L := Nat.mul_pos (by exact_mod_cast hr) hd
    have hMax' (x : Fin L) : |v i x| ≤ C*B i := by
      have h := le_sup (f := fun y => (|v i y|).toNNReal) (mem_univ x)
      have hM : |v i x| ≤ maxAbs (v i) := by
        unfold maxAbs
        rw [← Real.coe_toNNReal _ (abs_nonneg (v i x))]
        exact NNReal.coe_le_coe.mpr h
      exact hM.trans hi.2.2.2.1
    have hp := baseline_payment_properties (v i) a.r (T i) (U i) (C*B i)
      hr hL hM.1 ((by norm_num : (1/3:ℝ) ≤ 2/3).trans (hM.1.trans hM.2))
      (mul_nonneg hC.le hb.le) hi.1 hMax' hi.2.1 hi.2.2.1
    have he : (a.r:ℝ)/(L:ℝ) = 1/(a.d:ℝ) := by
      have hd' : (0:ℝ) < a.d := by exact_mod_cast hd
      unfold L
      rw [Nat.cast_mul]
      field_simp
    have hd' : (C*B i)^2+(a.r:ℝ)/L ≤ D*(B i)^2 := by
      rw [he, mul_pow]
      linarith only [hInv,show D*(B i)^2 = C^2*(B i)^2+22500*(B i)^2 by unfold D; ring]
    have hu' : u i = lowerPayment (v i) a.r (T i) := ite_eq_left hi.1
    have hw' : w i = upperPayment (v i) a.r (U i) := ite_eq_left hi.1
    simp only [hu',hw']
    exact ⟨hp.1,hp.2.1,hp.2.2.1,hp.2.2.2.1.trans hd',hp.2.2.2.2.1.trans hd',
      hp.2.2.2.2.2.1,fun x y h => (hp.2.2.2.2.2.2 x y h).2⟩
  obtain ⟨hQ,hFlat⟩ := location_payment_mesh_flat hs hCase ε hε hε₁ H hH w
    ((hProps.and hV).mono fun i hi x y h => hi.1.2.2.2.2.2.2 x y (hi.2.2.2.2.2 x y h))
  have hFit' := path_initial_fit_general hs H hH g (fun i => halfspaceScore (v i)) hFit
  have hPay := weighted_payment_general hs H hH hH₀ g hg u w v hu hw
    (hV.mono fun _ hi => ⟨hi.1,hi.2.1,hi.2.2.1⟩) hMax hFit' hCap B hB D hD
    (hProps.mono fun _ hi => ⟨hi.1,hi.2.1,hi.2.2.1,hi.2.2.2.1,hi.2.2.2.2.1⟩)
    _ hQ hFlat
  intro δ hδ
  filter_upwards [hPay δ hδ,hProps] with i hi hp
  rw [hp.2.2.2.2.2.1] at hi
  exact hi

end Window.Location
