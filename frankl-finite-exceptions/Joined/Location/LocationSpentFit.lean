module

public import Joined.Location.EndSpendFit
public import Joined.Location.EndSpendOrder
public import Joined.Location.GeneralPathRegression
public import Joined.Location.InitialSpendPath
public import Joined.Location.LocationSpendRegression
public import Joined.Location.LocationUniformFit

@[expose] public section

namespace Window.Location

open Filter Finset
open scoped Topology

/-- Off the eventual strip geometry the original test defines the
seed, so the shiftedness hypothesis is available at every index. -/
noncomputable def locationSpendSeed (s : Sequence) (hs : s.Base) (ε : ℝ)
    (B : ℕ → ℕ) (σ : Bool) (j : ℕ) : Test (s.params j).n :=
  if locationExtremeSteps (s.params j) ε ≤ (s.params j).t ∧
      locationExtremeSteps (s.params j) ε ≤ B j ∧ B j ≤ (s.params j).n then
    locationSpentTest s hs ε j (B j) σ
  else familyTest (s.family j)

noncomputable def locationRemainingSteps (a : Parameters) (ε : ℝ) : ℕ :=
  min (locationEndSteps a ε-locationExtremeSteps a ε) a.t

/-- The expected distance between ordered tests equals their mean gain. -/
theorem test_distance_of_order {L d : ℕ} (f g : Test L)
    (hfg : ∀ X ∈ slice L d, g X ≤ f X) :
    testDistance d f g = expectation (slice L d) f-expectation (slice L d) g := by
  unfold testDistance expectation
  rw [← sub_div,← sum_sub_distrib]
  congr 1
  exact sum_congr rfl fun X hX => abs_of_nonneg (sub_nonneg.mpr (hfg X hX))

private theorem path_cap_gain_congr {s : Sequence} (hs : s.Base) (j : ℕ)
    {h h' : ℕ} (hh : h ≤ (s.params j).t) (hh' : h' ≤ (s.params j).t)
    (he : h = h') (g : Test (s.params j).n) :
    pathCapGain hs j h hh g = pathCapGain hs j h' hh' g := by
  subst h'
  rfl

set_option maxHeartbeats 900000 in
/-- The new seed is shifted, and its gain is paid from the original
cap. Its distance to the original family vanishes by the binary
round trip comparison and the cap gain limit. -/
theorem location_spend_seed_properties {s : Sequence} (hs : s.Base) (hCase : LocationCase s)
    (hf : DiffuseClose s (fun i => familyTest (s.family i)))
    (ε : ℝ) (hε : 0 < ε) (hε₁ : ε ≤ 1/1000)
    (B : ℕ → ℕ) (σ : Bool)
    (hB : ∀ᶠ j in atTop, locationExtremeSteps (s.params j) ε ≤ B j ∧ B j ≤ (s.params j).n)
    (hY : Tendsto (locationGain hs ε) atTop (𝓝 0)) :
    let g := locationSpendSeed s hs ε B σ
    let h j := locationRemainingSteps (s.params j) ε
    let hh (j : ℕ) : h j ≤ (s.params j).t := min_le_right _ _
    (∀ j, ShiftedTest (d := (s.params j).d) (g j)) ∧
    (∀ᶠ j in atTop, g j = locationSpentTest s hs ε j (B j) σ ∧
      0 ≤ expectation (slice (s.params j).n (s.params j).d) (g j)-
        expectation (slice (s.params j).n (s.params j).d) (familyTest (s.family j)) ∧
      0 ≤ pathCapGain hs j (h j) (hh j) (g j) ∧
      expectation (slice (s.params j).n (s.params j).d) (g j)-
        expectation (slice (s.params j).n (s.params j).d) (familyTest (s.family j))+
        pathCapGain hs j (h j) (hh j) (g j) ≤ locationGain hs ε j) ∧
    Tendsto (fun j => testDistance (s.params j).d (g j) (familyTest (s.family j))) atTop (𝓝 0) ∧
    Tendsto (fun j => pathCapGain hs j (h j) (hh j) (g j)) atTop (𝓝 0) := by
  intro g h hh
  let f j := familyTest (s.family j)
  let k j := min (locationExtremeSteps (s.params j) ε) (s.params j).t
  have hk j : k j ≤ (s.params j).t := min_le_right _ _
  have hShift (j : ℕ) : ShiftedTest (d := (s.params j).d) (g j) := by
    let a := s.params j
    let i := locationExtremeSteps a ε
    have ht : a.t+a.d ≤ a.n := (hs.1 j).1.2.2
    have hd : a.d ≤ a.n := by omega
    unfold g locationSpendSeed
    split
    · rename_i hi
      change i ≤ a.t ∧ i ≤ B j ∧ B j ≤ a.n at hi
      unfold locationSpentTest
      cases σ
      · simp only [Bool.false_eq_true,ite_false]
        exact left_end_test_shifted _ (Nat.sub_le _ _) (by omega : a.d ≤ a.n-i)
          (by rw [card_initialSegment hi.2.2]; omega) (f j) (hf.1 j)
      · simp only [ite_true]
        exact right_end_test_shifted hd i (f j) (hf.1 j)
    · exact hf.1 j
  have hStep := location_extreme_step_properties hs hCase ε hε hε₁
  have hEnd := location_end_step_properties hs hCase ε hε hε₁
  have hKey : ∀ᶠ j in atTop, let a := s.params j
      let F := if σ then insertionTest (deletionTest (L := a.n+k j) a.d (f j))
        else deletionTest a.d (insertionTest (n := a.n-k j) (f j))
      let S := slice a.n a.d
      g j = locationSpentTest s hs ε j (B j) σ ∧
      (∀ X ∈ S, F X ≤ g j X) ∧ expectation S F = expectation S (f j) ∧
      0 ≤ pathCapGain hs j (h j) (hh j) (g j) ∧
      expectation S (g j)-expectation S (f j)+pathCapGain hs j (h j) (hh j) (g j) ≤ locationGain hs ε j := by
    filter_upwards [hB,hStep,hEnd] with j hB hStep hEnd
    intro a F S
    let i := locationExtremeSteps a ε
    have ht : a.t+a.d ≤ a.n := (hs.1 j).1.2.2
    have hi : i ≤ a.t := hStep.2.1.trans hEnd.1
    have hd : a.d ≤ a.n := by omega
    have hdi : a.d ≤ a.n-i := by omega
    have hk' : k j = i := min_eq_left hi
    have hSpend : i ≤ locationEndSteps a ε := hStep.2.1
    have hK : h j = locationEndSteps a ε-i := min_eq_left ((Nat.sub_le _ _).trans hEnd.1)
    have hg : g j = locationSpentTest s hs ε j (B j) σ := ite_eq_left ⟨hi,hB.1,hB.2⟩
    have hDom (X : Row a.n) (hX : X ∈ S) : g j X ≤ cappedTest hd i (f j) X := by
      rw [hg,cappedTest,dite_eq_left (mem_slice.mp hX)]
      unfold locationSpentTest
      cases σ
      · simp only [Bool.false_eq_true,ite_false]
        have hiN : i ≤ a.n := by omega
        have heq : a.n-(a.n-i) = i := Nat.sub_sub_self hiN
        have hNB : a.n-(a.n-i) ≤ B j := heq.trans_le hB.1
        exact left_end_test_dominated _ (Nat.sub_le _ _) hdi heq.le
          (by rw [card_initialSegment hB.2]; exact hNB) _ (mem_slice.mp hX) (f j) (hf.1 j)
      · simp only [ite_true]
        exact right_end_test_dominated hd le_rfl _ (mem_slice.mp hX) (f j) (hf.1 j)
    have hCap := location_cap_gain_after_spend hs ε j i hEnd.1 hSpend (g j) (hShift j) (hf.1 j) hDom
    refine ⟨hg,?_,?_,?_,?_⟩
    · intro X hX
      rw [hg]
      change (if σ then insertionTest (deletionTest (L := a.n+k j) a.d (f j)) else
        deletionTest a.d (insertionTest (n := a.n-k j) (f j))) X ≤ _
      rw [hk']
      unfold locationSpentTest
      cases σ
      · exact left_spend_dominates_round_trip hB.2 hB.1 (f j) (hf.1 j) X (mem_slice.mp hX)
      · exact right_spend_dominates_round_trip hd (f j) (hf.1 j) X (mem_slice.mp hX)
    · change expectation S (if σ then insertionTest (deletionTest (L := a.n+k j) a.d (f j)) else
        deletionTest a.d (insertionTest (n := a.n-k j) (f j))) = _
      rw [hk']
      cases σ
      · simp only [Bool.false_eq_true,ite_false]
        rw [deletion_test_mean hdi (Nat.sub_le _ _), insertion_test_mean hdi (Nat.sub_le _ _)]
      · simp only [ite_true]
        rw [insertion_test_mean hd (Nat.le_add_right _ _), deletion_test_mean hd (Nat.le_add_right _ _)]
    · rw [path_cap_gain_congr hs j (hh j) ((Nat.sub_le _ _).trans hEnd.1) hK (g j)]
      exact hCap.1
    · rw [path_cap_gain_congr hs j (hh j) ((Nat.sub_le _ _).trans hEnd.1) hK (g j)]
      exact hCap.2
  have hNon : ∀ᶠ j in atTop, 0 ≤ expectation (slice (s.params j).n (s.params j).d) (g j)-
      expectation (slice (s.params j).n (s.params j).d) (f j) := by
    filter_upwards [hKey] with j hj
    apply sub_nonneg.mpr
    rw [← hj.2.2.1]
    unfold expectation
    exact div_le_div_of_nonneg_right (sum_le_sum hj.2.1) (Nat.cast_nonneg _)
  have hD : ∀ᶠ j in atTop, let a := s.params j
      let F := if σ then insertionTest (deletionTest (L := a.n+k j) a.d (f j))
        else deletionTest a.d (insertionTest (n := a.n-k j) (f j))
      testDistance a.d (g j) (f j) ≤ locationGain hs ε j+testDistance a.d F (f j) := by
    filter_upwards [hKey] with j hj
    intro a F
    refine (test_distance_triangle (g j) F (f j)).trans ?_
    rw [test_distance_of_order _ _ hj.2.1,hj.2.2.1]
    exact add_le_add (by linarith only [hj.2.2.2.1,hj.2.2.2.2]) (le_refl _)
  have hFit := location_round_trip_fit hs hf k hk
  refine ⟨hShift,(hKey.and hNon).mono fun _ hi => ⟨hi.1.1,hi.2,hi.1.2.2.2⟩,?_,?_⟩
  · apply squeeze_zero' (.of_forall fun _ => by unfold testDistance expectation; positivity) hD
    cases σ
    · simpa only [Bool.false_eq_true,ite_false,add_zero] using hY.add hFit.1
    · simpa only [ite_true,add_zero] using hY.add hFit.2
  · apply squeeze_zero' (hKey.mono fun _ hi => hi.2.2.2.1) _ hY
    exact (hKey.and hNon).mono fun _ hi => by linarith only [hi.1.2.2.2.2,hi.2]

end Window.Location
