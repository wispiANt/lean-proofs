module

public import Joined.Location.ExpansionStagePayment
public import Joined.Location.LocationClipIntervals
public import Joined.Location.LocationStageGeometry
public import Joined.Location.PathProbabilities
public import Joined.Location.WeightedTwoLegPath

@[expose] public section

namespace Window.Location

open Finset Filter

noncomputable def locationCoreWidth (a : Parameters) (ε : ℝ) : ℕ :=
  a.n-locationEndSteps a ε

noncomputable def locationExpansionCount (a : Parameters) (ε : ℝ) : ℕ :=
  a.r*a.d-locationCoreWidth a ε

theorem location_path_widths {s : Sequence} (hs : s.Base) (ε : ℝ) (hε : 0 ≤ ε) (i : ℕ) :
    let a := s.params i
    let h := locationEndSteps a ε
    let M := locationCoreWidth a ε
    let J := locationExpansionCount a ε
    let L := a.r*a.d
    M+h = a.n ∧ M+J = L ∧ a.N₀ ≤ M ∧ a.d ≤ M ∧ 0 < M ∧ 0 < L := by
  intro a h M J L
  have hh : h ≤ a.t := by
    unfold h locationEndSteps
    exact (Nat.floor_mono (sub_le_self _ (by positivity : 0 ≤ 3*ε*(a.r:ℝ)))).trans_eq (Nat.floor_natCast _)
  have hn : a.t+a.d ≤ a.n := (hs.1 i).1.2.2
  have hnL : a.n ≤ L := by
    have h := (hs.1 i).2.2.1
    change 0 ≤ (L:ℤ)-(a.n:ℤ) at h
    exact_mod_cast sub_nonneg.mp h
  have hM : M ≤ a.n := Nat.sub_le _ _
  have hN : a.N₀ ≤ M := Nat.sub_le_sub_left hh a.n
  have hMD := (location_stage_width_bound hs i M hN (hM.trans hnL)).2
  have hML : M ≤ L := hM.trans hnL
  have hH : h ≤ a.n := hh.trans ((Nat.le_add_right a.t a.d).trans hn)
  have hdM : a.d ≤ M := (Nat.le_add_right a.d 2).trans hMD
  have hMp : 0 < M := (by omega : 0 < a.d+2).trans_le hMD
  exact ⟨Nat.sub_add_cancel hH,Nat.add_sub_of_le hML,hN,hdM,hMp,hMp.trans_le hML⟩

/-- The family test in the initial coordinate type of the weighted path. -/
noncomputable def locationPathInitial {s : Sequence} (hs : s.Base) (ε : ℝ) (hε : 0 ≤ ε) (i : ℕ) :
    Test (locationCoreWidth (s.params i) ε+locationEndSteps (s.params i) ε) :=
  cast (congrArg Test (location_path_widths hs ε hε i).1.symm) (familyTest (s.family i))

private theorem cast_test_shifted {l m d : ℕ} (h : l = m) (f : Test l) (hf : ShiftedTest (d := d) f) :
    ShiftedTest (d := d) (cast (congrArg Test h) f) := by
  subst m
  exact hf

theorem location_path_initial_shifted {s : Sequence} (hs : s.Base) (ε : ℝ) (hε : 0 ≤ ε) (i : ℕ)
    (hf : ShiftedTest (d := (s.params i).d) (familyTest (s.family i))) :
    ShiftedTest (d := (s.params i).d) (locationPathInitial hs ε hε i) :=
  cast_test_shifted (location_path_widths hs ε hε i).1.symm _ hf

/-- The actual left weights at a contraction stage are the original
monotone masses averaged on the current mesh and normalized. -/
noncomputable def locationPathLeft {s : Sequence} (hs : s.Base) (ε : ℝ) (hε : 0 ≤ ε) (i : ℕ)
    (w : Fin ((s.params i).r*(s.params i).d) → ℝ) (j : ℕ) :
    Fin (locationCoreWidth (s.params i) ε+(locationEndSteps (s.params i) ε-(j+1))+1) → ℝ :=
  meshProbability (location_path_widths hs ε hε i).2.2.2.2.2 w

/-- Choose the suffix probability mixture for each expansion stage. -/
noncomputable def locationPathRight {s : Sequence} (hs : s.Base) (ε : ℝ) (hε : 0 ≤ ε) (i : ℕ)
    (w : Fin ((s.params i).r*(s.params i).d) → ℝ) (hw : Monotone w) (j : ℕ) : ℕ → ℝ :=
  Classical.choose (mesh_probability_suffix_mixture
    (m := locationCoreWidth (s.params i) ε+j)
    (Nat.lt_of_lt_of_le (location_path_widths hs ε hε i).2.2.2.2.1 (Nat.le_add_right _ _))
    (location_path_widths hs ε hε i).2.2.2.2.2 w hw)

theorem location_path_right_properties {s : Sequence} (hs : s.Base) (ε : ℝ) (hε : 0 ≤ ε) (i : ℕ)
    (w : Fin ((s.params i).r*(s.params i).d) → ℝ) (hw : Monotone w) (j : ℕ) :
    let M := locationCoreWidth (s.params i) ε+j
    let p := meshProbability (m := M) (location_path_widths hs ε hε i).2.2.2.2.2 w
    let mass := locationPathRight hs ε hε i w hw j
    (∀ k ∈ range M, 0 ≤ mass k) ∧ (∑ k ∈ range M,mass k = 1) ∧
      (∀ x : Fin M, p x = ∑ k ∈ range M,
        if x ∈ (initialSegment M (M-(k+1)))ᶜ then mass k/(k+1:ℝ) else 0) ∧
      (∀ q, (∀ x y : Fin M, M-q ≤ x.val → M-q ≤ y.val → p x = p y) →
        ∀ k ∈ range M, k+1 < q → k+1 < M → mass k = 0) :=
  Classical.choose_spec (mesh_probability_suffix_mixture
    (m := locationCoreWidth (s.params i) ε+j)
    (Nat.lt_of_lt_of_le (location_path_widths hs ε hε i).2.2.2.2.1 (Nat.le_add_right _ _))
    (location_path_widths hs ε hε i).2.2.2.2.2 w hw)

end Window.Location

namespace Window.Location

open Finset

private theorem capped_test_source_cast {L n n' d : ℕ} (he : n = n') (hd : d ≤ n)
    (h : ℕ) (f : Test n') :
    cappedTest (L := L) hd h (cast (congrArg Test he.symm) f) =
      cappedTest (show d ≤ n' from he ▸ hd) h f := by
  subst n'
  rfl

private theorem expectation_cast_test {n n' d : ℕ} (he : n = n') (f : Test n') :
    expectation (slice n d) (cast (congrArg Test he.symm) f) = expectation (slice n' d) f := by
  subst n'
  rfl

/-- The discrete total gain of the concrete two-leg weighted path is
bounded above by the location capped gain. -/
theorem location_weighted_path_total_gain {s : Sequence} (hs : s.Base) (ε : ℝ) (hε : 0 ≤ ε) (i : ℕ)
    (hf : ShiftedTest (d := (s.params i).d) (familyTest (s.family i)))
    (u v : Fin ((s.params i).r*(s.params i).d) → ℝ) (hv : Monotone v) :
    let a := s.params i
    let M := locationCoreWidth a ε
    let J := locationExpansionCount a ε
    let f := locationPathInitial hs ε hε i
    let g := contractionPathFinal (locationPathLeft hs ε hε i u) f
    let F := expansionPath (locationPathRight hs ε hε i v hv) g J
    expectation (slice (M+J) a.d) F-expectation (slice a.n a.d) (familyTest (s.family i)) ≤
      locationGain hs ε i := by
  intro a M J f g F
  let L := a.r*a.d
  let h := locationEndSteps a ε
  let w := locationPathLeft hs ε hε i u
  let mass := locationPathRight hs ε hε i v hv
  obtain ⟨hN,hL,hM,hd,hM₀,hL₀⟩ := location_path_widths hs ε hε i
  have hd' : a.d ≤ M+h := hd.trans (Nat.le_add_right _ _)
  have hN' : M+h = a.n := hN
  have hdN : a.d ≤ a.n := hd'.trans_eq hN'
  have hMass (j : ℕ) : ∑ k,w j k = 1 :=
    mesh_probability_sum (Nat.succ_pos _) hL₀ u
  have hw (j : ℕ) (k : Fin (M+(h-(j+1))+1)) : 0 ≤ w j k :=
    mesh_probability_nonneg hL₀ u k
  have hMass' (j : ℕ) : ∑ k ∈ range (M+j),mass j k = 1 :=
    (location_path_right_properties hs ε hε i v hv j).2.1
  have hm (j k : ℕ) (hk : k ∈ range (M+j)) : 0 ≤ mass j k :=
    (location_path_right_properties hs ε hε i v hv j).1 k hk
  have hP : ∀ X ∈ slice (M+J) a.d, F X ≤ cappedTest hd' h f X := by
    intro X hX
    have hX' := mem_slice.mp hX
    have hf' := location_path_initial_shifted hs ε hε i hf
    simpa only [cappedTest,dite_eq_left hX'] using
      weighted_two_leg_capped hd w hMass hw mass hMass' hm f hf' J X hX'
  have hm' : expectation (slice (M+J) a.d) F ≤ expectation (slice (M+J) a.d) (cappedTest hd' h f) :=
    div_le_div_of_nonneg_right (sum_le_sum hP) (Nat.cast_nonneg _)
  have hE : expectation (slice (M+J) a.d) (cappedTest hd' h f) =
      expectation (slice L a.d) (cappedTest hdN h (familyTest (s.family i))) := by
    change expectation (slice (M+J) a.d)
      (cappedTest hd' h (cast (congrArg Test hN'.symm) (familyTest (s.family i)))) = _
    rw [capped_test_source_cast hN' hd' h (familyTest (s.family i))]
    exact congrArg (fun n => expectation (slice n a.d)
      (cappedTest hdN h (familyTest (s.family i)))) hL
  have hg : expectation (slice L a.d) (cappedTest hdN h (familyTest (s.family i))) =
      (locationHomogeneous s ε).average i (locationG0 s hs ε i) :=
    (cell_average_mean a.d (cellIndex (locationCellWidth a ε)) _).symm
  have hf₀ : expectation (slice a.n a.d) (familyTest (s.family i)) =
      (locationHomogeneous s ε).average i (locationF0 s ε i) := by
    have hn : a.n ≤ L := by
      have hu := (hs.1 i).2.2.1
      change 0 ≤ (L:ℤ)-(a.n:ℤ) at hu
      exact_mod_cast sub_nonneg.mp hu
    exact ((cell_average_mean a.d (cellIndex (locationCellWidth a ε))
      (deletionTest a.d (familyTest (s.family i)))).trans
        (deletion_test_mean hdN hn _)).symm
  rw [hf₀]
  exact sub_le_sub_right (hm'.trans_eq (hE.trans hg)) _

end Window.Location

namespace Window.Location

open Finset

/-- The total capped gain bounds the error of every intermediate
weighted test from its uniform comparison, on either leg. -/
theorem location_weighted_path_l1 {s : Sequence} (hs : s.Base) (ε : ℝ) (hε : 0 ≤ ε) (i : ℕ)
    (hf : ShiftedTest (d := (s.params i).d) (familyTest (s.family i)))
    (u v : Fin ((s.params i).r*(s.params i).d) → ℝ) (hu : Antitone u) (hv : Monotone v) :
    let a := s.params i
    let M := locationCoreWidth a ε
    let h := locationEndSteps a ε
    let J := locationExpansionCount a ε
    let f := locationPathInitial hs ε hε i
    let w := locationPathLeft hs ε hε i u
    let mass := locationPathRight hs ε hε i v hv
    let g := contractionPathFinal w f
    (expectation (slice M a.d) (fun X => |g X-insertionTest f X|) ≤ locationGain hs ε i) ∧
    (∀ j (hj : j < h), expectation (slice (M+(h-(j+1))+1) a.d) (fun X =>
      |contractionStage w f j hj X-insertionTest f X|) ≤ locationGain hs ε i) ∧
    (∀ j ≤ J, expectation (slice (M+j) a.d) (fun X =>
      |expansionPath mass g j X-deletionTest a.d g X|) ≤ locationGain hs ε i) := by
  intro a M h J f w mass g
  obtain ⟨hN,_,_,hd,hM₀,hL₀⟩ := location_path_widths hs ε hε i
  have hMass (j : ℕ) : ∑ k,w j k = 1 := mesh_probability_sum (Nat.succ_pos _) hL₀ u
  have hw (j : ℕ) (k : Fin (M+(h-(j+1))+1)) : 0 ≤ w j k := mesh_probability_nonneg hL₀ u k
  have hW (j : ℕ) : Antitone (w j) := mesh_probability_antitone hL₀ u hu
  have hMass' (j : ℕ) : ∑ k ∈ range (M+j),mass j k = 1 :=
    (location_path_right_properties hs ε hε i v hv j).2.1
  have hm (j k : ℕ) (hk : k ∈ range (M+j)) : 0 ≤ mass j k :=
    (location_path_right_properties hs ε hε i v hv j).1 k hk
  have hf' := location_path_initial_shifted hs ε hε i hf
  have hg := contraction_path_final_shifted w hMass hw f hf'
  have hCore := contraction_path_final_l1_le hd w hMass hw hW f hf'
  have hRight := weighted_expansion_path_l1_le hd mass hMass' hm g hg J
  have hNon {N : ℕ} (G F : Test N) :
      0 ≤ expectation (slice N a.d) (fun X => |G X-F X|) :=
    div_nonneg (sum_nonneg fun _ _ => abs_nonneg _) (Nat.cast_nonneg _)
  have hNonL : 0 ≤ expectation (slice M a.d) g-expectation (slice (M+h) a.d) f :=
    (hNon g (insertionTest f)).trans hCore
  have hNonR : 0 ≤ expectation (slice (M+J) a.d) (expansionPath mass g J)-expectation (slice M a.d) g :=
    (hNon (expansionPath mass g 0) (deletionTest a.d g)).trans (hRight 0 (Nat.zero_le _))
  have hfMean : expectation (slice (M+h) a.d) f =
      expectation (slice a.n a.d) (familyTest (s.family i)) :=
    expectation_cast_test hN _
  have hAll := location_weighted_path_total_gain hs ε hε i hf u v hv
  have hAll' : expectation (slice (M+J) a.d) (expansionPath mass g J)-
      expectation (slice (M+h) a.d) f ≤ locationGain hs ε i := by
    rw [hfMean]
    exact hAll
  have hLBound : expectation (slice M a.d) g-expectation (slice (M+h) a.d) f ≤ locationGain hs ε i :=
    le_trans (by linarith only [hNonR]) hAll'
  have hRBound : expectation (slice (M+J) a.d) (expansionPath mass g J)-expectation (slice M a.d) g ≤
      locationGain hs ε i := le_trans (by linarith only [hNonL]) hAll'
  exact ⟨hCore.trans hLBound,
    fun j hj => (contraction_stage_l1_le hd w hMass hw hW f hf' j hj).trans hLBound,
    fun j hj => (hRight j hj).trans hRBound⟩

end Window.Location

namespace Window.Location

theorem location_path_initial_mean {s : Sequence} (hs : s.Base) (ε : ℝ) (hε : 0 ≤ ε) (i : ℕ) :
    expectation (slice (locationCoreWidth (s.params i) ε+locationEndSteps (s.params i) ε) (s.params i).d)
      (locationPathInitial hs ε hε i) =
    expectation (slice (s.params i).n (s.params i).d) (familyTest (s.family i)) :=
  expectation_cast_test (location_path_widths hs ε hε i).1 _

end Window.Location
