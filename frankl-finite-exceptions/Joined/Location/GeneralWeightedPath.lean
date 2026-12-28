module

public import Joined.Location.ConcreteWeightedPath

@[expose] public section

namespace Window.Location

open Finset

def pathCoreWidth (a : Parameters) (h : ℕ) : ℕ := a.n-h

def pathExpansionCount (a : Parameters) (h : ℕ) : ℕ := a.r*a.d-pathCoreWidth a h

theorem path_widths {s : Sequence} (hs : s.Base) (i h : ℕ) (hh : h ≤ (s.params i).t) :
    let a := s.params i
    let M := pathCoreWidth a h
    let J := pathExpansionCount a h
    let L := a.r*a.d
    M+h = a.n ∧ M+J = L ∧ a.N₀ ≤ M ∧ a.d ≤ M ∧ 0 < M ∧ 0 < L := by
  intro a M J L
  have hn : a.t+a.d ≤ a.n := (hs.1 i).1.2.2
  have hnL : a.n ≤ L := by exact_mod_cast sub_nonneg.mp (hs.1 i).2.2.1
  have hM : M ≤ a.n := Nat.sub_le _ _
  have hN : a.N₀ ≤ M := Nat.sub_le_sub_left hh a.n
  have hMD := (location_stage_width_bound hs i M hN (hM.trans hnL)).2
  have hML : M ≤ L := hM.trans hnL
  have hH : h ≤ a.n := hh.trans ((Nat.le_add_right a.t a.d).trans hn)
  have hdM : a.d ≤ M := (Nat.le_add_right a.d 2).trans hMD
  have hMp : 0 < M := (by omega : 0 < a.d+2).trans_le hMD
  exact ⟨Nat.sub_add_cancel hH,Nat.add_sub_of_le hML,hN,hdM,hMp,hMp.trans_le hML⟩

noncomputable def pathInitial {s : Sequence} (hs : s.Base) (i h : ℕ) (hh : h ≤ (s.params i).t)
    (f : Test (s.params i).n) : Test (pathCoreWidth (s.params i) h+h) :=
  cast (congrArg Test (path_widths hs i h hh).1.symm) f

private theorem general_cast_test_shifted {l m d : ℕ} (h : l = m) (f : Test l)
    (hf : ShiftedTest (d := d) f) : ShiftedTest (d := d) (cast (congrArg Test h) f) := by
  subst m
  exact hf

theorem path_initial_shifted {s : Sequence} (hs : s.Base) (i h : ℕ) (hh : h ≤ (s.params i).t)
    (f : Test (s.params i).n) (hf : ShiftedTest (d := (s.params i).d) f) :
    ShiftedTest (d := (s.params i).d) (pathInitial hs i h hh f) :=
  general_cast_test_shifted (path_widths hs i h hh).1.symm _ hf

noncomputable def pathLeft {s : Sequence} (hs : s.Base) (i h : ℕ) (hh : h ≤ (s.params i).t)
    (w : Fin ((s.params i).r*(s.params i).d) → ℝ) (j : ℕ) :
    Fin (pathCoreWidth (s.params i) h+(h-(j+1))+1) → ℝ :=
  meshProbability (path_widths hs i h hh).2.2.2.2.2 w

noncomputable def pathRight {s : Sequence} (hs : s.Base) (i h : ℕ) (hh : h ≤ (s.params i).t)
    (w : Fin ((s.params i).r*(s.params i).d) → ℝ) (hw : Monotone w) (j : ℕ) : ℕ → ℝ :=
  Classical.choose (mesh_probability_suffix_mixture
    (m := pathCoreWidth (s.params i) h+j)
    (Nat.lt_of_lt_of_le (path_widths hs i h hh).2.2.2.2.1 (Nat.le_add_right _ _))
    (path_widths hs i h hh).2.2.2.2.2 w hw)

theorem path_right_properties {s : Sequence} (hs : s.Base) (i h : ℕ) (hh : h ≤ (s.params i).t)
    (w : Fin ((s.params i).r*(s.params i).d) → ℝ) (hw : Monotone w) (j : ℕ) :
    let M := pathCoreWidth (s.params i) h+j
    let p := meshProbability (m := M) (path_widths hs i h hh).2.2.2.2.2 w
    let mass := pathRight hs i h hh w hw j
    (∀ k ∈ range M, 0 ≤ mass k) ∧ (∑ k ∈ range M,mass k = 1) ∧
      (∀ x : Fin M, p x = ∑ k ∈ range M,
        if x ∈ (initialSegment M (M-(k+1)))ᶜ then mass k/(k+1:ℝ) else 0) ∧
      (∀ q, (∀ x y : Fin M, M-q ≤ x.val → M-q ≤ y.val → p x = p y) →
        ∀ k ∈ range M, k+1 < q → k+1 < M → mass k = 0) :=
  Classical.choose_spec (mesh_probability_suffix_mixture
    (m := pathCoreWidth (s.params i) h+j)
    (Nat.lt_of_lt_of_le (path_widths hs i h hh).2.2.2.2.1 (Nat.le_add_right _ _))
    (path_widths hs i h hh).2.2.2.2.2 w hw)

noncomputable def pathCapGain {s : Sequence} (hs : s.Base) (i h : ℕ) (hh : h ≤ (s.params i).t)
    (f : Test (s.params i).n) : ℝ :=
  let a := s.params i
  let hd : a.d ≤ a.n := (path_widths hs i h hh).2.2.2.1.trans
    ((Nat.le_add_right _ h).trans_eq (path_widths hs i h hh).1)
  expectation (slice (a.r*a.d) a.d) (cappedTest hd h f)-expectation (slice a.n a.d) f

private theorem path_capped_test_source_cast {L n n' d : ℕ} (he : n = n') (hd : d ≤ n)
    (h : ℕ) (f : Test n') :
    cappedTest (L := L) hd h (cast (congrArg Test he.symm) f) =
      cappedTest (show d ≤ n' from he ▸ hd) h f := by
  subst n'
  rfl

private theorem path_expectation_cast_test {n n' d : ℕ} (he : n = n') (f : Test n') :
    expectation (slice n d) (cast (congrArg Test he.symm) f) = expectation (slice n' d) f := by
  subst n'
  rfl

theorem path_initial_mean {s : Sequence} (hs : s.Base) (i h : ℕ) (hh : h ≤ (s.params i).t)
    (f : Test (s.params i).n) :
    expectation (slice (pathCoreWidth (s.params i) h+h) (s.params i).d) (pathInitial hs i h hh f) =
      expectation (slice (s.params i).n (s.params i).d) f :=
  path_expectation_cast_test (path_widths hs i h hh).1 _

/-- The discrete total gain of the concrete two-leg weighted path is
bounded above by the location capped gain. -/
theorem weighted_path_total_gain_general {s : Sequence} (hs : s.Base) (i h : ℕ) (hh : h ≤ (s.params i).t)
    (F₀ : Test (s.params i).n) (hf : ShiftedTest (d := (s.params i).d) F₀)
    (u v : Fin ((s.params i).r*(s.params i).d) → ℝ) (hv : Monotone v) :
    let a := s.params i
    let M := pathCoreWidth a h
    let J := pathExpansionCount a h
    let f := pathInitial hs i h hh F₀
    let g := contractionPathFinal (pathLeft hs i h hh u) f
    let F := expansionPath (pathRight hs i h hh v hv) g J
    expectation (slice (M+J) a.d) F-expectation (slice a.n a.d) F₀ ≤
      pathCapGain hs i h hh F₀ := by
  intro a M J f g F
  let L := a.r*a.d
  let w := pathLeft hs i h hh u
  let mass := pathRight hs i h hh v hv
  obtain ⟨hN,hL,hM,hd,hM₀,hL₀⟩ := path_widths hs i h hh
  have hd' : a.d ≤ M+h := hd.trans (Nat.le_add_right _ _)
  have hN' : M+h = a.n := hN
  have hdN : a.d ≤ a.n := hd'.trans_eq hN'
  have hMass (j : ℕ) : ∑ k,w j k = 1 :=
    mesh_probability_sum (Nat.succ_pos _) hL₀ u
  have hw (j : ℕ) (k : Fin (M+(h-(j+1))+1)) : 0 ≤ w j k :=
    mesh_probability_nonneg hL₀ u k
  have hMass' (j : ℕ) : ∑ k ∈ range (M+j),mass j k = 1 :=
    (path_right_properties hs i h hh v hv j).2.1
  have hm (j k : ℕ) (hk : k ∈ range (M+j)) : 0 ≤ mass j k :=
    (path_right_properties hs i h hh v hv j).1 k hk
  have hP : ∀ X ∈ slice (M+J) a.d, F X ≤ cappedTest hd' h f X := by
    intro X hX
    have hX' := mem_slice.mp hX
    have hf' := path_initial_shifted hs i h hh F₀ hf
    simpa only [cappedTest,dite_eq_left hX'] using
      weighted_two_leg_capped hd w hMass hw mass hMass' hm f hf' J X hX'
  have hm' : expectation (slice (M+J) a.d) F ≤ expectation (slice (M+J) a.d) (cappedTest hd' h f) :=
    div_le_div_of_nonneg_right (sum_le_sum hP) (Nat.cast_nonneg _)
  have hE : expectation (slice (M+J) a.d) (cappedTest hd' h f) =
      expectation (slice L a.d) (cappedTest hdN h F₀) := by
    change expectation (slice (M+J) a.d)
      (cappedTest hd' h (cast (congrArg Test hN'.symm) F₀)) = _
    rw [path_capped_test_source_cast hN' hd' h F₀]
    exact congrArg (fun n => expectation (slice n a.d)
      (cappedTest hdN h F₀)) hL
  exact sub_le_sub_right (hm'.trans_eq hE) _

/-- The total capped gain bounds the error of every intermediate
weighted test from its uniform comparison, on either leg. -/
theorem weighted_path_l1_general {s : Sequence} (hs : s.Base) (i h : ℕ) (hh : h ≤ (s.params i).t)
    (F₀ : Test (s.params i).n) (hf : ShiftedTest (d := (s.params i).d) F₀)
    (u v : Fin ((s.params i).r*(s.params i).d) → ℝ) (hu : Antitone u) (hv : Monotone v) :
    let a := s.params i
    let M := pathCoreWidth a h
    let J := pathExpansionCount a h
    let f := pathInitial hs i h hh F₀
    let w := pathLeft hs i h hh u
    let mass := pathRight hs i h hh v hv
    let g := contractionPathFinal w f
    (expectation (slice M a.d) (fun X => |g X-insertionTest f X|) ≤ pathCapGain hs i h hh F₀) ∧
    (∀ j (hj : j < h), expectation (slice (M+(h-(j+1))+1) a.d) (fun X =>
      |contractionStage w f j hj X-insertionTest f X|) ≤ pathCapGain hs i h hh F₀) ∧
    (∀ j ≤ J, expectation (slice (M+j) a.d) (fun X =>
      |expansionPath mass g j X-deletionTest a.d g X|) ≤ pathCapGain hs i h hh F₀) := by
  intro a M J f w mass g
  obtain ⟨hN,_,_,hd,hM₀,hL₀⟩ := path_widths hs i h hh
  have hMass (j : ℕ) : ∑ k,w j k = 1 := mesh_probability_sum (Nat.succ_pos _) hL₀ u
  have hw (j : ℕ) (k : Fin (M+(h-(j+1))+1)) : 0 ≤ w j k := mesh_probability_nonneg hL₀ u k
  have hW (j : ℕ) : Antitone (w j) := mesh_probability_antitone hL₀ u hu
  have hMass' (j : ℕ) : ∑ k ∈ range (M+j),mass j k = 1 :=
    (path_right_properties hs i h hh v hv j).2.1
  have hm (j k : ℕ) (hk : k ∈ range (M+j)) : 0 ≤ mass j k :=
    (path_right_properties hs i h hh v hv j).1 k hk
  have hf' := path_initial_shifted hs i h hh F₀ hf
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
      expectation (slice a.n a.d) F₀ :=
    path_expectation_cast_test hN _
  have hAll := weighted_path_total_gain_general hs i h hh F₀ hf u v hv
  have hAll' : expectation (slice (M+J) a.d) (expansionPath mass g J)-
      expectation (slice (M+h) a.d) f ≤ pathCapGain hs i h hh F₀ := by
    rw [hfMean]
    exact hAll
  have hLBound : expectation (slice M a.d) g-expectation (slice (M+h) a.d) f ≤ pathCapGain hs i h hh F₀ :=
    le_trans (by linarith only [hNonR]) hAll'
  have hRBound : expectation (slice (M+J) a.d) (expansionPath mass g J)-expectation (slice M a.d) g ≤
      pathCapGain hs i h hh F₀ := le_trans (by linarith only [hNonL]) hAll'
  exact ⟨hCore.trans hLBound,
    fun j hj => (contraction_stage_l1_le hd w hMass hw hW f hf' j hj).trans hLBound,
    fun j hj => (hRight j hj).trans hRBound⟩


end Window.Location
