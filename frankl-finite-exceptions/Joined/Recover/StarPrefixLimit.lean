module

public import Joined.Recover.HitTail
public import Joined.Recover.SectionSubsequence

@[expose] public section

open Set Finset Filter MeasureTheory LastTools
open scoped Topology

namespace Window.Recover

/-- A slice hits a specified strip with probability at most its mean count. -/
theorem slice_hit_strip (a : Parameters) (ha : a.Valid) (H : Row a.n) :
    (sliceMeasure a).real {X | 0 < (X ∩ H).card} ≤ a.p*H.card := by
  classical
  let U : Row a.n := univ
  have hd : a.d ≤ U.card := by simpa [U] using (Nat.le_add_left _ _).trans ha.2.2
  have hMass : (sliceMeasure a).real {X | 0 < (X ∩ H).card} = sprob U a.d (fun X => 0 < (X ∩ H).card) := by
    simp only [Measure.real,sliceMeasure,Measure.uniformOfFinset_apply,Set.mem_ofPred_eq,
      ENNReal.toReal_div,ENNReal.toReal_natCast,sprob,smean,Finset.expect_eq_sum_div_card,Window.slice,U]
    have hIte (X : Row a.n) :
        (@ite ℝ (0 < (X ∩ H).card) (Classical.propDecidable _) 1 0) =
        (@ite ℝ (0 < (X ∩ H).card) (Nat.decLt _ _) 1 0) := by
      by_cases h : 0 < (X ∩ H).card <;> simp [h]
    simp_rw [hIte]
    exact congrArg (fun x : ℝ => x/(((Finset.univ : Row a.n).powersetCard a.d).card : ℝ))
      (Finset.sum_boole (R := ℝ) (fun X : Row a.n => 0 < (X ∩ H).card)
        ((Finset.univ : Row a.n).powersetCard a.d)).symm
  rw [hMass]
  let c (x : Fin a.n) : ℝ := if x ∈ H then 1 else 0
  have hc (X : Row a.n) : (∑ x ∈ X, c x) = ((X ∩ H).card : ℝ) := by
    simp [c,← sum_filter,filter_mem_eq_inter]
  have hU : ∑ x ∈ U, c x = (H.card : ℝ) := by simp [c,U,← sum_filter]
  have h := smean_linear hd c
  rw [show (fun X => ∑ x ∈ X, c x) = fun X => ((X ∩ H).card : ℝ) from funext hc,hU] at h
  have hP : sprob U a.d (fun X => 0 < (X ∩ H).card) ≤ smean U a.d (fun X => (X ∩ H).card) := by
    unfold sprob
    apply smean_mono
    intro X _ _
    split_ifs with hX
    · exact_mod_cast hX
    · positivity
  refine hP.trans_eq ?_
  simpa only [U,card_univ,Fintype.card_fin,Parameters.p] using h

/-- For two initial segments, a row avoiding the shorter one and hitting
the longer one must hit the strip between their cuts. -/
theorem prefix_hit_transfer (a : Parameters) (ha : a.Valid) (D : Family a.n)
    {y : ℕ} (hy : y ≤ a.n) :
    (sliceMeasure a).real {X | X ∈ D ∧ 0 < Window.prefixCount a.t X} ≤
      (sliceMeasure a).real {X | X ∈ D ∧ 0 < Window.prefixCount y X}+
      a.p*|((a.t : ℝ)-y)| := by
  letI := isProbabilityMeasure_sliceMeasure a ha
  let A := initialSegment a.n a.t
  let B := initialSegment a.n y
  let H := A \ B
  have ht : a.t ≤ a.n := (Nat.le_add_right _ _).trans ha.2.2
  have hSub :
      {X | X ∈ D ∧ 0 < Window.prefixCount a.t X} ⊆
       {X | X ∈ D ∧ 0 < Window.prefixCount y X} ∪ {X | 0 < (X ∩ H).card} := by
    intro X ⟨hX,hA⟩
    obtain ⟨x,hx⟩ := card_pos.mp hA
    by_cases hx' : x ∈ B
    · exact Or.inl ⟨hX,card_pos.mpr ⟨x,mem_inter.mpr ⟨(mem_inter.mp hx).1,hx'⟩⟩⟩
    · exact Or.inr (card_pos.mpr ⟨x,mem_inter.mpr ⟨(mem_inter.mp hx).1,
        mem_sdiff.mpr ⟨(mem_inter.mp hx).2,hx'⟩⟩⟩)
  have hH : (H.card : ℝ) ≤ |((a.t : ℝ)-y)| := by
    by_cases h : y ≤ a.t
    · have hB : B ⊆ A := fun x hx => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hx).2.trans_le h⟩
      have hCard : H.card = a.t-y := by
        unfold H A B
        rw [card_sdiff_of_subset hB,card_initialSegment ht,card_initialSegment hy]
      rw [hCard]
      rw [Nat.cast_sub h,abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast h))]
    · have hA : A ⊆ B := fun x hx => mem_filter.mpr
        ⟨mem_univ _,(mem_filter.mp hx).2.trans_le (le_of_not_ge h)⟩
      simp [H,sdiff_eq_empty_iff_subset.mpr hA]
  refine ((measureReal_mono hSub).trans (measureReal_union_le _ _)).trans ?_
  exact add_le_add_right ((slice_hit_strip a ha H).trans (mul_le_mul_of_nonneg_left hH (by unfold Parameters.p; positivity))) _

theorem star_recovery_of_hit_mass (s : Sequence) (hs : s.Base) {lam₀ : ℝ} (hCase : CaseS s lam₀)
    (y : ℕ → ℕ) (hy : ∀ᶠ i in atTop, y i ≤ (s.params i).n)
    (hY : Tendsto (fun i => (y i : ℝ)/(s.params i).r) atTop (𝓝 lam₀))
    (hMass : Tendsto (fun i => (sliceMeasure (s.params i)).real {X | X ∈ s.family i ∧
      0 < Window.prefixCount (y i) X}) atTop (𝓝 0)) :
    ∀ᶠ i in atTop, s.family i = block (s.params i) 0 := by
  let a := s.params
  have hG := bounded_width_rate_geometry s hs
  have hRp : Tendsto (fun i => ((a i).r : ℝ)*(a i).p) atTop (𝓝 1) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa using (tendsto_const_nhds (x := (1 : ℝ))).add hs.2.2)
      (fun i => (hG i).2.2.2.2.2.1) (fun i => (hG i).2.2.2.2.2.2)
  have hDist : Tendsto (fun i => (a i).p*|((a i).t : ℝ)-y i|) atTop (𝓝 0) := by
    have h := hRp.mul (hCase.2.sub hY).abs
    simp only [sub_self,abs_zero,mul_zero] at h
    refine h.congr ?_
    intro i
    have hr : ((a i).r : ℝ) ≠ 0 := by
      exact_mod_cast ((by decide : 0 < 3).trans_le (hs.1 i).1.1).ne'
    change ((a i).r : ℝ)*(a i).p*|((a i).t : ℝ)/(a i).r-(y i : ℝ)/(a i).r| = _
    rw [← sub_div,abs_div,abs_of_nonneg (show (0 : ℝ) ≤ (a i).r from Nat.cast_nonneg _)]
    field_simp [hr] <;> ring
  have hT : Tendsto (fun i => (sliceMeasure (a i)).real {X | X ∈ s.family i ∧
      0 < Window.prefixCount (a i).t X}) atTop (𝓝 0) := by
    exact squeeze_zero' (Eventually.of_forall fun _ => measureReal_nonneg)
      (hy.mono fun i hi => prefix_hit_transfer (a i) (hs.1 i).1 (s.family i) hi)
      (by simpa only [zero_add] using hMass.add hDist)
  have hExtra (i : ℕ) :
      (sliceMeasure (a i)).real {X | X ∈ s.family i ∧ 0 < Window.prefixCount (a i).t X} =
      sliceFamilyMass (a i) (s.family i \ block (a i) 0) := by
    classical
    have H (X : Row (a i).n) (hX : X ∈ s.family i) :
        X ∈ block (a i) 0 ↔ Window.prefixCount (a i).t X = 0 := by
      have hD : X.card = (a i).d := (hs.1 i).2.2.2.2.2.1.1 X hX
      simp [block,width,hD,mem_slice]
    unfold sliceFamilyMass
    congr 1
    ext X
    simp only [Set.mem_ofPred_eq,mem_coe,Finset.mem_sdiff]
    exact ⟨fun ⟨hX,h⟩ => ⟨hX,fun hX' => (Nat.ne_of_gt h) ((H X hX).mp hX')⟩,
      fun ⟨hX,h⟩ => ⟨hX,Nat.pos_of_ne_zero (fun h0 => h ((H X hX).mpr h0))⟩⟩
  simp_rw [hExtra] at hT
  have hBlock := bounded_width_star_limit s hs hCase
  have hConv := hT.div hBlock (Real.exp_ne_zero _)
  rw [zero_div] at hConv
  apply bounded_width_exact_star s hs hCase
  refine hConv.congr ?_
  intro i
  have hSub : s.family i ⊆ Window.slice (a i).n (a i).d := by
    intro X hX
    exact mem_slice.mpr ((hs.1 i).2.2.2.2.2.1.1 X hX)
  change sliceFamilyMass (a i) (s.family i \ block (a i) 0) /
      sliceFamilyMass (a i) (block (a i) 0) = _
  rw [slice_measure_card _ _ (Finset.sdiff_subset.trans hSub),
    slice_measure_card _ (block (a i) 0) (filter_subset _ _)]
  have hD : (((a i).n.choose (a i).d : ℕ) : ℝ) ≠ 0 :=
    by exact_mod_cast (Nat.choose_pos ((Nat.le_add_left _ _).trans (hs.1 i).1.2.2)).ne'
  rw [div_div_div_cancel_right₀ hD]

end Window.Recover
