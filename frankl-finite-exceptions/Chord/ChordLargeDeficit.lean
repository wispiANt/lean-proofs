module

public import Chord.ChordEndpointGeometry
public import Chord.ChordUnitDeficit
public import Chord.IIDFractionalEnvelope
public import Chord.ChordEnvelopePersistence

@[expose] public section

/-! The large-deficit portion of the finite chord envelope, conditional
only on the unit-deficit alternative of the scalar condition. -/

open Filter MeasureTheory ProbabilityTheory Set unitInterval
open scoped Topology

namespace Chord

theorem maximalQuotaTail_attained {d : ℕ} {b x : ℝ} (hx : x ∈ Ioo 0 (d : ℝ)) :
    ∃ (μ : Measure ℝ) (_ : IsProbabilityMeasure μ),
      (∀ᵐ y ∂μ, y ∈ Icc (0 : ℝ) 1) ∧ (∫ y, y ∂μ) = x/(d : ℝ) ∧
      iidLowerTail d μ b = maximalQuotaTail d b x ∧ IsMaximizingIID d b (x/(d : ℝ)) μ := by
  have hd := hx.1.trans hx.2
  let m : I := ⟨x/(d : ℝ),div_nonneg hx.1.le hd.le,((div_lt_one hd).mpr hx.2).le⟩
  have hM : maximalQuotaTail d b x = maximizingIIDValue d b m := by
    unfold maximalQuotaTail
    rw [Set.projIcc_of_mem _ m.property]
  obtain ⟨ρ,hρ,hp⟩ := exists_realLaw_at_maximizingIIDValue d b m
  let μ := toRealLaw ρ
  have hmean : (∫ y, y ∂μ) = (m : ℝ) := congrArg Subtype.val hρ
  have htail : iidLowerTail d μ b = maximizingIIDValue d b m := hp
  refine ⟨μ,inferInstance,toRealLaw_support ρ,hmean,htail.trans hM.symm,?_⟩
  intro ν _ hν hνm
  rw [htail]
  exact iidLowerTail_le_maximizingIIDValue ν hν hνm

theorem maximalQuotaTail_lt_chord_at_unit_deficit {n k : ℕ} (hK : ChordKernelCondition)
    (hd : 7 ≤ n+1) (hk₀ : 0 < k) (hk : k < n) {b f : ℝ} (hb : b = k+f) (hf : f ∈ Ioo 0 1)
    (hx : b+1 ∈ Ioo 0 ((n+1 : ℕ) : ℝ))
    (hflarge : 2*((b+1)/(n+1 : ℕ)) < f*(1+1/(n+1 : ℕ))) :
    maximalQuotaTail (n+1) b (b+1) < quotaChordLevel hk (Ioo_subset_Ico_self hf) (b+1) := by
  let d := n+1
  let x := b+1
  let m := x/(d : ℝ)
  let p := quotaChordLevel hk (Ioo_subset_Ico_self hf) x
  have hd₀ : (0 : ℝ) < d := hx.1.trans hx.2
  have hxm : (d : ℝ)*m = x := mul_div_cancel₀ _ hd₀.ne'
  have hm₀ : 0 < m := div_pos hx.1 hd₀
  have hm₁ : m < 1 := (div_lt_one hd₀).mpr hx.2
  obtain ⟨μ,hμp,hμ,hm,hp,hmax⟩ := maximalQuotaTail_attained (d := d) (b := b) hx
  let := hμp
  have hpx : iidLowerTail d μ b = maximalQuotaTail d b x := hp
  change maximalQuotaTail d b x < p
  rw [← hpx]
  have hdδ : (d : ℝ)*m-b = 1 := by rw [hxm]; dsimp [x]; ring
  let U : UnitLaw m := ⟨μ,inferInstance,hμ,hm⟩
  have hp₁ : iidLowerTail d μ b < 1 := by
    have h := independentLowerTail_lt_one_of_mean_gt (fun _ : Fin d => U) (b := b)
      (by simp [Finset.sum_const,Fintype.card_fin,nsmul_eq_mul,hxm,x])
    simpa only [independentLowerTail,iidLowerTail_eq] using h
  by_cases hBern : ∀ᵐ y ∂μ, y ∈ ({0,1} : Set ℝ)
  · have hX := closedBinomialChord_gt_total_of_bernoulli hk μ hBern
      (m := ⟨m,hm₀.le,hm₁.le⟩) hm hm₀ hm₁ hb hf
    obtain ⟨hp,hpX⟩ := quotaChordLevel_spec hk (Ioo_subset_Ico_self hf) hx
    by_contra! h
    have hh := antitone_closedBinomialChord hk ⟨hf.1.le,hf.2.le⟩ h
    rw [hpX] at hh
    rw [hxm] at hX
    exact hX.not_ge hh
  · obtain ⟨L,_,hC⟩ := maximizingIID_supporting_line μ hμ hm hm₀ hm₁ hmax
    have hh := iid_chord_unit_deficit_of_kernel hK hd hk₀ hk μ hμ hm hm₀ hm₁ hb hf
      hdδ hflarge hp₁ hC hBern
    rwa [hxm] at hh

set_option maxHeartbeats 420000 in
theorem iid_chord_large_deficit_of_kernel {n k : ℕ} (hK : ChordKernelCondition)
    (hd : 7 ≤ n+1) (hk₀ : 0 < k) (hk : k < n)
    (μ : Measure ℝ) [IsProbabilityMeasure μ] (hμ : ∀ᵐ y ∂μ, y ∈ Icc (0 : ℝ) 1)
    {m b f : ℝ} (hm : (∫ y, y ∂μ) = m) (hm₀ : 0 < m) (hm₁ : m < 1)
    (hb : b = k+f) (hf : f ∈ Ioo 0 1)
    (hδ : 1 ≤ (n+1 : ℕ)*m-b) (hflarge : 2*((b+1)/(n+1 : ℕ)) < f*(1+1/(n+1 : ℕ))) :
    iidLowerTail (n+1) μ b < quotaChordLevel hk (Ioo_subset_Ico_self hf) ((n+1 : ℕ)*m) := by
  let d := n+1
  let x := (d : ℝ)*m
  let a := b+1
  let pₐ := quotaChordLevel hk (Ioo_subset_Ico_self hf) a
  let px := quotaChordLevel hk (Ioo_subset_Ico_self hf) x
  let M := maximalQuotaTail d b
  let E := chordExcess hk b f
  have hd₀ : (0 : ℝ) < d := by dsimp [d]; positivity
  have hxm : x/(d : ℝ) = m := mul_div_cancel_left₀ _ hd₀.ne'
  have hx : x ∈ Ioo 0 (d : ℝ) :=
    ⟨mul_pos hd₀ hm₀,by simpa [x] using mul_lt_mul_of_pos_left hm₁ hd₀⟩
  have ha₀ : 0 < a := by dsimp [a]; rw [hb]; linarith only [hf.1,Nat.cast_nonneg (α := ℝ) k]
  have ha : a ≤ x := by dsimp [a,x]; linarith only [hδ]
  have haD : a ∈ Ioo 0 (d : ℝ) := ⟨ha₀,ha.trans_lt hx.2⟩
  have hAt : M a < pₐ := maximalQuotaTail_lt_chord_at_unit_deficit hK hd hk₀ hk hb hf haD hflarge
  obtain ⟨hpₐ,hXa⟩ := quotaChordLevel_spec hk (Ioo_subset_Ico_self hf) haD
  obtain ⟨hpx,hXx⟩ := quotaChordLevel_spec hk (Ioo_subset_Ico_self hf) hx
  have hM (x' : ℝ) : M x' ∈ Icc (0 : ℝ) 1 :=
    maximizingIIDValue_mem
  have hAnti := maximalQuotaTail_antitone (Nat.cast_pos.mp hd₀) b
  have hpM : iidLowerTail d μ b ≤ M x := by
    unfold M maximalQuotaTail
    let m' : I := ⟨m,hm₀.le,hm₁.le⟩
    rw [hxm,Set.projIcc_of_mem _ m'.property]
    exact iidLowerTail_le_maximizingIIDValue μ hμ hm
  change iidLowerTail d μ b < px
  by_contra! h
  have hMx : px ≤ M x := h.trans hpM
  have hEx : 0 ≤ E x := by
    have hh := antitone_closedBinomialChord hk ⟨hf.1.le,hf.2.le⟩ hMx
    rw [hXx] at hh
    exact sub_nonneg.mpr hh
  have hEa : E a < 0 := by
    have hh := closedBinomialChord_strictAntiOn hk (Ioo_subset_Ico_self hf)
      (hM a) (Ioo_subset_Icc_self hpₐ) hAt
    rw [hXa] at hh
    exact sub_neg.mpr hh
  have hax : a < x := ha.lt_of_ne (fun h => hEa.not_ge (h.symm ▸ hEx))
  have hfinal := chordExcess_persists_on_interval hk hb (Ioo_subset_Ico_self hf) hax
    (le_add_of_nonneg_right zero_le_one) ha₀.le hx.2 hEx
  apply hEa.not_ge
  apply hEx.trans
  apply (hfinal ?_).le
  intro t ht hEt
  have htD : t ∈ Ioo 0 (d : ℝ) := ⟨ha₀.trans ht.1,ht.2.trans_lt hx.2⟩
  have hMt : M t ≤ M a := hAnti (Ioo_subset_Icc_self haD) (Ioo_subset_Icc_self htD) ht.1.le
  have hp₀ : 0 < M t := hpx.1.trans_le (hMx.trans
    (hAnti (Ioo_subset_Icc_self htD) (Ioo_subset_Icc_self hx) ht.2))
  have hp₁ : M t < 1 := hMt.trans_lt (hAt.trans hpₐ.2)
  have hquant : (k : ℝ) ≤ binQuantile (show k < n+1 by omega) (M t) := by
    have h₁ := binQuantile_first_gt_rank_at_unit_deficit hk₀ hk hf hpₐ (hXa.trans (by dsimp [a]; rw [hb]))
    exact (h₁.trans (binQuantile_strictAntiOn _ ⟨hp₀,hp₁⟩ hpₐ (hMt.trans_lt hAt))).le
  obtain ⟨ρ,hρp,hρ,hρm,hρp',_⟩ := maximalQuotaTail_attained (d := d) (b := b) htD
  let := hρp
  let t' : I := ⟨t/(d : ℝ),div_nonneg htD.1.le hd₀.le,((div_lt_one hd₀).mpr htD.2).le⟩
  have hn : ¬ ∀ᵐ y ∂ρ, y ∈ ({0,1} : Set ℝ) := by
    intro hB
    have hh := closedBinomialChord_gt_total_of_bernoulli hk ρ hB (m := t') hρm
      (div_pos htD.1 hd₀) ((div_lt_one hd₀).mpr htD.2) hb hf
    change (d : ℝ)*(t/(d : ℝ)) < closedBinomialChord hk f (iidLowerTail d ρ b) at hh
    rw [mul_div_cancel₀ _ hd₀.ne',hρp'] at hh
    exact (sub_neg.mpr hh).not_ge (hEx.trans hEt)
  exact ⟨⟨hp₀,hp₁⟩,hquant,ρ,hρp,hρ,hρm,hρp',hn⟩

end Chord
