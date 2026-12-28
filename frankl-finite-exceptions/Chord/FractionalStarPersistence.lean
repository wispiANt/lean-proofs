module

public import Chord.ChordLargeDeficit
public import Chord.StarEnvelope

@[expose] public section

/-! Upward persistence of the finite star excess at fractional quotas. -/

open Set Filter MeasureTheory
open scoped unitInterval Topology

namespace Chord

noncomputable def starExcess (d k : ℕ) (b x : ℝ) : ℝ :=
  maximalQuotaTail d b x-quotaStar d k (x-b)

theorem upperSemicontinuous_starExcess (d k : ℕ) (b : ℝ) :
    UpperSemicontinuous (starExcess d k b) := by
  have hM : UpperSemicontinuous (maximalQuotaTail d b) :=
    (upperSemicontinuous_maximizingIIDValue d b).comp
      (continuous_projIcc.comp (continuous_id.div_const _))
  have hS : Continuous (fun x => quotaStar d k (x-b)) :=
    (continuous_quotaStar d k).comp (continuous_id.sub continuous_const)
  unfold starExcess
  simpa only [sub_eq_add_neg,Pi.neg_apply] using hM.add' hS.neg.upperSemicontinuous
    (fun _ => continuous_add.continuousAt)

theorem starExcess_eventually_persists_right {n k : ℕ} (hk : k ≤ n) {b x : ℝ}
    (hkb : (k : ℝ) ≤ b) (hx : x ∈ Ioo 0 ((n+1 : ℕ) : ℝ)) (hbx : b < x)
    (hδ : x-b ≤ 1) (hp : maximalQuotaTail (n+1) b x ∈ Ioo 0 1)
    (hE : 0 ≤ starExcess (n+1) k b x)
    (hn : ∃ (μ : Measure ℝ) (_ : IsProbabilityMeasure μ),
      (∀ᵐ y ∂μ, y ∈ Icc (0 : ℝ) 1) ∧ (∫ y, y ∂μ) = x/(n+1 : ℕ) ∧
        iidLowerTail (n+1) μ b = maximalQuotaTail (n+1) b x ∧
        ¬ ∀ᵐ y ∂μ, y ∈ ({0,1} : Set ℝ)) :
    ∀ᶠ y in 𝓝[>] x, starExcess (n+1) k b x < starExcess (n+1) k b y := by
  let d := n+1
  have hd : 0 < (d : ℝ) := hx.1.trans hx.2
  let m : I := ⟨x/(d : ℝ),Ioo_subset_Icc_self ⟨div_pos hx.1 hd,(div_lt_one hd).mpr hx.2⟩⟩
  have hm₀ : (0 : ℝ) < m := div_pos hx.1 hd
  have hm₁ : (m : ℝ) < 1 := (div_lt_one hd).mpr hx.2
  have hxm : (d : ℝ)*(m : ℝ) = x := mul_div_cancel₀ _ hd.ne'
  obtain ⟨μ,hμp,hμ,hμm,hμp',hμn⟩ := hn
  let := hμp
  have hM : maximalQuotaTail d b x = maximizingIIDValue d b m := by
    unfold maximalQuotaTail
    rw [Set.projIcc_of_mem _ m.property]
  have hmμ : (∫ z, z ∂μ) = m := hμm
  have hmax : IsMaximizingIID d b (m : ℝ) μ := by
    intro ν _ hν hνm
    rw [hμp',hM]
    exact iidLowerTail_le_maximizingIIDValue ν hν hνm
  obtain ⟨L,_,hC⟩ := maximizingIID_supporting_line μ hμ hmμ hm₀ hm₁ hmax
  have hp' : iidLowerTail d μ b ∈ Ioo 0 1 := hμp'.symm ▸ hp
  have hδ' : (d : ℝ)*(m : ℝ)-b ≤ 1 := hxm.symm ▸ hδ
  have hS : quotaStar d k ((d : ℝ)*(m : ℝ)-b) ≤ iidLowerTail d μ b := by
    rw [hxm,hμp']
    exact sub_nonneg.mp hE
  have hloc := iid_star_eventually_persists_right hk μ hμ hmμ hm₀ hm₁ hkb
    (hxm.symm ▸ hbx) hp'.1 hp'.2 hδ' hC hμn hS
  have hshift : Tendsto (fun y => y-x) (𝓝[>] x) (𝓝[>] (0 : ℝ)) := by
    have h : ContinuousWithinAt (fun y : ℝ => y-x) (Ioi x) x :=
      (continuous_id.sub continuous_const).continuousAt.continuousWithinAt
    have h' : MapsTo (fun y : ℝ => y-x) (Ioi x) (Ioi 0) := fun y hy => show 0 < y-x from sub_pos.mpr hy
    simpa only [sub_self] using h.tendsto_nhdsWithin h'
  filter_upwards [hshift.eventually hloc,Ioo_mem_nhdsGT hx.2] with y hy hyD
  obtain ⟨ν,hνp,hν,hνm,hgain⟩ := hy
  let := hνp
  let m' : I := ⟨y/(d : ℝ),Ioo_subset_Icc_self
    ⟨div_pos (hx.1.trans hyD.1) hd,(div_lt_one hd).mpr hyD.2⟩⟩
  have hνm' : (∫ z, z ∂ν) = (m' : ℝ) := by
    rw [hνm]
    change x/(d : ℝ)+(y-x)/(d : ℝ) = y/(d : ℝ)
    rw [← add_div]
    ring
  have hνM : iidLowerTail d ν b ≤ maximalQuotaTail d b y := by
    unfold maximalQuotaTail
    rw [Set.projIcc_of_mem _ m'.property]
    exact iidLowerTail_le_maximizingIIDValue ν hν hνm'
  rw [hxm,hμp',show x-b+(y-x)=y-b by ring] at hgain
  exact hgain.trans_le (sub_le_sub_right hνM _)

end Chord
