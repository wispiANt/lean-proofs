module

public import Joined.WindowMerge.ContinuousPoolPath
public import Joined.WindowMerge.ContinuousTwoEdge

@[expose] public section

open MeasureTheory
open scoped BigOperators ENNReal

namespace WindowMerge

noncomputable section

/-- A left-continuous strict jump path has the same upper envelope
as its right-limit values in the interior. A mark at the right endpoint
is the only possible obstruction for the right-limit value there. -/
theorem weak_jump_clip_bound {ι : Type*} [Fintype ι]
    (a u c d B : ℝ) (t w : ι → ℝ)
    (hend : ∀ i, t i ≠ u)
    (hstrict : ∀ s ∈ Set.Icc a u, |c+d*s+(∑ i, if t i < s then w i else 0)| ≤ B)
    (s : ℝ) (hs : s ∈ Set.Icc a u) :
    |c+d*s+(∑ i, if t i ≤ s then w i else 0)| ≤ B := by
  rcases hs.2.eq_or_lt with rfl | hsu
  · have he (i : ι) : t i ≤ s ↔ t i < s := ⟨fun h => lt_of_le_of_ne h (hend i), le_of_lt⟩
    simpa only [he] using hstrict s hs
  · classical
    let U := insert u ((Finset.univ.filter fun i => s < t i).image t)
    have hU : U.Nonempty := ⟨u,Finset.mem_insert_self _ _⟩
    have hU' : s < U.min' hU := by
      have hm := Finset.min'_mem U hU
      rcases Finset.mem_insert.1 hm with he | he
      · exact he ▸ hsu
      · obtain ⟨i,hi,he⟩ := Finset.mem_image.1 he
        exact he ▸ (Finset.mem_filter.1 hi).2
    apply le_of_forall_pos_le_add
    intro ε hε
    let b := min (U.min' hU) (s+ε/(1+|d|))
    have hb : s < b := lt_min hU' (lt_add_of_pos_right _ (div_pos hε (by positivity)))
    obtain ⟨r,hsr,hrb⟩ := exists_between hb
    have hru : r ≤ u :=
      ((hrb.le.trans (min_le_left _ _)).trans (Finset.min'_le U u (Finset.mem_insert_self _ _)))
    have hsame (i : ι) : t i < r ↔ t i ≤ s := by
      constructor
      · intro hi
        by_contra! h
        have hm : t i ∈ U := Finset.mem_insert_of_mem (Finset.mem_image_of_mem _
          (Finset.mem_filter.2 ⟨Finset.mem_univ _,h⟩))
        exact (not_lt_of_ge ((hrb.le.trans (min_le_left _ _)).trans (Finset.min'_le U _ hm))) hi
      · exact fun h => h.trans_lt hsr
    have h := hstrict r ⟨hs.1.trans hsr.le,hru⟩
    simp only [hsame] at h
    have he : c+d*s+(∑ i, if t i ≤ s then w i else 0) =
        c+d*r+(∑ i, if t i ≤ s then w i else 0)+d*(s-r) := by ring
    have habs : |s-r| ≤ ε/(1+|d|) := by
      rw [abs_of_nonpos (sub_nonpos.mpr hsr.le)]
      have hr := hrb.le.trans (min_le_right (U.min' hU) (s+ε/(1+|d|)))
      linarith
    have hdiff : |d*(s-r)| ≤ ε := by
      rw [abs_mul]
      have h₁ : |d| ≤ 1+|d| := by linarith
      have h₂ := mul_le_mul h₁ habs (abs_nonneg _) (by positivity : 0 ≤ 1+|d|)
      exact h₂.trans_eq (by field_simp [show (1+|d|:ℝ) ≠ 0 by positivity])
    rw [he]
    exact (abs_add_le _ _).trans (add_le_add h hdiff)

theorem continuous_mark_clip_point_null (κ u t : ℝ) (ht : t ≤ u) :
    continuousMarkLaw κ u {t} = 0 := by
  have hzero : volume ({t} ∩ Set.Ioc 0 u) = 0 := by
    apply measure_mono_null (t := ({t} : Set ℝ)) Set.inter_subset_left
    simp
  have hmem : u+1 ∉ ({t} : Set ℝ) := by simp; linarith
  simp only [continuousMarkLaw,scaleContinuousMarks,add_apply,smul_apply,smul_eq_mul,
    Measure.restrict_apply (measurableSet_singleton _),hzero,Measure.dirac_apply' _ (measurableSet_singleton _),
    Set.indicator_of_notMem hmem,mul_zero,add_zero]

theorem continuous_mark_clip_endpoint_null (κ u : ℝ) :
    continuousMarkLaw κ u {u} = 0 := continuous_mark_clip_point_null κ u u le_rfl

/-- Under independent continuous marks, no coordinate jumps at the
fixed right endpoint of the clip. -/
theorem ae_no_endpoint_mark {ι : Type*} [Fintype ι] [DecidableEq ι]
    (κ : ι → ℝ) (u : ℝ) (hu : 0 ≤ u) (hκ : ∀ i, 0 ≤ κ i) (hcap : ∀ i, κ i*u ≤ 1) :
    ∀ᵐ x ∂(Measure.pi fun i => continuousMarkLaw (κ i) u), ∀ i, x i ≠ u := by
  letI (i : ι) := continuous_mark_probability (κ i) u (hκ i) hu (hcap i)
  rw [Filter.eventually_all]
  intro i
  have h : ∀ᵐ z ∂continuousMarkLaw (κ i) u, z ≠ u := by
    rw [ae_iff]
    simpa only [not_not,Set.ofPred_eq_eq_singleton] using continuous_mark_clip_endpoint_null (κ i) u
  exact (measurePreserving_eval (fun j => continuousMarkLaw (κ j) u) i).quasiMeasurePreserving.ae h

/-- The power of a weak-jump read is bounded by the supremum over the
strict-jump path if the right endpoint is not a jump. This applies
even when the time of the read is chosen to equal an interior mark. -/
theorem weak_jump_read_le_continuous_sup {ι : Type*} [Fintype ι]
    (δ x : ι → ℝ) (u : ℝ) (hend : ∀ i, x i ≠ u) (k : ℕ) (hk : 0 < k)
    (s : ℝ) (hs : s ∈ Set.Icc 0 u) :
    ENNReal.ofReal (|(∑ i, if x i ≤ s then δ i else 0)-s|^k) ≤ continuousEdgePowerSup δ u k x := by
  let H := continuousEdgePowerSup δ u k x
  change _ ≤ H
  by_cases htop : H = ⊤
  · rw [htop]
    exact le_top
  let B := H.toReal^(1/(k:ℝ))
  have hB : 0 ≤ B := Real.rpow_nonneg ENNReal.toReal_nonneg _
  have hk' : 0 < (k:ℝ) := by exact_mod_cast hk
  have hpow : B^k = H.toReal := by
    dsimp only [B]
    rw [← Real.rpow_natCast,← Real.rpow_mul ENNReal.toReal_nonneg,
      one_div_mul_cancel hk'.ne',Real.rpow_one]
  have hb (s : ℝ) (hs : s ∈ Set.Icc 0 u) : |0+(-1)*s+(∑ i, if x i < s then δ i else 0)| ≤ B := by
    have hm : ENNReal.ofReal (|continuousForwardError δ x s|^k) ≤ H :=
      le_iSup (fun r : Set.Icc 0 u => ENNReal.ofReal (|continuousForwardError δ x r|^k)) ⟨s,hs⟩
    have hh := ENNReal.toReal_mono htop hm
    rw [ENNReal.toReal_ofReal (by positivity),← hpow] at hh
    have hh' : |continuousForwardError δ x s| ≤ B := le_of_pow_le_pow_left₀ hk.ne' hB hh
    simpa only [continuousForwardError,zero_add,neg_one_mul,sub_eq_neg_add] using hh'
  have h := weak_jump_clip_bound 0 u 0 (-1) B x δ hend hb s hs
  simp only [zero_add,neg_one_mul,← sub_eq_neg_add] at h
  refine (ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (abs_nonneg _) h k)).trans_eq ?_
  rw [hpow,ENNReal.ofReal_toReal htop]

universe chronologicalIndex

/-- The signed path read strictly after its marks on the original time
axis. Reflection uses a weak inequality on the negative half. -/
def continuousChronologicalError {ι : Type chronologicalIndex} [Fintype ι] (δ δ' : ι → ℝ)
    (x : ι → ℝ × ℝ) (s : ℝ) : ℝ :=
  if 0 ≤ s then continuousForwardError δ (fun i => (x i).1) s
  else -((∑ i, if (x i).2 ≤ -s then δ' i else 0)+s)

theorem continuous_chronological_path_moment {ι : Type*} [Fintype ι] [DecidableEq ι]
    (δ δ' κ κ' : ι → ℝ) (u : ℝ) (hu : 0 ≤ u)
    (hκ : ∀ i, 0 ≤ κ i) (hκ' : ∀ i, 0 ≤ κ' i) (hclip : ∀ i, κ i*u+κ' i*u ≤ 1)
    (k : ℕ) (hk : 0 < k) :
    let μ := Measure.pi fun i => continuousTwoEdgeLaw (κ i) (κ' i) u u
    let μ₁ := Measure.pi fun i => continuousMarkLaw (κ i) u
    let μ₂ := Measure.pi fun i => continuousMarkLaw (κ' i) u
    (∫⁻ x, ⨆ s : Set.Icc (-u) u, ENNReal.ofReal (|continuousChronologicalError δ δ' x s|^k) ∂μ) ≤
      (∫⁻ x, continuousEdgePowerSup δ u k x ∂μ₁)+(∫⁻ x, continuousEdgePowerSup δ' u k x ∂μ₂) := by
  let μ := Measure.pi fun i => continuousTwoEdgeLaw (κ i) (κ' i) u u
  let μ₁ := Measure.pi fun i => continuousMarkLaw (κ i) u
  let μ₂ := Measure.pi fun i => continuousMarkLaw (κ' i) u
  let L (x : ι → ℝ × ℝ) (i : ι) := (x i).1
  let R (x : ι → ℝ × ℝ) (i : ι) := (x i).2
  have hL : Measurable L := .of_eval fun i => measurable_fst.comp (measurable_pi_apply i)
  have hR : Measurable R := .of_eval fun i => measurable_snd.comp (measurable_pi_apply i)
  let F := continuousEdgePowerSup δ u k
  let G := continuousEdgePowerSup δ' u k
  have hF := continuous_edge_power_sup_measurable δ u hu k hk
  have hG := continuous_edge_power_sup_measurable δ' u hu k hk
  have hmF : Measurable (fun x => F (L x)) := hF.comp hL
  have hm := continuous_two_edge_product_marginals κ κ' u u hκ hκ' hu hu hclip
  have hRpres : MeasurePreserving R μ μ₂ := ⟨hR,hm.2⟩
  have hRcap (i : ι) : κ' i*u ≤ 1 := by linarith only [hclip i,mul_nonneg (hκ i) hu]
  have ha : ∀ᵐ x ∂μ, ∀ i, R x i ≠ u :=
    hRpres.quasiMeasurePreserving.ae (ae_no_endpoint_mark κ' u hu hκ' hRcap)
  change (∫⁻ x, ⨆ s : Set.Icc (-u) u, ENNReal.ofReal (|continuousChronologicalError δ δ' x s|^k) ∂μ) ≤
    (∫⁻ x, F x ∂μ₁)+(∫⁻ x, G x ∂μ₂)
  calc
    _ ≤ ∫⁻ x, F (L x)+G (R x) ∂μ := by
      apply lintegral_mono_ae
      filter_upwards [ha] with x hx
      refine iSup_le fun s => ?_
      by_cases hs : 0 ≤ (s:ℝ)
      · have hb : (s:ℝ) ∈ Set.Icc 0 u := ⟨hs,s.property.2⟩
        simp only [continuousChronologicalError,hs,ite_true]
        exact (le_iSup (fun t : Set.Icc 0 u =>
          ENNReal.ofReal (|continuousForwardError δ (L x) t|^k)) ⟨s,hb⟩).trans le_self_add
      · have hb : -(s:ℝ) ∈ Set.Icc 0 u := ⟨neg_nonneg.mpr (le_of_not_ge hs),by linarith only [s.property.1]⟩
        simp only [continuousChronologicalError,hs,ite_false,abs_neg]
        have hh := weak_jump_read_le_continuous_sup δ' (R x) u hx k hk (-s) hb
        rw [sub_neg_eq_add] at hh
        exact hh.trans le_add_self
    _ = _ := by
      rw [lintegral_add_left hmF,← lintegral_map hF hL,← lintegral_map hG hR]
      exact congrArg₂ (fun a b => (∫⁻ x, F x ∂a)+(∫⁻ x, G x ∂b)) hm.1 hm.2

end
end WindowMerge
