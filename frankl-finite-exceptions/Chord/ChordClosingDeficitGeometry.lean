module

public import Chord.ChordClosingGeometry
public import Chord.ChordKernelRangeEndpoints
public import Chord.ChordVarianceLowerAtQuantile

@[expose] public section

/-! Deficit and endpoint-variance bounds for the inputs of
the finite level-curve range lemmas. -/

open Set

namespace Chord.AnalyticKernel

theorem chord_closing_deficit_geometry {n k : ℕ} (hd : 7 ≤ n+1) (hk₀ : 0 < k)
    (hk : k < n) {f p : ℝ} (hf : f ∈ Ioo 0 1) (hp : p ∈ Ioo 0 1) :
    let d := n+1
    let u := binQuantile (show k < d by omega) p
    let v := binQuantile (show k+1 < d by dsimp [d]; omega) p
    let c := v-u
    let x := (1-f)*u+f*v
    let δ₀ := u-k
    let δ₁ := v-(k+1 : ℕ)
    let δ := x-((k : ℝ)+f)
    let h := (d : ℝ)⁻¹
    let m := x*h
    let Vi := u*(1-u*h)
    let Vj := v*(1-v*h)
    f*(1+h) > 2*m →
    ((2/3 < δ ∧ δ ≤ 1 ∧ 1 ≤ c) ∨ δ = 1) →
    5/3 ≤ u ∧ 1+δ₀ ≤ u ∧ 2+δ₁ ≤ v ∧
    δ₀ ∈ Ioc (2/3) (109/100) ∧ 2/3 < δ₁ ∧
    (c < 1 → 1 ≤ δ₀) ∧
    δ₁+(445/1000)*(v*h-m) ≤ 138/125 ∧
    (1+δ₀)*(1-m)+(109/100)*m^2 ≤ Vi ∧
    Vj/(d : ℝ) ≤ chordRangeVarianceCap m := by
  intro d u v c x δ₀ δ₁ δ h m Vi Vj hfmu hAlt
  have hd' : 0 < (d : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos n)
  have hH : h ≤ 1/7 := by
    have hd₇ : (7 : ℝ) ≤ d := by exact_mod_cast hd
    simpa only [h,one_div] using one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 7) hd₇
  have hh : 0 < h := inv_pos.mpr hd'
  have hfmu' : f*(1+h) > 2*x*h := by
    simpa only [m,mul_assoc] using hfmu
  obtain ⟨hc,hvhalf,hw,hsmall⟩ := chord_spacing_ranges hd hk₀ hk hf hp hfmu' hAlt
  change c ∈ Icc (91/100) (11/10) at hc
  change 2*v ≤ (d : ℝ) at hvhalf
  change (1-f)*c*h ≤ (33/50)*x*h at hw
  have hw' : (1-f)*c*h ≤ (33/50)*m := by simpa only [m,mul_assoc] using hw
  change (1-f)*c*h ≤ 73/1000 at hsmall
  have hc' : 0 < c := (by norm_num : (0 : ℝ) < 91/100).trans_le hc.1
  have hx : x = u+f*c := by unfold x c; ring
  have hδ₀x : δ = δ₀+f*(c-1) := by unfold δ δ₀; rw [hx]; ring
  have hδ₁x : δ₁ = δ+(1-f)*(c-1) := by
    rw [hδ₀x]
    unfold δ₁ δ₀ c
    push_cast
    ring
  have hδlo : 2/3 < δ := hAlt.elim And.left (fun e => e ▸ by norm_num)
  have hδhi : δ ≤ 1 := hAlt.elim (fun ha => ha.2.1) le_of_eq
  have hδsmall : c < 1 → δ = 1 := fun hs => hAlt.elim (fun ha => (hs.not_ge ha.2.2).elim) id
  have hδ₀s : c < 1 → 1 ≤ δ₀ := by
    intro hs
    have hp := mul_nonpos_of_nonneg_of_nonpos hf.1.le (sub_nonpos.mpr hs.le)
    linarith only [hδ₀x,hδsmall hs,hp]
  have hδ₀r : δ₀ ∈ Ioc (2/3) (109/100) := by
    by_cases hs : 1 ≤ c
    · have hr := chord_deficit_range_of_slope_ge_one hk (Ioo_subset_Ico_self hf) hp hs hδlo hδhi
      exact ⟨hr.1,hr.2.1.trans (by norm_num)⟩
    · have hs' := lt_of_not_ge hs
      have ht := mul_le_mul_of_nonneg_right hf.2.le
        (show 0 ≤ 1-c by linarith only [hs'])
      exact ⟨by linarith only [hδ₀s hs'],by linarith only [hδ₀x,hδsmall hs',ht,hc.1]⟩
  have hδ₁r : 2/3 < δ₁ := by
    by_cases hs : 1 ≤ c
    · have ht := mul_nonneg (sub_nonneg.mpr hf.2.le) (sub_nonneg.mpr hs)
      linarith only [hδ₁x,hδlo,ht]
    · have hs' := lt_of_not_ge hs
      have ht := mul_le_mul_of_nonneg_right (show 1-f ≤ 1 by linarith only [hf.1])
        (show 0 ≤ 1-c by linarith only [hs'])
      linarith only [hδ₁x,hδsmall hs',ht,hc.1]
  have hk₁ : (1 : ℝ) ≤ k := by exact_mod_cast hk₀
  have hu : 5/3 ≤ u := by dsimp [δ₀] at hδ₀r; linarith only [hδ₀r.1,hk₁]
  have hufloor : 1+δ₀ ≤ u := by unfold δ₀; linarith only [hk₁]
  have hvfloor : 2+δ₁ ≤ v := by unfold δ₁; push_cast; linarith only [hk₁]
  have hy : v*h ≤ 1/2 := by
    have ht := mul_le_mul_of_nonneg_right hvhalf hh.le
    have he : (d : ℝ)*h = 1 := mul_inv_cancel₀ hd'.ne'
    rw [mul_assoc,he] at ht
    linarith only [ht]
  have hwidth : v*h-m = (1-f)*c*h := by unfold m; rw [hx]; unfold c; ring
  have hmx : m ≤ v*h := by
    rw [← sub_nonneg]
    exact hwidth ▸ mul_nonneg (mul_nonneg (sub_nonneg.mpr hf.2.le) hc'.le) hh.le
  have hfloor : (1+δ₀)*(1-m)+(109/100)*m^2 ≤ Vi := by
    apply chord_initial_variance_margin (by linarith only [hu]) hc' hufloor ⟨hf.1.le,hf.2.le⟩
      hh hH (by unfold m; rw [hx]) (by linarith only [hmx,hy]) hfmu
    apply chord_initial_product_bound
    by_cases hs : 1 ≤ c
    · exact Or.inl ⟨hu,hs⟩
    · exact Or.inr ⟨by linarith only [hufloor,hδ₀s (lt_of_not_ge hs)],hc.1⟩
  refine ⟨hu,hufloor,hvfloor,hδ₀r,hδ₁r,hδ₀s,?_,hfloor,?_⟩
  · rw [hwidth]
    exact chordRange_upper_deficit_cap hu hc ⟨hf.1.le,hf.2.le⟩ hh hH
      (by linarith only [hδhi,hδ₁x]) (by simpa only [m,hx] using hfmu) hsmall
  · have hC := (chordRange_upper_mean_geometry (show m ∈ Icc m (v*h) from ⟨le_rfl,hmx⟩)
        hy (hwidth.trans_le hw') (hwidth.trans_le hsmall)).2
    simpa only [Vj,h,div_eq_mul_inv,mul_right_comm] using hC

end Chord.AnalyticKernel
