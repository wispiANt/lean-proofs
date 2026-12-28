module

public import Chord.ChordSpacingLower
public import Chord.ChordSpacingUpper
public import Chord.ChordKernelRanges

@[expose] public section

open Set

namespace Chord

theorem chord_spacing_ranges {n k : ℕ} (hd : 7 ≤ n+1) (hk₀ : 0 < k)
    (hk : k < n) {f p : ℝ} (hf : f ∈ Ioo 0 1) (hp : p ∈ Ioo 0 1) :
    let d := n+1
    let u := binQuantile (show k < d by omega) p
    let v := binQuantile (show k+1 < d by omega) p
    let c := v-u
    let x := (1-f)*u+f*v
    let δ := x-((k : ℝ)+f)
    let h := (d : ℝ)⁻¹
    f*(1+h) > 2*x*h →
    ((2/3 < δ ∧ δ ≤ 1 ∧ 1 ≤ c) ∨ δ = 1) →
    c ∈ Icc (91/100 : ℝ) (11/10) ∧
      2*v ≤ (d : ℝ) ∧ (1-f)*c*h ≤ (33/50)*x*h ∧ (1-f)*c*h ≤ 73/1000 := by
  intro d u v c x δ h hfmu hAlt
  have hC : c ∈ Icc (91/100 : ℝ) (11/10) := by
    by_cases hc : 1 ≤ c
    · have hlo : 2/3 < δ := hAlt.elim And.left (fun hδ => by rw [hδ]; norm_num)
      have hhi : δ ≤ 1 := hAlt.elim (fun he => he.2.1) le_of_eq
      have hu := binQuantile_adjacent_spacing_lt_of_large_deficit hk₀ hk ⟨hf.1.le,hf.2⟩ hp hc hlo hhi
      exact ⟨(by norm_num : (91/100 : ℝ) ≤ 1).trans hc,hu.le⟩
    · have hc' := lt_of_not_ge hc
      have hδ : δ = 1 := hAlt.elim (fun hA => (hc hA.2.2).elim) id
      have hfD : f*(1+1/(d : ℝ)) > 2*x/(d : ℝ) := by
        simpa only [h,one_div,div_eq_mul_inv,one_mul] using hfmu
      have hl := binQuantile_adjacent_spacing_gt_of_short_spacing hd hk₀ hk hf hp hfD hc' hδ
      exact ⟨hl.le,hc'.le.trans (by norm_num)⟩
  exact ⟨hC,chordKernel_geometric_ranges hk₀ hk hf hp hfmu hC hAlt⟩

end Chord
