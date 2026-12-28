module

public import Joined.Location.EndClipLevels
public import Joined.Location.LocationClippingAverages

@[expose] public section

namespace Window.Location

open Filter Finset
open scoped Topology

/-- Clip, center, and normalize at two prescribed cell cuts. The
energy bound uses the larger maximum before clipping. -/
theorem location_clip_at_ends {s : Sequence} (hs : s.Base) (hCase : LocationCase s)
    (hf : DiffuseClose s (fun i => familyTest (s.family i))) (ε : ℝ) (hε : 0 < ε)
    (hε₁ : ε ≤ 1/1000) (b c : ℕ → ℕ) (A B : ℕ → ℝ)
    (hEnds : ∀ᶠ i in atTop, let a := s.params i; let L := a.r*a.d
      let E := ((b i+(L-c i):ℕ):ℝ)/a.r*(2*B i)^2
      0 < b i ∧ b i ≤ c i ∧ c i < L ∧
      0 ≤ A i ∧ A i ≤ B i ∧ maxAbs (locationReference s ε i) ≤ B i ∧
      |locationStripMean s ε i (b i) false| ≤ A i ∧
      |locationStripMean s ε i (c i) true| ≤ A i ∧ E ≤ 1/4) :
    ∃ v : (i : ℕ) → Fin ((s.params i).r*(s.params i).d) → ℝ,
      ∀ᶠ i in atTop, let a := s.params i; let L := a.r*a.d
        Monotone (v i) ∧ (∑ x,v i x) = 0 ∧ (∑ x,(v i x)^2) = a.r ∧
        (∀ x y, cellIndex (locationCellWidth a ε) x = cellIndex (locationCellWidth a ε) y →
          v i x = v i y) ∧
        maxAbs (v i) ≤ 4*A i ∧
        (∑ x,(v i x-locationReference s ε i x)^2)/(a.r:ℝ) ≤
          4*(((b i+(L-c i):ℕ):ℝ)/a.r*(2*B i)^2) := by
  classical
  let L i := (s.params i).r*(s.params i).d
  let r i := (s.params i).r
  let u i := locationReference s ε i
  let Q (i : ℕ) (w : Fin (L i) → ℝ) :=
    Monotone w ∧ (∑ x,w x) = 0 ∧ (∑ x,(w x)^2) = r i ∧
    (∀ x y, cellIndex (locationCellWidth (s.params i) ε) x =
      cellIndex (locationCellWidth (s.params i) ε) y → w x = w y) ∧
    maxAbs w ≤ 4*A i ∧
    (∑ x,(w x-u i x)^2)/(r i:ℝ) ≤ 4*(((b i+(L i-c i):ℕ):ℝ)/r i*(2*B i)^2)
  have hV := (location_reference_properties hs hCase hf ε hε hε₁).2.1
  have hEx : ∀ᶠ i in atTop, ∃ w : Fin (L i) → ℝ, Q i w := by
    filter_upwards [hEnds,hV,hs.2.1.eventually_gt_atTop 0] with i hEnds hV hr
    obtain ⟨hb,hbc,hc,hA,hAB,hMax,hL,hR,hE⟩ := hEnds
    have hr₀ : (0:ℝ) < r i := by exact_mod_cast hr
    let p := 1/(r i:ℝ)
    have hv₂ : p*∑ x,(u i x)^2 = 1 := by
      rw [show (∑ x,(u i x)^2) = r i from hV.2.2.1]
      exact one_div_mul_cancel hr₀.ne'
    have hbL : b i ≤ L i := hbc.trans hc.le
    have hMeanL : partMean (initialSegment (L i) (b i)) (u i) = locationStripMean s ε i (b i) false := by
      change (∑ x ∈ initialSegment (L i) (b i),u i x)/
        ((initialSegment (L i) (b i)).card:ℝ) = (∑ x ∈ initialSegment (L i) (b i),u i x)/(b i:ℝ)
      rw [card_initialSegment hbL]
    have hMeanR : partMean (initialSegment (L i) (c i))ᶜ (u i) = locationStripMean s ε i (c i) true := by
      change (∑ x ∈ (initialSegment (L i) (c i))ᶜ,u i x)/
        (((initialSegment (L i) (c i))ᶜ).card:ℝ) =
          (∑ x ∈ (initialSegment (L i) (c i))ᶜ,u i x)/((L i-c i:ℕ):ℝ)
      rw [card_compl,Fintype.card_fin,card_initialSegment hc.le]
    have hU (x : Fin (L i)) : |u i x| ≤ B i := by
      have h := le_sup (f := fun y => (|u i y|).toNNReal) (mem_univ x)
      exact (by simpa only [maxAbs,Real.coe_toNNReal _ (abs_nonneg _)] using NNReal.coe_le_coe.mpr h
        : |u i x| ≤ maxAbs (u i)).trans hMax
    have hE' : p*((b i+(L i-c i):ℕ):ℝ)*(2*B i)^2 ≤ 1/4 := by
      rw [one_div_mul_eq_div]
      exact hE
    obtain ⟨w,hm,hc₀,hc₂,hw,hD,hW⟩ := clip_between_end_means hb hbc hc (u i) hV.1 hV.2.1
      p (A i) (B i) (div_pos zero_lt_one hr₀) hv₂ hAB hU (hMeanL.symm ▸ hL)
      (hMeanR.symm ▸ hR) hE'
    refine ⟨w,hm,hc₀,?_,fun x y h => hW x y (hV.2.2.2.2 x y h),?_,?_⟩
    · rw [one_div_mul_eq_div,div_eq_iff hr₀.ne',one_mul] at hc₂
      exact hc₂
    · unfold maxAbs
      rw [← Real.coe_toNNReal (4*A i) (mul_nonneg (by norm_num) hA)]
      exact NNReal.coe_le_coe.mpr (Finset.sup_le fun x _ => Real.toNNReal_mono (hw x))
    · simp only [p,one_div_mul_eq_div] at hD
      exact hD
  let w (i : ℕ) : Fin (L i) → ℝ := if h : ∃ w, Q i w then Classical.choose h else fun _ => 0
  refine ⟨w,?_⟩
  filter_upwards [hEx] with i hi
  change Q i (w i)
  simpa only [w,dite_eq_left hi] using Classical.choose_spec hi

end Window.Location
