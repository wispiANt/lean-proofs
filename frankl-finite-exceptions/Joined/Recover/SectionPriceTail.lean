module

public import Joined.Recover.SectionMeasurable
public import Joined.Recover.SectionPriceCorrection

@[expose] public section

open Finset MeasureTheory Diffuse

namespace Window.Recover

private theorem abs_sub_bound (x y : ℝ) : |x-y| ≤ |x|+|y| := by
  simpa only [sub_eq_add_neg,abs_neg] using abs_add_le x (-y)

theorem typedEndScores_bound (a : Parameters) {B j : ℕ} (H : ℝ) (hB : 0 < B)
    (hr : 0 < a.r) (hj : j ≤ B^2) (τ : EndType B) :
    |typedEndLeft a H τ j| ≤ |a.lam|+4*(B : ℝ)^3+B+|H| ∧
    |typedEndRight a H τ j| ≤ |a.lam|+4*(B : ℝ)^3+B+|H| := by
  cases τ with
  | none =>
      simp only [typedEndLeft,typedEndRight,Option.elim_none,abs_zero]
      constructor <;> positivity
  | some z =>
      have hCount (side : Bool) : (typedEndPrefix (some z) side j : ℝ) ≤ 4*(B : ℝ)^3 := by
        have h : typedEndPrefix (some z) side j ≤ B^2*(4*B) := by
          unfold typedEndPrefix
          refine le_trans (sum_le_sum (g := fun _ => 4*B) fun c _ => ?_) ?_
          · split
            · exact Nat.lt_succ_iff.mp (z (side,c)).isLt
            · exact Nat.zero_le _
          · simp
        exact (show (typedEndPrefix (some z) side j : ℝ) ≤ ((B^2*(4*B) : ℕ) : ℝ) by exact_mod_cast h).trans
          (by push_cast; ring_nf; rfl)
      have hCut : (endCut a.r B j : ℝ)/a.r ≤ B := by
        apply (div_le_iff₀ (by exact_mod_cast hr : (0 : ℝ)<a.r)).mpr
        exact_mod_cast (endCut_monotone a.r B hj).trans_eq (endCut_last hB)
      have hTerm : |(if j=B^2 then H else 0)| ≤ |H| := by
        split <;> simp [abs_nonneg]
      constructor
      · change |a.lam+(typedEndPrefix (some z) false j : ℝ)-(endCut a.r B j : ℝ)/a.r-
          (if j=B^2 then H else 0)| ≤ _
        calc
          _ ≤ |a.lam+(typedEndPrefix (some z) false j : ℝ)-(endCut a.r B j : ℝ)/a.r| +
              |(if j=B^2 then H else 0)| := abs_sub_bound _ _
          _ ≤ _ := by
            have h₁ := abs_sub_bound (a.lam+(typedEndPrefix (some z) false j : ℝ)) ((endCut a.r B j : ℝ)/a.r)
            have h₂ := abs_add_le a.lam ((typedEndPrefix (some z) false j : ℕ) : ℝ)
            rw [abs_of_nonneg (Nat.cast_nonneg (α := ℝ) (typedEndPrefix (some z) false j))] at h₂
            rw [abs_of_nonneg (by positivity : (0 : ℝ) ≤ (endCut a.r B j : ℝ)/a.r)] at h₁
            linarith only [h₁,h₂,hCut,hTerm,hCount false]
      · change |a.lam-(typedEndPrefix (some z) true j : ℝ)+(endCut a.r B j : ℝ)/a.r-
          (if j=B^2 then H else 0)| ≤ _
        calc
          _ ≤ |a.lam-(typedEndPrefix (some z) true j : ℝ)+(endCut a.r B j : ℝ)/a.r| +
              |(if j=B^2 then H else 0)| := abs_sub_bound _ _
          _ ≤ _ := by
            have h₁ := abs_add_le (a.lam-(typedEndPrefix (some z) true j : ℝ)) ((endCut a.r B j : ℝ)/a.r)
            have h₂ := abs_sub_bound a.lam ((typedEndPrefix (some z) true j : ℕ) : ℝ)
            rw [abs_of_nonneg (Nat.cast_nonneg (α := ℝ) (typedEndPrefix (some z) true j))] at h₂
            rw [abs_of_nonneg (by positivity : (0 : ℝ) ≤ (endCut a.r B j : ℝ)/a.r)] at h₁
            linarith only [h₁,h₂,hCut,hTerm,hCount true]

/-- The finite price bound in (7.1), with the terminal-price correction. -/
theorem section_price_tail (hPrice : PriceTheorem) {B : ℕ} {A : ℝ} (hB : 2 ≤ B) (hA : 1 ≤ A) :
    ∃ R : ℕ, ∀ (s : Sequence) (hs : s.Base) (σ : SectionSpec s) (i : ℕ), σ.B i = B →
      (let a := s.params i
       let H := σ.H₀ i+1
       R ≤ a.r → (a.r : ℝ)/B+1 < a.r*(2/(B : ℝ)) → 2*(B*a.r) < a.n →
       0 ≤ H → |a.lam|+4*(B : ℝ)^3+B+|H| ≤ A →
       (∀ τ g, g ∈ σ.carrier i τ → ∃ X ∈ s.family i,
         rowEndType a.r (σ.B i) X = τ ∧
         ∀ j ≤ σ.middle i, σ.noiseScale i*inner ℝ (prefixVec (σ.middle i) j) g-σ.H₀ i ≤
           (σ.midCount i j X : ℝ)-σ.midRate i τ*j) →
       ∃ (pl pr : Fin ((σ.B i)^2+1) → ℝ) (v : Vec (σ.middle i)),
         (∀ j, 0 ≤ pl j) ∧ (∀ j, 0 ≤ pr j) ∧ (∑ j, pl j)+(∑ j, pr j)=1 ∧
         σ.mass i (fun τ => σ.carrier i τ ∩ {g |
           -a.lam+4/(B : ℝ)+H*Real.sqrt (2/(B : ℝ))*
               Real.sqrt (σ.testVariance i (sectionCellMarks pl pr) v) <
             σ.endScore i (sectionCellMarks pl pr) τ+inner ℝ v g}) ≤ 1/(B : ℝ)) := by
  obtain ⟨R,hR⟩ := section_price_selection hPrice hB hA
  refine ⟨R,?_⟩
  intro s hs σ i hB'
  subst B
  dsimp only
  intro hr hGap hn hH hA' hCar
  obtain ⟨ha,_,hu,_,hShift,hAdm,_⟩ := hs.1 i
  letI := isProbabilityMeasure_endTypeLaw (s.params i) ha (σ.B i)
  let P := (endTypeLaw (s.params i) (σ.B i)).toPMF
  have hr₀ : 0 < (s.params i).r := (by decide : 0 < 3).trans_le ha.1
  have hB₀ : 0 < σ.B i := (by decide : 0 < 2).trans_le hB
  obtain ⟨pl,pr,v,hpl,hpr,hSum,hMass⟩ := hR s σ i rfl ha hu hShift hAdm
    hr hGap hn hH P (fun τ j hj =>
      let h := typedEndScores_bound (s.params i) (σ.H₀ i+1) hB₀ hr₀ hj τ
      ⟨h.1.trans hA',h.2.trans hA'⟩)
    (fun τ => (section_carrier_closed s σ i τ).measurableSet) hCar
  refine ⟨pl,pr,v,hpl,hpr,hSum,?_⟩
  have hTerm := section_terminal_weight_bound s σ i hB₀ hr₀ hpl hpr v
  have hTerm' := mul_le_mul_of_nonneg_left hTerm hH
  refine le_trans ?_ hMass
  unfold SectionSpec.mass priceMass
  simp only [P,Measure.toPMF_apply,Measure.real]
  apply sum_le_sum
  intro τ _
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply ENNReal.toReal_mono (measure_ne_top _ _)
  apply measure_mono
  rintro g ⟨hg,hTest⟩
  refine ⟨hg,?_⟩
  simp only [Set.mem_ofPred_eq] at hTest ⊢
  linarith only [hTerm',hTest]

end Window.Recover
