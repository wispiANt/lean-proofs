module

public import Joined.BridgeBisectionLaw
public import Joined.BridgeExponential
public import Joined.SplitTails

@[expose] public section

/-! The conditional count innovation estimates for either child (§3.2). -/

open Finset MeasureTheory ProbabilityTheory
open scoped ENNReal

noncomputable section

namespace Diffuse

/-- The update using a single fresh Gaussian coordinate has the exact
conditional square-root moment estimate. -/
theorem bridge_child_innovation_mgf (l k : ℕ) (hk : k ≤ l) (right : Bool)
    (s : ℝ) (hs : 0 ≤ s) (hs' : s ≤ 1/8) :
    let m := if right then l-l/2 else l/2
    let Y (z : ℝ) := if right then k-splitChildCount l k z else splitChildCount l k z
    (∫⁻ z, ENNReal.ofReal (Real.exp (s*(Real.sqrt (Y z : ℝ) -
      Real.sqrt ((k : ℝ)*m/l))^2)) ∂gaussianReal 0 1) ≤ ENNReal.ofReal (Real.exp (6*s)) := by
  intro m Y
  let S : Finset (Fin l) := univ
  let L := S.filter (fun i => i.val < l/2)
  let R := S \ L
  let U := if right then R else L
  have hS : S.card = l := by simp [S]
  have hL : L.card = l/2 := by
    have he : L = (univ : Finset (Fin (l/2))).map (Fin.castLEEmb (Nat.div_le_self l 2)) := by
      ext i
      simp only [L,S,mem_filter,mem_univ,true_and,mem_map]
      constructor
      · intro hi
        exact ⟨⟨i.val,hi⟩,Fin.ext rfl⟩
      · rintro ⟨x,rfl⟩
        exact x.isLt
    rw [he,card_map,card_univ,Fintype.card_fin]
  have hR : R.card = l-l/2 := by
    rw [card_sdiff_of_subset (filter_subset _ _),hS,hL]
  have hUS : U ⊆ S := by cases right <;> simp [U,R,L,filter_subset]
  have hU : U.card = m := by cases right <;> simp [U,m,hR,hL]
  let X (D : Finset (Fin l)) := (D ∩ U).card
  let T (q : ℕ) := if right then k-q else q
  let P := Measure.uniformOfFinset (S.powersetCard k)
  have hP₁ : ∀ᵐ D ∂P, D ∈ S.powersetCard k := by
    change (↑(S.powersetCard k) : Set (Finset (Fin l))) ∈ ae P
    rw [mem_ae_iff,show P = Measure.uniformOfFinset (S.powersetCard k) from rfl,
      Measure.uniformOfFinset_apply]
    simp
  have hX (D : Finset (Fin l)) (hD : D ∈ S.powersetCard k) : X D = T (countPrefix D (l/2)) := by
    have hl (D : Finset (Fin l)) : D ∩ L = D.filter (fun i => i.val < l/2) := by
      ext i
      simp [L,S]
    cases right
    · simp [X,T,U,hl,countPrefix]
    · have hr : D ∩ R = D \ (D ∩ L) := by
        ext i
        simp [R,S]
      have hsum := card_sdiff_of_subset (show D ∩ L ⊆ D from inter_subset_left)
      change (D ∩ R).card = k-countPrefix D (l/2)
      rw [hr,hsum,(mem_powersetCard.mp hD).2,hl]
      rfl
  have hcomp : P.map X = (splitCountLaw l k (l/2)).map T := by
    rw [splitCountLaw,Measure.map_map Measurable.of_discrete Measurable.of_discrete]
    exact Measure.map_congr (hP₁.mono fun D hD => hX D hD)
  have : IsProbabilityMeasure (splitCountLaw l k (l/2)) := split_count_law_prob hk _
  have hMap : (gaussianReal 0 1).map Y = P.map X := by
    have hq := gaussianNatQuantile_measurePreserving (splitCountLaw l k (l/2))
    rw [hcomp,← hq.map_eq,Measure.map_map Measurable.of_discrete hq.measurable]
    rfl
  have hY : Measurable Y := Measurable.of_discrete (f := T) |>.comp (splitChildCount_cdf_measurable l k)
  let A (z : ℝ) := (Real.sqrt (Y z : ℝ) - Real.sqrt ((k : ℝ)*m/l))^2
  refine bridge_innovation_exp (gaussianReal 0 1) A (by fun_prop) (fun _ => sq_nonneg _) ?_ s hs hs'
  intro a ha
  have he : {z | a < A z} ⊆ Y ⁻¹' {y | Real.sqrt a ≤
      |Real.sqrt (y : ℝ)-Real.sqrt ((k : ℝ)*m/l)|} := by
    intro z hz
    change a < A z at hz
    change Real.sqrt a ≤ |Real.sqrt (Y z : ℝ)-Real.sqrt ((k : ℝ)*m/l)|
    have hsq : a ≤ |Real.sqrt (Y z : ℝ)-Real.sqrt ((k : ℝ)*m/l)|^2 := by
      simpa only [sq_abs] using hz.le
    exact Real.sqrt_le_iff.mpr ⟨abs_nonneg _,hsq⟩
  refine (measure_mono he).trans ?_
  rw [← Measure.map_apply hY MeasurableSet.of_discrete,hMap]
  have ht := split_count_sqrt_tail S U hUS (hS ▸ hk) (Real.sqrt a) (Real.sqrt_nonneg _)
  rw [hU,hS,Real.sq_sqrt ha] at ht
  have : IsProbabilityMeasure (P.map X) := hMap ▸ (Measure.isProbabilityMeasure_map_iff hY.aemeasurable).mpr inferInstance
  have hfin := measure_ne_top (P.map X) {y | Real.sqrt a ≤
    |Real.sqrt (y : ℝ)-Real.sqrt ((k : ℝ)*m/l)|}
  exact (ENNReal.le_ofReal_iff_toReal_le hfin (by positivity)).mpr ht

end Diffuse
