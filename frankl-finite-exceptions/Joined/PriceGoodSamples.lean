module

public import Mathlib.MeasureTheory.Measure.RegularityCompacts
public import Joined.PriceGroupScores
public import Joined.PriceRestrictedDensity
public import Joined.PriceSelectedLaw
public import Joined.PriceSumDensity

@[expose] public section

/-! A good group density is supported on the sums of actual carrier
points whose group scores all exceed the required threshold. -/

open Set Filter MeasureTheory ProbabilityTheory Finset TopologicalSpace
open scoped ENNReal
noncomputable section

namespace Diffuse

def priceGoodGroup {Ω : Type*} {q : ℕ} (a : Fin q → Ω → ℝ)
    (E : Set Ω) (η : ℝ) (m : ℕ) : Set (Fin m → Ω) :=
  {p | (∀ i, p i ∈ E) ∧ ∀ j, (m:ℝ)*η < ∑ i, a j (p i)}

theorem price_good_group_density {Ω : Type*} [TopologicalSpace Ω] [T2Space Ω]
    [SecondCountableTopology Ω] [IsCompletelyPseudoMetrizableSpace Ω]
    [MeasurableSpace Ω] [BorelSpace Ω] {q n : ℕ}
    (ρ : Measure Ω) [IsProbabilityMeasure ρ] (Z : Ω → Vec n) (hZ : Continuous Z)
    (a : Fin q → Ω → ℝ) (A η : ℝ) (hη : 0 < η)
    (ha : ∀ j, Measurable (a j)) (haA : ∀ j x, |a j x| ≤ A)
    (hMean : ∀ j, (7/5)*η ≤ ∫ x, a j x ∂ρ)
    (E : Set Ω) (hE : MeasurableSet E) (hρ : ∀ᵐ x ∂ρ, x ∈ E)
    (m : ℕ) (hm : 0 < m) (f : Vec n → ℝ)
    (hf : Continuous f) (hfI : Integrable f) (hf₀ : ∀ x, 0 ≤ f x)
    (hLaw : priceSampleSum (ρ.map Z) m = volume.withDensity (fun x => ENNReal.ofReal (f x))) :
    ∃ g : Vec n → ℝ, Integrable g ∧ (∀ x, 0 ≤ g x ∧ g x ≤ f x) ∧
      (∀ x, 0 < g x → ∃ p ∈ priceGoodGroup a E η m, (∑ i, Z (p i)) = x) ∧
      (∫ x, f x-g x) ≤ ((q:ℝ)*(A^2/((2/5)*η)^2)+1)/(m:ℝ) := by
  let Q := Measure.pi (fun _ : Fin m => ρ)
  let S (p : Fin m → Ω) := ∑ i, Z (p i)
  let D := priceGoodGroup a E η m
  have hS : Continuous S := continuous_finsetSum _ fun i _ => hZ.comp (continuous_apply i)
  have hD₁ : MeasurableSet {p : Fin m → Ω | ∀ i, p i ∈ E} := by
    rw [Set.ofPred_forall]
    exact MeasurableSet.iInter fun i : Fin m => hE.preimage (measurable_pi_apply i)
  have hD₂ : MeasurableSet {p : Fin m → Ω | ∀ j, (m:ℝ)*η < ∑ i, a j (p i)} := by
    rw [Set.ofPred_forall]
    refine MeasurableSet.iInter fun j : Fin q => measurableSet_lt measurable_const ?_
    exact Finset.measurable_sum Finset.univ fun i _ => (ha j).comp (measurable_pi_apply i)
  have hD : MeasurableSet D := hD₁.inter hD₂
  let M := {p : Fin m → Ω | ∃ j, (∑ i, a j (p i)) ≤ (m:ℝ)*η}
  have hEin : ∀ᵐ p ∂Q, ∀ i, p i ∈ E := ae_all_iff.mpr fun i =>
    (measurePreserving_eval _ i).quasiMeasurePreserving.ae hρ
  have hFail : Dᶜ =ᵐ[Q] M := by
    filter_upwards [hEin] with p hp
    simp [D,priceGoodGroup,M,hp,not_lt]
  have hBound := price_group_score_failure ρ a A η hη ha haA hMean m hm
  have hLaw' : Q.map S = priceSampleSum (ρ.map Z) m := by
    unfold priceSampleSum
    rw [← Measure.pi_map_pi (fun _ : Fin m => hZ.measurable.aemeasurable),
      Measure.map_map (by fun_prop) (by fun_prop)]
    rfl
  have hε : 0 < (1:ℝ)/(m:ℝ) := by positivity
  obtain ⟨g,_,hg,hgB,hImg,hLoss⟩ := price_restricted_density Q S hS f hf.measurable hfI hf₀
    (hLaw'.trans hLaw) D hD _ hε
  refine ⟨g,hg,hgB,hImg,?_⟩
  rw [measureReal_congr hFail] at hLoss
  refine hLoss.trans ((add_le_add hBound le_rfl).trans_eq ?_)
  ring

end Diffuse
