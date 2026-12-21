module

public import TreeSwitchZero.SieveFactors

@[expose] public section


/-! At budget zero, every one of the ten small factors is needed.
Their product divides every integer evaluation of the score. -/
namespace TreeSwitchZero.Enumeration
open Polynomial Classification Visibility Finset
open scoped Classical

theorem passes_product {n : ℕ} {t : Shape} (p : Passes n (model t)) (x : ℤ)
    (s : Finset (Fin 10)) (h : ∀ i ∈ s, Needed n i) :
    (∏ i ∈ s, value (coeffs i) x) ∣ (score x t).1 := by
  have known (i : Fin 10) : (small i).Monic ∧ Irreducible (small i) := by
    have e : small i = monicPoly (coeffs i) := by
      apply Polynomial.map_injective (algebraMap ℚ ℝ) (algebraMap ℚ ℝ).injective
      rw [← (int_spec _).2.2.1,Polynomial.map_map,← IsScalarTower.algebraMap_eq,lift_map]
    rw [e]
    exact ⟨(monicPoly_spec _).1,irred _ ((show ∀ j, coeffs j ∈ factors by decide +kernel) i)⟩
  have div : (∏ i ∈ s, (small i).map (algebraMap ℚ ℝ)) ∣ (matrix (model t)).charpoly := by
    apply Finset.prod_dvd_of_coprime _ (fun i hi => p i (h i hi))
    intro i _ j _ e
    have cop : IsCoprime (small i) (small j) := by
      rw [(known i).2.coprime_iff_not_dvd]
      intro d
      exact e (small_injective (eq_of_monic_of_associated (known i).1 (known j).1
        ((known i).2.associated_of_dvd (known j).2 d)))
    exact cop.map (mapRingHom (algebraMap ℚ ℝ))
  have dm : (∏ i ∈ s, intPoly (coeffs i)) ∣ (score (X : ℤ[X]) t).1 := by
    rw [← Polynomial.map_dvd_map (algebraMap ℤ ℝ) Int.cast_injective
      (monic_prod_of_monic _ _ (fun i _ => (int_spec (coeffs i)).1))]
    have e : ((score (X : ℤ[X]) t).1).map (algebraMap ℤ ℝ) = (matrix (model t)).charpoly := by
      rw [score_charpoly]
      simpa using congrArg Prod.fst (score_map (mapRingHom (algebraMap ℤ ℝ)) X t)
    simp only [e, Polynomial.map_prod, lift_map]
    exact div
  have ev := eval_dvd (x := x) dm
  rw [eval_prod,show eval x (score (X : ℤ[X]) t).1 = (score x t).1 by
    simpa using congrArg Prod.fst (score_map (evalRingHom x) X t)] at ev
  simpa only [(int_spec _).2.2.2] using ev

end TreeSwitchZero.Enumeration
