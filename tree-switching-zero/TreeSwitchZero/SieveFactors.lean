module

public import TreeSwitchZero.ScoreTest

@[expose] public section


/-! The selected small blocks divide the characteristic polynomial simultaneously.
One integer value distinguishes all ten, and monicity lets us descend the product
divisibility to integer coefficients before evaluating. -/
namespace TreeSwitchZero.Enumeration
open Polynomial Classification Visibility TreePilot Finset
open scoped Classical

theorem small_injective : Function.Injective small := by
  have checked : ∀ i j : Fin 10, value (coeffs i) 5 = value (coeffs j) 5 → i = j := by
    decide +kernel
  intro i j h
  apply checked
  rw [← (int_spec _).2.2.2, ← (int_spec _).2.2.2]
  have e : intPoly (coeffs i) = intPoly (coeffs j) := by
    apply Polynomial.map_injective (algebraMap ℤ ℝ) Int.cast_injective
    rw [lift_map,lift_map,h]
  rw [e]

theorem score_product {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (t : Shape) (eq : (G.adjMatrix ℝ).charpoly = (matrix (model t)).charpoly)
    (s : Finset (Fin 10)) (h : ∀ i ∈ s, small i ∈ blocks (G.adjMatrix ℝ)) (x : ℤ) :
    (∏ i ∈ s, value (coeffs i) x) ∣ (score x t).1 := by
  have div : (∏ i ∈ s, (small i).map (algebraMap ℚ ℝ)) ∣ (G.adjMatrix ℝ).charpoly := by
    apply Finset.prod_dvd_of_coprime _ (fun i hi => (block_spec G (h i hi)).2)
    intro i hi j hj e
    have a := (block_spec G (h i hi)).1
    have b := (block_spec G (h j hj)).1
    have cop : IsCoprime (small i) (small j) := by
      rw [a.irreducible.coprime_iff_not_dvd]
      intro d
      exact e (small_injective (eq_of_monic_of_associated a.monic b.monic
        (a.irreducible.associated_of_dvd b.irreducible d)))
    exact cop.map (mapRingHom (algebraMap ℚ ℝ))
  have dm : (∏ i ∈ s, intPoly (coeffs i)) ∣ (score (X : ℤ[X]) t).1 := by
    rw [← Polynomial.map_dvd_map (algebraMap ℤ ℝ) Int.cast_injective
      (monic_prod_of_monic _ _ (fun i _ => (int_spec (coeffs i)).1))]
    have e : ((score (X : ℤ[X]) t).1).map (algebraMap ℤ ℝ) = (matrix (model t)).charpoly := by
      rw [score_charpoly]
      simpa using congrArg Prod.fst (score_map (mapRingHom (algebraMap ℤ ℝ)) X t)
    simp only [e, ← eq, Polynomial.map_prod, lift_map]
    exact div
  have ev := eval_dvd (x := x) dm
  rw [eval_prod,show eval x (score (X : ℤ[X]) t).1 = (score x t).1 by
    simpa using congrArg Prod.fst (score_map (evalRingHom x) X t)] at ev
  simpa only [(int_spec _).2.2.2] using ev

end TreeSwitchZero.Enumeration
