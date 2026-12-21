module

public import TreeSwitchZero.SieveFactors

@[expose] public section


/-! Closure of the small blocks under negating roots. The parity identity
comes from the matching recurrence and needs no choice of a bipartition. -/
namespace TreeSwitchZero.Enumeration
open Polynomial Classification Visibility TreePilot Finset Shape
open scoped Classical

theorem score_neg (t : Shape) (x : ℝ) :
    (score (-x) t).1 = (-1)^(order t) * (score x t).1 ∧
    (score (-x) t).2 = -((-1)^(order t) * (score x t).2) := by
  induction t with
  | tip => simp [score,order]
  | fork a b ia ib =>
    simp only [score, order, ia.1, ia.2, ib.1, ib.2, pow_add]
    constructor <;> ring

def partner : Fin 10 → Fin 10 := ![0,2,1,4,3,5,7,6,9,8]

private theorem companion (i : Fin 10) (x : ℝ)
    (hx : eval x ((small i).map (algebraMap ℚ ℝ)) = 0) :
    eval (-x) ((small (partner i)).map (algebraMap ℚ ℝ)) = 0 := by
  fin_cases i <;> norm_num [small,partner,Polynomial.map_ofNat] at * <;> linarith

theorem paired {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (t : Shape) (eq : (G.adjMatrix ℝ).charpoly = (matrix (model t)).charpoly)
    (i : Fin 10) (hi : small i ∈ blocks (G.adjMatrix ℝ)) :
    small (partner i) ∈ blocks (G.adjMatrix ℝ) := by
  let A := G.adjMatrix ℝ
  have h (x : ℝ) : eval x A.charpoly = (score x t).1 := by
    rw [show A.charpoly = _ from eq, score_charpoly]
    simpa using congrArg Prod.fst (score_map (evalRingHom x) X t)
  obtain ⟨x,hx,he⟩ := mem_image.mp hi
  have hx' : eval x A.charpoly = 0 := (mem_roots A.charpoly_monic.ne_zero).mp
    (Multiset.mem_toFinset.mp hx)
  rw [h] at hx'
  refine mem_image.mpr ⟨-x,Multiset.mem_toFinset.mpr
    ((mem_roots A.charpoly_monic.ne_zero).mpr ?_),?_⟩
  · rw [IsRoot, h,(score_neg _ _).1,hx',mul_zero]
  have a : small (partner i) = monicPoly (coeffs (partner i)) := by
    apply Polynomial.map_injective (algebraMap ℚ ℝ) (algebraMap ℚ ℝ).injective
    rw [← (int_spec _).2.2.1, Polynomial.map_map, ← IsScalarTower.algebraMap_eq, lift_map]
  have b : ∀ j, coeffs j ∈ factors := by decide +kernel
  symm
  apply minpoly.eq_of_irreducible_of_monic (a.symm ▸ irred _ (b (partner i))) _
    (a.symm ▸ (monicPoly_spec _).1)
  rw [← eval_map_algebraMap]
  apply companion
  rw [← he, eval_map_algebraMap]
  exact minpoly.aeval ℚ x

end TreeSwitchZero.Enumeration
