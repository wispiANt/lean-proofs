module

public import Joined.Tree.CurvatureCutoffMass
public import Joined.Tree.CurvatureCutoffTailActual
public import Joined.Tree.CurvaturePairCutoffRemoval

@[expose] public section

open Finset Window WindowRanks
open scoped BigOperators

namespace WindowTree

/-- Rescaling the score by P and taking both row marginals gives
fixed-radius fourth-tail bounds for the pair and its union. -/
theorem curvature_actual_pair_tail {a : Parameters} {b : Split a} {M : ℕ} {L : ℤ}
    (f : PrivateRankTests b M L) (hf : f.Valid) (hm : b.m ≤ a.n)
    (hK : 2 ≤ b.K) (hg : 2 ≤ b.g) (hI : 2*b.K ≤ b.m) (hO : 2*b.g ≤ b.N)
    (m : ℝ) (c : Fin a.n → ℝ) (hp : f.Projected m c)
    (P D : ℝ) (hP : 0 < P) (hMP : 320*M ≤ P)
    (hS : f.average (fun o t => ((f.cutoff o t : ℝ)-m-score c ((chainOfOrders o).row 0))^2) ≤ M*D) :
    let Ω := (ChainOrders b × ChainOrders b) × Fin f.count × Fin f.count
    let μ := curvatureCutoffPairMass f
    let v (o : ChainOrders b) := score c ((chainOfOrders o).row 0)/P
    (∑ p : Ω, μ p*(if 1/2 < |v p.1.1| then (v p.1.1)^4 else 0)) ≤ 1728*(M : ℝ)^3*D/P^4 ∧
    (∑ p : Ω, μ p*(if 1 < |v p.1.1+v p.1.2| then (v p.1.1+v p.1.2)^4 else 0)) ≤
      55296*(M : ℝ)^3*D/P^4 := by
  intro Ω μ v
  let J (o : ChainOrders b) := if (1/2 : ℝ) < |v o| then (v o)^4 else 0
  let Z (o : ChainOrders b) := score c ((chainOfOrders o).row 0)
  have hJ (o : ChainOrders b) :
      J o = (if 2*(P/4) < |Z o| then (Z o)^4 else 0)/P^4 := by
    have he : (1/2 : ℝ) < |v o| ↔ 2*(P/4) < |Z o| := by
      change (1/2 : ℝ) < |Z o/P| ↔ _
      rw [abs_div,abs_of_pos hP,lt_div_iff₀ hP]
      congr 1
      ring
    unfold J
    by_cases h : (1/2 : ℝ) < |v o|
    · rw [if_pos h,if_pos (he.mp h)]
      dsimp [v,Z]; rw [div_pow]
    · rw [if_neg h,if_neg (fun t => h (he.mpr t)),zero_div]
  have hA := curvature_private_actual_fourth_tail f hf hm hK hg hI hO m c hp (P/4)
    (by positivity) (by linarith only [hMP])
  have hJ₀ : f.average (fun o _ => J o) ≤ 1728*(M : ℝ)^3*D/P^4 := by
    refine (show f.average (fun o _ => J o) =
      f.average (fun o _ => if 2*(P/4) < |Z o| then (Z o)^4 else 0)/P^4 from by
        simp only [hJ,PrivateRankTests.average,Window.expectation,div_eq_mul_inv,mul_assoc,sum_mul]
        exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring).le.trans ?_
    apply div_le_div_of_nonneg_right _ (by positivity)
    change f.average (fun o _ => if 2*(P/4) < |Z o| then (Z o)^4 else 0) ≤ _
    exact hA.trans ((mul_le_mul_of_nonneg_left hS (by positivity : 0 ≤ 1728*(M : ℝ)^2)).trans_eq (by ring))
  have h₁ : (∑ p : Ω, μ p*J p.1.1) ≤ 1728*(M : ℝ)^3*D/P^4 := by
    rw [curvature_cutoff_pair_mass_law f (fun o _ _ => J o.1),
      curvature_pair_score_first_moment f hf hm (by omega) (by omega) (fun o _ => J o)]
    exact hJ₀
  have h₂ : (∑ p : Ω, μ p*J p.1.2) ≤ 1728*(M : ℝ)^3*D/P^4 := by
    rw [curvature_cutoff_pair_mass_law f (fun o _ _ => J o.2),
      central_pair_mean_swap f (fun o _ _ => J o.2)]
    exact (curvature_pair_score_first_moment f hf hm (by omega) (by omega) (fun o _ => J o)).trans_le hJ₀
  refine ⟨h₁,?_⟩
  have hW := (curvature_cutoff_pair_mass_normalized f hf hm (by omega) (by omega)).1
  refine (curvature_aggregate_fourth_tail (univ : Finset Ω) μ (fun p => v p.1.1) (fun p => v p.1.2)
    1 _ _ (by norm_num) (fun x _ => hW x) h₁ h₂).trans_eq ?_
  ring

end WindowTree
