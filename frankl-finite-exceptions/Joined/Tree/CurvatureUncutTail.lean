module

public import Joined.Tree.CurvatureActualPairTail
public import Joined.Tree.CurvatureCompactDerivatives

@[expose] public section

open Finset Window WindowRanks

namespace WindowTree

/-- Removing a fixed smooth cutoff costs the actual projected-score
fourth tail against the pair residual. -/
theorem curvature_uncut_tail_on_pair {a : Parameters} {b : Split a} {M : ℕ} {L : ℤ}
    (f : PrivateRankTests b M L) (hf : f.Valid) (hm : b.m ≤ a.n)
    (hK : 2 ≤ b.K) (hg : 2 ≤ b.g) (hI : 2*b.K ≤ b.m) (hO : 2*b.g ≤ b.N)
    (m : ℝ) (c : Fin a.n → ℝ) (hp : f.Projected m c)
    (P D : ℝ) (hP : 0 < P) (hMP : 320*M ≤ P) (hD : 0 ≤ D)
    (hS : f.average (fun o t => ((f.cutoff o t : ℝ)-m-score c ((chainOfOrders o).row 0))^2) ≤ M*D)
    (hR : pairAggregateError f ≤ M*D)
    (g χ : ℝ → ℝ) (A : ℝ) (hA : 0 ≤ A) (hG : ∀ x, |g x| ≤ A*(x^2+1))
    (hχ : ∀ x, χ x ∈ Set.Icc 0 1) (hχ₀ : ∀ x, |x| ≤ 1 → χ x = 1) :
    let v (o : ChainOrders b) := score c ((chainOfOrders o).row 0)/P
    let R (o : ChainOrders b × ChainOrders b) (u t : Fin f.count) :=
      (f.cutoff o.1 u : ℝ)+(f.cutoff o.2 t : ℝ)-centralAggregateMean f o
    (∀ V : (ChainOrders b × ChainOrders b) → ℝ,
      (∀ o, V o = v o.1) ∨ (∀ o, V o = v o.1+v o.2) →
      |centralPairMean f (fun o u t => R o u t*(g (V o)-χ (V o)*g (V o)))| ≤
        110592*A*(M : ℝ)^2*D/P^2) := by
  intro v R V hV
  let Ω := (ChainOrders b × ChainOrders b) × Fin f.count × Fin f.count
  let μ := curvatureCutoffPairMass f
  obtain ⟨hμ,_⟩ := curvature_cutoff_pair_mass_normalized f hf hm (by omega) (by omega)
  obtain ⟨hOne,hTwo⟩ := curvature_actual_pair_tail f hf hm hK hg hI hO m c hp P D hP hMP hS
  let D' := 55296*D
  have hD' : 0 ≤ D' := by dsimp only [D']; positivity
  have hR' : (∑ p : Ω, μ p*(R p.1 p.2.1 p.2.2)^2) ≤ (M : ℝ)*D' := by
    refine ((curvature_cutoff_pair_residual_energy f).trans hR).trans ?_
    exact mul_le_mul_of_nonneg_left (by dsimp [D']; linarith only [hD]) (Nat.cast_nonneg _)
  have ht : (∑ p : Ω, μ p*(if 1 < |V p.1| then (V p.1)^4 else 0)) ≤ (M : ℝ)^3*D'/(P^2)^2 := by
    have he : (M : ℝ)^3*D'/(P^2)^2 = 55296*(M : ℝ)^3*D/P^4 := by dsimp [D']; ring
    rw [he]
    rcases hV with h | h
    · simp only [h]
      have ht' (o : ChainOrders b) :
          (if (1 : ℝ) < |v o| then (v o)^4 else 0) ≤
            (if (1/2 : ℝ) < |v o| then (v o)^4 else 0) := by
        by_cases hp : (1 : ℝ) < |v o|
        · rw [if_pos hp,if_pos (show (1/2 : ℝ) < |v o| by linarith only [hp])]
        · rw [if_neg hp]
          split <;> positivity
      refine (sum_le_sum fun p _ => mul_le_mul_of_nonneg_left (ht' p.1.1) (hμ p)).trans (hOne.trans ?_)
      exact div_le_div_of_nonneg_right (by nlinarith only [mul_nonneg (show 0 ≤ (M : ℝ)^3 by positivity) hD]) (by positivity)
    · simpa only [h] using hTwo
  have h := curvature_remove_smooth_weight (univ : Finset Ω) μ (fun p => R p.1 p.2.1 p.2.2)
    (fun p => V p.1) g χ 1 A 1 M D' (P^2) (by norm_num) hA (by norm_num)
    (Nat.cast_nonneg _) hD' (sq_pos_of_pos hP) (fun p _ => hμ p) hG hχ hχ₀ hR' ht
  simp only [mul_assoc] at h
  rw [curvature_cutoff_pair_mass_law f (fun o u t => R o u t*(g (V o)-χ (V o)*g (V o)))] at h
  exact h.trans_eq (by dsimp [D']; ring)

end WindowTree
