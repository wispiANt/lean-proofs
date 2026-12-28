module

public import Joined.PairAggregateProjection
public import Joined.Tree.CurvatureCutoffMass
public import Joined.Tree.CurvatureCutoffTailActual
public import Joined.Tree.CurvatureFirstActualSmooth
public import Joined.Tree.CurvatureFirstWeightRemoval

@[expose] public section

open Finset Window WindowRanks
open scoped BigOperators

namespace WindowTree

/-- The first centered weighted estimate with the shrinking cutoff
removed. Both square budgets come from the same pair projection
estimate used for the actual cutoff. -/
theorem curvature_first_actual_weight :
    ∃ (K₀ : ℕ) (C : ℝ), 0 < C ∧
    ∀ {a : Parameters} {b : Split a} {M : ℕ} {L : ℤ}
      (f : PrivateRankTests b M L) (hf : f.Valid) (hm : b.m ≤ a.n)
      (hM : 0 < M) (hKM : 6*(M+1) ≤ b.K) (hgM : 6*(M+1) ≤ b.g)
      (hKi : 9*b.K ≤ b.m) (hgi : 9*b.g ≤ b.N)
      (hK₀ : K₀ ≤ min b.K b.g) (hSize : b.K+b.g = a.d)
      (hLo : -(M : ℤ) ≤ L) (hHi : L ≤ (M : ℤ))
      (m : ℝ) (c : Fin a.n → ℝ) (hp : f.Projected m c)
      (g g' g'' : ℝ → ℝ) (P A D : ℝ) (hP : 0 < P) (hA : 0 ≤ A) (hD : 0 ≤ D)
      (hMP : (M : ℝ) ≤ P)
      (hder : ∀ x, HasDerivAt g (g' x) x) (hder₂ : ∀ x, HasDerivAt g' (g'' x) x)
      (hderB : ∀ x, |g' x| ≤ A) (hderB₂ : ∀ x, |g'' x| ≤ A)
      (hLip : ∀ x, |g x-g 0| ≤ A*|x|)
      (hPair : pairAggregateError f ≤ (M : ℝ)*D)
      (hSingle : f.average (fun o u => ((f.cutoff o u : ℝ)-m-score c ((chainOfOrders o).row 0))^2) ≤
        (M : ℝ)*D),
    let v (o : ChainOrders b) := score c ((chainOfOrders o).row 0)/P
    |centralPairMean f (fun o u t => (g (v o.1)-g 0)*
      ((f.cutoff o.1 u : ℝ)+(f.cutoff o.2 t : ℝ)-centralAggregateMean f o))| ≤
      C*A*((M : ℝ)^2/(min b.K b.g : ℕ)+M/P*(mergerGain f+D)) := by
  obtain ⟨K₀,C,hC,H⟩ := curvature_first_actual_smooth
  let C' := 5*(C+1)
  have hC' : 0 < C' := by dsimp only [C']; positivity
  refine ⟨K₀,C',hC',?_⟩
  intro a b M L f hf hm hM hKM hgM hKi hgi hK₀' hSize hLo hHi
    m c hp g g' g'' P A D hP hA hD hMP hder hder₂ hderB hderB₂ hLip hPair hSingle v
  obtain ⟨w,hNear,_,hAmp,hBound⟩ := H f hf hm hM hKM hgM hKi hgi hK₀' hSize
    hLo hHi m c hp g g' g'' P A hP hA hMP hder hder₂ hderB hderB₂
  let Ω := (ChainOrders b × ChainOrders b) × Fin f.count × Fin f.count
  let μ := curvatureCutoffPairMass f
  let T (x : Ω) := (f.cutoff x.1.1 x.2.1 : ℝ)
  let Z (x : Ω) := score c ((chainOfOrders x.1.1).row 0)
  let R (x : Ω) := T x+(f.cutoff x.1.2 x.2.2 : ℝ)-centralAggregateMean f x.1
  have hI : b.K+b.K ≤ b.m := by omega
  have hO : b.g+b.g ≤ b.N := by omega
  obtain ⟨hμ,_⟩ := curvature_cutoff_pair_mass_normalized f hf hm hI hO
  obtain ⟨_,hm'⟩ := curvature_private_original_square f hf hm (by omega) (by omega)
    (by omega) (by omega) m c hp
  have hClip (x : Ω) : |T x-m| ≤ 2*M :=
    (abs_sub ..).trans (by dsimp only [T]; linarith only [private_cutoff_abs_bound f hf x.1.1 x.2.1,hm'])
  have hR : (∑ x : Ω, μ x*(R x)^2) ≤ (M : ℝ)*D :=
    (curvature_cutoff_pair_residual_energy f).trans hPair
  have hT : (∑ x : Ω, μ x*(T x-m-Z x)^2) ≤ (M : ℝ)*D := by
    rw [curvature_cutoff_pair_mass_law f (fun o u _ =>
      ((f.cutoff o.1 u : ℝ)-m-score c ((chainOfOrders o.1).row 0))^2),
      curvature_pair_score_first_moment f hf hm hI hO
        (fun o u => ((f.cutoff o u : ℝ)-m-score c ((chainOfOrders o).row 0))^2)]
    exact hSingle
  let B := (C+1)*A
  have hLift : A ≤ B := by dsimp only [B]; nlinarith only [mul_nonneg hC.le hA]
  have hLift' : C*A ≤ B := by dsimp only [B]; linarith
  have h1 := curvature_first_remove_localization univ μ T Z R m M P B g w (Nat.cast_nonneg _) hP
    (by dsimp only [B]; positivity) (fun x _ => hμ x) (fun x _ => hClip x) hNear
    (fun x => (hLip x).trans (mul_le_mul_of_nonneg_right hLift (abs_nonneg _)))
    (fun x => (hAmp x).trans (mul_le_mul_of_nonneg_right hLift' (by positivity)))
  have hSqrt :
      Real.sqrt (∑ x : Ω, μ x*(R x)^2)*Real.sqrt (∑ x : Ω, μ x*(T x-m-Z x)^2) ≤ (M : ℝ)*D := by
    calc
      _ ≤ Real.sqrt ((M : ℝ)*D)*Real.sqrt ((M : ℝ)*D) :=
        mul_le_mul (Real.sqrt_le_sqrt hR) (Real.sqrt_le_sqrt hT) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
      _ = _ := by rw [← sq,Real.sq_sqrt (by positivity)]
  have h1' := h1.trans (mul_le_mul_of_nonneg_left hSqrt (by dsimp only [B]; positivity))
  have hSum (s : ℝ → ℝ) :
      (∑ x : Ω, μ x*R x*s (Z x/P)) =
        centralPairMean f (fun o u t => s (v o.1)*
          ((f.cutoff o.1 u : ℝ)+(f.cutoff o.2 t : ℝ)-centralAggregateMean f o)) := by
    have he : (∑ x : Ω, μ x*R x*s (Z x/P)) =
        ∑ x : Ω, μ x*(s (v x.1.1)*R x) := sum_congr rfl fun _ _ => by dsimp only [v,Z]; ring
    rw [he]
    exact curvature_cutoff_pair_mass_law f (fun o u t => s (v o.1)*
      ((f.cutoff o.1 u : ℝ)+(f.cutoff o.2 t : ℝ)-centralAggregateMean f o))
  rw [hSum w,hSum (fun x => g x-g 0)] at h1'
  have hGain : 0 ≤ mergerGain f := by
    unfold mergerGain
    refine sum_nonneg fun z _ => ?_
    rw [Window.expectation,← expect_eq_sum_div_card]
    exact expect_nonneg fun X _ => mul_nonneg (frozen_aggregate_trial_probability f hf z X).1
      (sub_nonneg.mpr (frozen_aggregate_trial_probability f hf z X).2)
  refine (show |(_ : ℝ)| ≤ |_-_|+|_| from by
    simpa only [sub_zero] using (abs_sub_le _ _ (0 : ℝ))).trans ((add_le_add h1' hBound).trans ?_)
  have hC₁ : C ≤ C' := by dsimp only [C']; linarith
  have hC₂ : 4*(C+1) ≤ C' := by dsimp only [C']; linarith
  calc
    _ = C*A*((M : ℝ)^2/(min b.K b.g : ℕ)+M/P*mergerGain f)+4*(C+1)*A*(M/P*D) := by dsimp only [B]; ring
    _ ≤ C'*A*((M : ℝ)^2/(min b.K b.g : ℕ)+M/P*mergerGain f)+C'*A*(M/P*D) :=
      add_le_add (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC₁ hA) (by positivity))
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC₂ hA) (by positivity))
    _ = _ := by ring

end WindowTree
