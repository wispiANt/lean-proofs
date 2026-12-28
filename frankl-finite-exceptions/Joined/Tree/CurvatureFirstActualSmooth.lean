module

public import Joined.Tree.CurvatureActualScoreBudget
public import Joined.Tree.CurvatureFirstSmoothWeight
public import Joined.Tree.CurvatureNarrowWeight

@[expose] public section

open Finset Window WindowRanks
open scoped BigOperators

namespace WindowTree

/-- Actual first weighted residual estimate for the localized
smooth test, with all finite score estimates supplied by projection. -/
theorem curvature_first_actual_smooth :
    ∃ (K₀ : ℕ) (C : ℝ), 0 < C ∧
    ∀ {a : Parameters} {b : Split a} {M : ℕ} {L : ℤ}
      (f : PrivateRankTests b M L) (hf : f.Valid) (hm : b.m ≤ a.n)
      (hM : 0 < M) (hKM : 6*(M+1) ≤ b.K) (hgM : 6*(M+1) ≤ b.g)
      (hKi : 9*b.K ≤ b.m) (hgi : 9*b.g ≤ b.N)
      (hK₀ : K₀ ≤ min b.K b.g) (hSize : b.K+b.g = a.d)
      (hLo : -(M : ℤ) ≤ L) (hHi : L ≤ (M : ℤ))
      (m : ℝ) (c : Fin a.n → ℝ) (hp : f.Projected m c)
      (g g' g'' : ℝ → ℝ) (P A : ℝ) (hP : 0 < P) (hA : 0 ≤ A)
      (hMP : (M : ℝ) ≤ P)
      (hder : ∀ x, HasDerivAt g (g' x) x) (hder₂ : ∀ x, HasDerivAt g' (g'' x) x)
      (hderB : ∀ x, |g' x| ≤ A) (hderB₂ : ∀ x, |g'' x| ≤ A),
    let v (X : Row a.n) := score c X/P
    let R (o : ChainOrders b) := (chainOfOrders o).row 0
    ∃ w : ℝ → ℝ,
      (∀ z, |z| ≤ 4*(M/P) → w z = g z-g 0) ∧
      (∀ z, 6*(M/P) ≤ |z| → w z = 0) ∧
      (∀ z, |w z| ≤ C*A*(M/P)) ∧
      |centralPairMean f (fun o u t => w (v (R o.1))*
        ((f.cutoff o.1 u : ℝ)+(f.cutoff o.2 t : ℝ)-centralAggregateMean f o))| ≤
        C*A*((M : ℝ)^2/(min b.K b.g : ℕ)+M/P*mergerGain f) := by
  obtain ⟨K₀,C,hC,h⟩ := curvature_first_smooth_weight
  obtain ⟨D,hD,hD'⟩ := curvature_narrow_smooth_weight
  let H := ∑' i : ℕ, (2*(i : ℝ))*(Real.sqrt (3/4))^i
  let E := 4+144*H
  let B := D*(36*E+C+36)+D
  have hH : 0 ≤ H := tsum_nonneg fun _ => by positivity
  have hB : 0 < B := by dsimp only [B,E]; positivity
  refine ⟨K₀,B,hB,?_⟩
  intro a b M L f hf hm hM hKM hgM hKi hgi hK₀' hSize hLo hHi m c hp
    g g' g'' P A hP hA hMP hder hder₂ hderB hderB₂ v R
  have hM' : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  obtain ⟨w,w',hNear,hFar,hAmp,hLip,hTaylor,hDif⟩ :=
    hD' g g' g'' (M/P) A (by positivity) ((div_le_one hP).mpr hMP) hA hder hder₂ hderB hderB₂
  refine ⟨w,hNear,hFar,?_,?_⟩
  · intro z
    refine (hAmp z).trans ?_
    have he : D ≤ B := by dsimp only [B,E]; nlinarith only [hD,hC,hH,mul_nonneg hD.le hH,mul_nonneg hD.le hC.le]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right he hA) (by positivity)
  have hs := curvature_projected_score_steps f hf hm hKM hgM (by omega) (by omega) m c hp P hP
  have hAmp' (z : ℝ) : |w z| ≤ D*A*M/P := (hAmp z).trans_eq (by ring)
  have hT (z d : ℝ) : |w (z+d)-w z-w' z*d| ≤ (D*A*P/M)*d^2 := by
    refine (hTaylor z d).trans_eq ?_
    field_simp
  have hmain := h f hf hm hM hKM hgM hKi hgi hK₀' hSize hLo hHi v w w' P 4 (D*A)
    hP (by norm_num) (by positivity) hMP hAmp' hLip hT hDif
    (fun i hi => (hs i (abs_le.mpr ⟨(mem_Ioc.mp hi).1.le,(mem_Ioc.mp hi).2⟩)).1)
    (fun i hi => (hs i (abs_le.mpr ⟨(mem_Ico.mp hi).1,(mem_Ico.mp hi).2.le⟩)).2)
  have hGain : 0 ≤ mergerGain f := by
    unfold mergerGain
    refine sum_nonneg fun z _ => ?_
    rw [Window.expectation,← expect_eq_sum_div_card]
    exact expect_nonneg fun X _ =>
      mul_nonneg (frozen_aggregate_trial_probability f hf z X).1
        (sub_nonneg.mpr (frozen_aggregate_trial_probability f hf z X).2)
  have hcoef : D*(36*E+C+32) ≤ B := by
    dsimp only [B]
    nlinarith only [hD]
  have hcoef' : 4*D ≤ B := by
    dsimp only [B,E]
    nlinarith only [hD,hC,hH,mul_nonneg hD.le hH,mul_nonneg hD.le hC.le]
  refine hmain.trans ?_
  calc
    _ = (D*(36*E+C+32))*A*((M : ℝ)^2/(min b.K b.g : ℕ))+
        (4*D)*A*((M : ℝ)/P*mergerGain f) := by dsimp only [E,H]; ring
    _ ≤ B*A*((M : ℝ)^2/(min b.K b.g : ℕ))+B*A*((M : ℝ)/P*mergerGain f) :=
      add_le_add (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hcoef hA) (by positivity))
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hcoef' hA) (by positivity))
    _ = _ := by ring

end WindowTree
