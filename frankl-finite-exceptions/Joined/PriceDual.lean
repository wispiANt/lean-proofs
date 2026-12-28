module

public import Mathlib.Analysis.InnerProductSpace.Dual
public import Joined.Components
public import Joined.PriceNormalize

@[expose] public section

/-! The finite-dimensional dual alternative in Step 1 of Theorem 4.1. -/

open Set MeasureTheory
open scoped ENNReal BigOperators

noncomputable section

namespace Diffuse

variable {Ω : Type*} [MeasurableSpace Ω]

def priceMomentMap {μ : Measure Ω} {q N : ℕ}
    (a : Fin q → Lp ℝ 2 μ) (g : Fin N → Lp ℝ 2 μ) :
    Lp ℝ 2 μ →L[ℝ] ((Fin q → ℝ) × Vec N) :=
  (ContinuousLinearMap.pi (fun j => innerSL ℝ (a j))).prod
    ((PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin N => ℝ)).symm.toContinuousLinearMap.comp
      (ContinuousLinearMap.pi (fun k => innerSL ℝ (g k))))

private theorem priceMomentMap_score {μ : Measure Ω} {q N : ℕ}
    (a : Fin q → Lp ℝ 2 μ) (g : Fin N → Lp ℝ 2 μ)
    (p : Fin q → ℝ) (v : Vec N) (h : Lp ℝ 2 μ) :
    inner ℝ (priceScoreL2 a g p v) h =
      (∑ j, p j * (priceMomentMap a g h).1 j) + inner ℝ v (priceMomentMap a g h).2 := by
  rw [priceScoreL2_inner, PiLp.inner_apply]
  simp [priceMomentMap, mul_comm]

private theorem priceFunctional_coordinates {q N : ℕ}
    (F : ((Fin q → ℝ) × Vec N) →L[ℝ] ℝ) :
    ∃ (p : Fin q → ℝ) (v : Vec N),
      (∀ j, p j = F (Pi.single j 1, 0)) ∧
      ∀ (x : Fin q → ℝ) (y : Vec N), F (x,y) = (∑ j, p j * x j) + inner ℝ v y := by
  classical
  let p (j : Fin q) := F (Pi.single j 1, 0)
  let G : Vec N →L[ℝ] ℝ := F.comp (ContinuousLinearMap.inr ℝ (Fin q → ℝ) (Vec N))
  let v : Vec N := (InnerProductSpace.toDual ℝ (Vec N)).symm G
  refine ⟨p,v,fun _ => rfl,?_⟩
  intro x y
  have hy : F (0,y) = inner ℝ v y := by
    change G y = inner ℝ v y
    exact (InnerProductSpace.toDual_symm_apply (𝕜 := ℝ) (x := y) (y := G)).symm
  have hs : (∑ j, x j • ((Pi.single j 1, 0) : (Fin q → ℝ) × Vec N)) = (x, 0) := by
    apply Prod.ext
    · rw [Prod.fst_sum]
      funext j
      simp [Finset.sum_apply, Pi.single_apply, Pi.smul_apply, smul_eq_mul, mul_ite]
    · rw [Prod.snd_sum]
      simp
  have hx : F (x,0) = ∑ j, p j * x j := by
    rw [← hs, map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_smul]
    exact mul_comm _ _
  calc
    F (x,y) = F ((x,0) + (0,y)) := by simp
    _ = _ := by rw [map_add, hx, hy]

/-- A bounded density with the requisite moments exists, or the normalized
price score certifies a superlevel mass at most `1/H`. The two cases of the
certificate account for a positive number of scores and for no scores. -/
theorem price_dual_L2 {μ : Measure Ω} [IsProbabilityMeasure μ] {q N : ℕ}
    (hN : 0 < N) (a : Fin q → Lp ℝ 2 μ) (g : Fin N → Lp ℝ 2 μ)
    (E : Set Ω) (hE : MeasurableSet E) (H η : ℝ) (hH : 0 < H) (hη : 0 < η) :
    (∃ h, IsCappedDensity μ E H h ∧ priceMomentMap a g h ∈ priceTarget q N (2 * η)) ∨
    (q = 0 ∧ ∃ v : Vec N, ‖v‖ = 1 ∧
      μ.real (E ∩ {x | 0 ≤ priceScoreL2 a g 0 v x}) ≤ 1 / H) ∨
    (0 < q ∧ ∃ (p : Fin q → ℝ) (v : Vec N),
      (∀ j, 0 ≤ p j) ∧ (∑ j, p j) = 1 ∧
        μ.real (E ∩ {x | 2 * η ≤ priceScoreL2 a g p v x}) ≤ 1 / H) := by
  by_cases hm : μ.real E ≤ 1 / H
  · exact Or.inr (priceScore_mass_small hN a g E H η hm)
  let T := priceMomentMap a g
  let Q := T '' {h | IsCappedDensity μ E H h}
  by_cases h : ∃ x, IsCappedDensity μ E H x ∧ T x ∈ priceTarget q N (2 * η)
  · exact Or.inl h
  have hdisj : Disjoint Q (priceTarget q N (2 * η)) := by
    refine Set.disjoint_left.mpr ?_
    rintro _ ⟨x, hx, rfl⟩ ht
    exact h ⟨x, hx, ht⟩
  obtain ⟨hQc, hQk⟩ := capped_linear_image_convex_compact μ E hE H hH.le T
  obtain ⟨F,u,hsmall,hu,hp⟩ := price_moment_separation (2 * η) Q hQc hQk hdisj
  obtain ⟨p,v,hp',hF⟩ := priceFunctional_coordinates F
  have hp₀ (j : Fin q) : 0 ≤ p j := by rw [hp' j]; exact hp j
  have hu' : u < (2 * η) * ∑ j, p j := by
    rw [Finset.mul_sum]
    rw [hF, inner_zero_right, add_zero] at hu
    simpa [mul_comm] using hu
  have hne : ∃ x, IsCappedDensity μ E H x := capped_density_exists μ E hE H hH (le_of_lt (lt_of_not_ge hm))
  apply Or.inr
  apply normalize_price_separator a g E hE H η u hH hη hne p v hp₀ hu'
  intro x hx
  rw [priceMomentMap_score, ← hF]
  exact hsmall _ ⟨x, hx, rfl⟩

end Diffuse
