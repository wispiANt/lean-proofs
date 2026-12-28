module

public import Mathlib.Analysis.MeanInequalities
public import Joined.WindowMerge.TripleHypercontractivity

@[expose] public section

open scoped BigOperators

namespace WindowMerge

noncomputable section

/-- Weighted finite Hölder with the conjugate exponents of the
three-atom product estimate. -/
theorem weighted_jump_holder {Ω : Type*} [Fintype Ω] (w f g : Ω → ℝ)
    (hw : ∀ x, 0 ≤ w x) :
    |∑ x, w x*f x*g x| ≤
      (∑ x, w x*|f x|^(17/9:ℝ))^(9/17:ℝ)*
        (∑ x, w x*|g x|^(17/8:ℝ))^(8/17:ℝ) := by
  let U (x : Ω) := (w x)^(9/17:ℝ)*|f x|
  let V (x : Ω) := (w x)^(8/17:ℝ)*|g x|
  have hU (x) : 0 ≤ U x := mul_nonneg (Real.rpow_nonneg (hw x) _) (abs_nonneg _)
  have hV (x) : 0 ≤ V x := mul_nonneg (Real.rpow_nonneg (hw x) _) (abs_nonneg _)
  have hpq : (17/9:ℝ).HolderConjugate (17/8) := Real.holderConjugate_iff.2 ⟨by norm_num,by norm_num⟩
  have hu (x : Ω) : (U x)^(17/9:ℝ) = w x*|f x|^(17/9:ℝ) := by
    dsimp only [U]
    rw [Real.mul_rpow (Real.rpow_nonneg (hw x) _) (abs_nonneg _),← Real.rpow_mul (hw x),
      show (9/17:ℝ)*(17/9) = 1 by norm_num,Real.rpow_one]
  have hv (x : Ω) : (V x)^(17/8:ℝ) = w x*|g x|^(17/8:ℝ) := by
    dsimp only [V]
    rw [Real.mul_rpow (Real.rpow_nonneg (hw x) _) (abs_nonneg _),← Real.rpow_mul (hw x),
      show (8/17:ℝ)*(17/8) = 1 by norm_num,Real.rpow_one]
  have habs (x : Ω) : |w x*f x*g x| = U x*V x := by
    dsimp only [U,V]
    rw [abs_mul,abs_mul,abs_of_nonneg (hw x)]
    have he : (w x)^(9/17:ℝ)*(w x)^(8/17:ℝ) = w x := by
      rw [← Real.rpow_add' (hw x) (by norm_num),show (9/17:ℝ)+(8/17)=1 by norm_num,Real.rpow_one]
    calc
      _ = w x*(|f x| * |g x|) := by ring
      _ = _ := by linear_combination -(|f x| * |g x|)*he
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  simp only [habs]
  have h := Real.inner_le_Lp_mul_Lq_of_nonneg (s := Finset.univ) hpq
    (fun x _ => hU x) (fun x _ => hV x)
  simp only [hu,hv,show (1/(17/9):ℝ) = 9/17 by norm_num,
    show (1/(17/8):ℝ) = 8/17 by norm_num] at h
  exact h

theorem weighted_17_8_norm_bound {Ω : Type*} [Fintype Ω] (w g : Ω → ℝ) (C S : ℝ)
    (hw : ∀ x, 0 ≤ w x) (hC : 0 ≤ C) (_hS : 0 ≤ S)
    (h : (∑ x, w x*|g x|^(17/8:ℝ))^(16/17:ℝ) ≤ C^2*S) :
    (∑ x, w x*|g x|^(17/8:ℝ))^(8/17:ℝ) ≤ C*Real.sqrt S := by
  let E := ∑ x, w x*|g x|^(17/8:ℝ)
  have hE : 0 ≤ E := Finset.sum_nonneg fun x _ => mul_nonneg (hw x) (Real.rpow_nonneg (abs_nonneg _) _)
  change E^(8/17:ℝ) ≤ _
  have h := Real.sqrt_le_sqrt h
  change Real.sqrt (E^(16/17:ℝ)) ≤ Real.sqrt (C^2*S) at h
  rwa [Real.sqrt_eq_rpow,← Real.rpow_mul hE,show (16/17:ℝ)*(1/2)=8/17 by norm_num,
    Real.sqrt_mul (sq_nonneg C),Real.sqrt_sq hC] at h

theorem repeated_jump_normalized_joint {A B : Type*}
    (n : ℕ) (J K : Fin n → A → B → ℝ) (μ : Fin n → A → ℝ) (ν : Fin n → B → ℝ)
    (hμ : ∀ i a, 0 ≤ μ i a) (hν : ∀ i b, 0 ≤ ν i b) :
    repeatedJumpKernel n (fun i => normalizedJoint (μ i) (ν i) (J i))
      (fun i => normalizedJoint (μ i) (ν i) (K i)) =
      normalizedJoint (repeatedWeight n μ) (repeatedWeight n ν) (repeatedJumpKernel n J K) := by
  induction n with
  | zero =>
    funext a b
    change 0 = 0 / (Real.sqrt 1 * Real.sqrt 1)
    simp
  | succ n ih =>
    let μ₀ (i : Fin n) := μ i.castSucc
    let ν₀ (i : Fin n) := ν i.castSucc
    let J₀ (i : Fin n) := J i.castSucc
    let K₀ (i : Fin n) := K i.castSucc
    let k := Fin.last n
    funext a b
    change repeatedJumpKernel n (fun i => normalizedJoint (μ₀ i) (ν₀ i) (J₀ i))
      (fun i => normalizedJoint (μ₀ i) (ν₀ i) (K₀ i)) a.1 b.1 *
        normalizedJoint (μ k) (ν k) (J k) a.2 b.2 +
      repeatedMatrix n (fun i => normalizedJoint (μ₀ i) (ν₀ i) (J₀ i)) a.1 b.1 *
        normalizedJoint (μ k) (ν k) (K k) a.2 b.2 =
        (repeatedJumpKernel n J₀ K₀ a.1 b.1*J k a.2 b.2+
          repeatedMatrix n J₀ a.1 b.1*K k a.2 b.2)/
            (Real.sqrt (repeatedWeight n μ₀ a.1*μ k a.2) *
              Real.sqrt (repeatedWeight n ν₀ b.1*ν k b.2))
    rw [ih J₀ K₀ μ₀ ν₀ (fun i => hμ i.castSucc) (fun i => hν i.castSucc),
      repeated_normalized_joint n J₀ μ₀ ν₀ (fun i => hμ i.castSucc) (fun i => hν i.castSucc)]
    rw [Real.sqrt_mul (repeated_weight_nonneg n μ₀ (fun i => hμ i.castSucc) a.1),
      Real.sqrt_mul (repeated_weight_nonneg n ν₀ (fun i => hν i.castSucc) b.1)]
    simp only [normalizedJoint,div_eq_mul_inv,mul_inv]
    ring

theorem triple_product_jump_mixed_bound
    (n : ℕ) (J : Fin n → Fin 3 → Fin 3 → ℝ) (v : Fin n → Fin 3 → ℝ)
    (μ ν : Fin n → Fin 3 → ℝ) (κ τ : ℝ) (hκ : 0 ≤ κ) (hτ : 0 ≤ τ)
    (hv : ∀ i a, |v i a| ≤ τ)
    (hJ : ∀ i a b, 0 ≤ J i a b) (hdiag : ∀ i a, J i a a = 0)
    (hclose : ∀ i a b, a ≠ b → |J i a b-1/6| ≤ 1/200)
    (hrow : ∀ i a, ∑ b, J i a b = μ i a) (hcol : ∀ i b, ∑ a, J i a b = ν i b)
    (hmass : ∀ i, ∑ a, μ i a = 1)
    (hμ : ∀ i a, 1/4 ≤ μ i a) (hν : ∀ i b, 1/4 ≤ ν i b)
    (f g : RepeatedStates (Fin 3) n → ℝ) :
    let U := repeatedWeight n μ
    let V := repeatedWeight n ν
    |∑ a, ∑ b, repeatedJumpKernel n J (fun i => tripleJumpKernel (v i) κ) a b*f a*g b| ≤
      160*κ*τ*(∑ a, U a*|f a|^(17/9:ℝ))^(9/17:ℝ)*finiteMarginalL2 V g := by
  let U := repeatedWeight n μ
  let V := repeatedWeight n ν
  let K := fun i => tripleJumpKernel (v i) κ
  let T := fun i => normalizedJoint (μ i) (ν i) (J i)
  let K' := fun i => normalizedJoint (μ i) (ν i) (K i)
  let g' := weightTest V g
  let Ng := matrixAct (repeatedJumpKernel n T K') g'
  have hμ₀ (i a) : 0 ≤ μ i a := (by norm_num : (0:ℝ) ≤ 1/4).trans (hμ i a)
  have hν₀ (i a) : 0 ≤ ν i a := (by norm_num : (0:ℝ) ≤ 1/4).trans (hν i a)
  have hU : ∀ a, 0 ≤ U a := repeated_weight_nonneg n μ hμ₀
  have hV : ∀ a, 0 ≤ V a := repeated_weight_nonneg n ν hν₀
  have hUs (a) : 0 < U a := repeated_weight_pos n μ
    (fun i a => (by norm_num : (0:ℝ) < 1/4).trans_le (hμ i a)) a
  have hVs (a) : 0 < V a := repeated_weight_pos n ν
    (fun i a => (by norm_num : (0:ℝ) < 1/4).trans_le (hν i a)) a
  have h := triple_product_jump_hypercontractive n J v μ ν κ τ hκ hτ hv hJ hdiag hclose hrow hcol hmass hμ hν g'
  have hnorm : (∑ a, U a*|unweightTest U Ng a|^(17/8:ℝ))^(8/17:ℝ) ≤
      (160*κ*τ)*finiteMarginalL2 V g := by
    have hh := weighted_17_8_norm_bound U (unweightTest U Ng) (160*κ*τ) (vectorEnergy g') hU
      (by positivity) (vector_energy_nonneg _) h
    change _ ≤ (160*κ*τ)*vectorL2 g' at hh
    rwa [vector_weight_test V g hV] at hh
  have hPairEq :
      (∑ a, ∑ b, repeatedJumpKernel n J K a b*f a*g b) =
        ∑ a, U a*f a*unweightTest U Ng a := by
    have he : Ng = matrixAct (normalizedJoint U V (repeatedJumpKernel n J K)) (weightTest V g) := by
      unfold Ng
      rw [repeated_jump_normalized_joint n J K μ ν hμ₀ hν₀]
    have he' := weighted_joint_pairing U V (repeatedJumpKernel n J K) f g hU hV
      (fun a b hab => False.elim (hab.elim (hUs a).ne' (hVs b).ne'))
    rw [← he] at he'
    rw [← he']
    unfold vectorDot
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [weightTest,unweightTest]
    have hUa : 0 < Real.sqrt (U a) := Real.sqrt_pos.2 (hUs a)
    field_simp [hUa.ne']
    rw [Real.sq_sqrt (hU a)]
    ring
  rw [hPairEq]
  exact (weighted_jump_holder U f (unweightTest U Ng) hU).trans
    ((mul_le_mul_of_nonneg_left hnorm (Real.rpow_nonneg
      (Finset.sum_nonneg fun a _ => mul_nonneg (hU a) (Real.rpow_nonneg (abs_nonneg _) _)) _)).trans_eq (by ring))

end
end WindowMerge
