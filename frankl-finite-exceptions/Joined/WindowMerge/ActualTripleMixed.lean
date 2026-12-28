module

public import Joined.WindowMerge.ActualTripleJump
public import Joined.WindowMerge.GeneralTripleKernelPower

@[expose] public section

open scoped BigOperators

namespace WindowMerge

noncomputable section

/-- The conditional mixed jump estimate with the actual orientation
law and two indicator-valued child tests. -/
theorem actual_triple_indicator_jump
    (n : ℕ) (v : Fin n → Fin 3 → ℝ) (κ τ s t : ℝ) (hκ : 0 ≤ κ) (hτ : 0 ≤ τ)
    (hv : ∀ i a, |v i a| ≤ τ) (hclip : κ*(|s|+|t|)*(2*τ) ≤ 3/100)
    (f g : RepeatedStates (Fin 3) n → Bool) :
    let J := fun i => tripleOrientationJoint (v i) κ s t
    let μ := fun i a => ∑ b, J i a b
    let ν := fun i b => ∑ a, J i a b
    let U := repeatedWeight n μ
    let V := repeatedWeight n ν
    let A := ∑ a, if f a then U a else 0
    let B := ∑ b, if g b then V b else 0
    |∑ a, ∑ b, repeatedJumpKernel n J (fun i => tripleJumpKernel (v i) κ) a b*
        (if f a then 1 else 0)*(if g b then 1 else 0)| ≤
      160*κ*τ*(2*A*(1-A))^(9/17:ℝ)*Real.sqrt (2*B*(1-B)) := by
  obtain ⟨hn,hdiag,hc,hm,hμ,hν⟩ := actual_triple_orientation_geometry n v κ τ s t hκ hv hclip
  let J := fun i => tripleOrientationJoint (v i) κ s t
  exact triple_indicator_mixed_jump n J v (fun i a => ∑ b, J i a b) (fun i b => ∑ a, J i a b)
    κ τ hκ hτ hv hn hdiag hc (fun _ _ => rfl) (fun _ _ => rfl) hm hμ hν f g

/-- The second asymmetric power bound for the actual conditional jump. -/
theorem actual_triple_indicator_jump_transpose
    (n : ℕ) (v : Fin n → Fin 3 → ℝ) (κ τ s t : ℝ) (hκ : 0 ≤ κ) (hτ : 0 ≤ τ)
    (hv : ∀ i a, |v i a| ≤ τ) (hclip : κ*(|s|+|t|)*(2*τ) ≤ 3/100)
    (f g : RepeatedStates (Fin 3) n → Bool) :
    let J := fun i => tripleOrientationJoint (v i) κ s t
    let μ := fun i a => ∑ b, J i a b
    let ν := fun i b => ∑ a, J i a b
    let U := repeatedWeight n μ
    let V := repeatedWeight n ν
    let A := ∑ a, if f a then U a else 0
    let B := ∑ b, if g b then V b else 0
    |∑ a, ∑ b, repeatedJumpKernel n J (fun i => tripleJumpKernel (v i) κ) a b*
        (if f a then 1 else 0)*(if g b then 1 else 0)| ≤
      160*κ*τ*(2*B*(1-B))^(9/17:ℝ)*Real.sqrt (2*A*(1-A)) := by
  obtain ⟨hn,hdiag,hc,hm,hμ,hν⟩ := actual_triple_orientation_geometry n v κ τ s t hκ hv hclip
  let J := fun i => tripleOrientationJoint (v i) κ s t
  let K := fun i => tripleJumpKernel (v i) κ
  let μ (i : Fin n) (a : Fin 3) := ∑ b, J i a b
  let ν (i : Fin n) (b : Fin 3) := ∑ a, J i a b
  let JT (i : Fin n) (b a : Fin 3) := J i a b
  let KT (i : Fin n) (b a : Fin 3) := K i a b
  have hT (i : Fin n) : ∑ a, ∑ b, JT i a b = 1 := by
    rw [Finset.sum_comm]
    exact hm i
  have hKT (i : Fin n) (F G : Fin 3 → ℝ) :
      |∑ a, ∑ b, KT i a b*F a*G b| ≤ 32*κ*τ*finiteMarginalL2 (ν i) F*finiteMarginalL2 (μ i) G := by
    have hh := triple_jump_kernel_L2 (v i) G F (μ i) (ν i) κ τ hκ hτ (hv i) (hμ i) (hν i)
    rw [Finset.sum_comm]
    have h : (∑ a, ∑ b, KT i b a*F b*G a) =
        ∑ a, ∑ b, tripleJumpKernel (v i) κ a b*G a*F b := by
      exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by dsimp [KT,K]; ring
    rw [h]
    exact hh.trans_eq (by ring)
  have h := triple_indicator_general_mixed_jump n JT KT ν μ (32*κ*τ) (by positivity)
    (fun i a b => hn i b a) hdiag (fun i a b hab => hc i b a hab.symm)
    (fun _ _ => rfl) (fun _ _ => rfl) hT hν hμ
    (fun i => triple_jump_zero_columns (v i) κ) (fun i => triple_jump_zero_rows (v i) κ) hKT g f
  have he : (∑ a, ∑ b, repeatedJumpKernel n J K a b*(if f a then 1 else 0)*(if g b then 1 else 0)) =
      ∑ b, ∑ a, repeatedJumpKernel n JT KT b a*(if g b then 1 else 0)*(if f a then 1 else 0) := by
    conv_rhs => rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by
      rw [repeated_jump_transpose n J K]
      ring
  dsimp only at h ⊢
  change |∑ a, ∑ b, repeatedJumpKernel n J K a b*(if f a then 1 else 0)*(if g b then 1 else 0)| ≤ _
  rw [he]
  exact h.trans_eq (by ring)

/-- The three conditional bounds of the mixed part of §13.3 follow
from the two adjoint hypercontractive inequalities. -/
theorem actual_triple_indicator_jump_three_bounds
    (n : ℕ) (v : Fin n → Fin 3 → ℝ) (κ τ s t : ℝ) (hκ : 0 ≤ κ) (hτ : 0 ≤ τ)
    (hv : ∀ i a, |v i a| ≤ τ) (hclip : κ*(|s|+|t|)*(2*τ) ≤ 3/100)
    (f g : RepeatedStates (Fin 3) n → Bool) :
    let J := fun i => tripleOrientationJoint (v i) κ s t
    let μ := fun i a => ∑ b, J i a b
    let ν := fun i b => ∑ a, J i a b
    let U := repeatedWeight n μ
    let V := repeatedWeight n ν
    let A := ∑ a, if f a then U a else 0
    let B := ∑ b, if g b then V b else 0
    let a := A*(1-A)
    let b := B*(1-B)
    let D := |∑ a, ∑ b, repeatedJumpKernel n J (fun i => tripleJumpKernel (v i) κ) a b*
        (if f a then 1 else 0)*(if g b then 1 else 0)|
    D ≤ 320*κ*τ*min (Real.sqrt (a*b)) (min (a^(9/17:ℝ)*b^(8/17:ℝ)) (a^(8/17:ℝ)*b^(9/17:ℝ))) := by
  let J := fun i => tripleOrientationJoint (v i) κ s t
  let μ (i : Fin n) (a : Fin 3) := ∑ b, J i a b
  let ν (i : Fin n) (b : Fin 3) := ∑ a, J i a b
  let U := repeatedWeight n μ
  let V := repeatedWeight n ν
  let A := ∑ a, if f a then U a else 0
  let B := ∑ b, if g b then V b else 0
  let a := A*(1-A)
  let b := B*(1-B)
  let D := |∑ a, ∑ b, repeatedJumpKernel n J (fun i => tripleJumpKernel (v i) κ) a b*
        (if f a then 1 else 0)*(if g b then 1 else 0)|
  obtain ⟨_,_,_,hm,hμ,hν⟩ := actual_triple_orientation_geometry n v κ τ s t hκ hv hclip
  have hνm (i : Fin n) : ∑ b, ν i b = 1 := by
    unfold ν
    rw [Finset.sum_comm]
    exact hm i
  have hU := repeated_weight_nonneg n μ (fun i a => (by norm_num : (0:ℝ) ≤ 1/4).trans (hμ i a))
  have hV := repeated_weight_nonneg n ν (fun i a => (by norm_num : (0:ℝ) ≤ 1/4).trans (hν i a))
  have hUm := repeated_weight_mass n μ hm
  have hVm := repeated_weight_mass n ν hνm
  have hA : 0 ≤ A ∧ A ≤ 1 := by
    exact ⟨Finset.sum_nonneg (fun a _ => by split <;> first | exact hU a | exact le_rfl),
      (Finset.sum_le_sum (g := U) fun a _ => by split <;> first | exact hU a | exact le_rfl).trans_eq hUm⟩
  have hB : 0 ≤ B ∧ B ≤ 1 := by
    exact ⟨Finset.sum_nonneg (fun b _ => by split <;> first | exact hV b | exact le_rfl),
      (Finset.sum_le_sum (g := V) fun b _ => by split <;> first | exact hV b | exact le_rfl).trans_eq hVm⟩
  have ha : 0 ≤ a := mul_nonneg hA.1 (sub_nonneg.mpr hA.2)
  have hb : 0 ≤ b := mul_nonneg hB.1 (sub_nonneg.mpr hB.2)
  have ha₁ : 2*a ≤ 1 := by dsimp only [a]; nlinarith only [sq_nonneg (A-1/2)]
  have hb₁ : 2*b ≤ 1 := by dsimp only [b]; nlinarith only [sq_nonneg (B-1/2)]
  have ha₀ : 0 ≤ 2*a := by positivity
  have hb₀ : 0 ≤ 2*b := by positivity
  have hL : D ≤ 160*κ*τ*(2*a)^(9/17:ℝ)*Real.sqrt (2*b) := by
    have h := actual_triple_indicator_jump n v κ τ s t hκ hτ hv hclip f g
    dsimp only at h
    simpa only [D,a,b,mul_assoc] using h
  have hR : D ≤ 160*κ*τ*(2*b)^(9/17:ℝ)*Real.sqrt (2*a) := by
    have h := actual_triple_indicator_jump_transpose n v κ τ s t hκ hτ hv hclip f g
    dsimp only at h
    simpa only [D,a,b,mul_assoc] using h
  have hS (x : ℝ) (hx : 0 ≤ x) (hx₁ : x ≤ 1) (q : ℝ) (hq₀ : 0 ≤ q) (hq : q ≤ (1/2:ℝ)) :
      Real.sqrt x ≤ x^q := by
    rw [Real.sqrt_eq_rpow]
    exact Real.rpow_le_rpow_of_exponent_ge' hx hx₁ hq₀ hq
  have hC : 0 ≤ 160*κ*τ := by positivity
  have h₂ (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
      (2*a)^(9/17:ℝ)*(2*b)^(8/17:ℝ) = 2*(a^(9/17:ℝ)*b^(8/17:ℝ)) := by
    rw [Real.mul_rpow (by norm_num : 0 ≤ (2:ℝ)) ha,Real.mul_rpow (by norm_num : 0 ≤ (2:ℝ)) hb]
    have he : (2:ℝ)^(9/17:ℝ)*(2:ℝ)^(8/17:ℝ) = 2 := by
      rw [← Real.rpow_add (by norm_num : 0 < (2:ℝ)),show (9/17:ℝ)+(8/17)=1 by norm_num,Real.rpow_one]
    linear_combination (a^(9/17:ℝ)*b^(8/17:ℝ))*he
  have hA₂ : (2*a)^(9/17:ℝ) ≤ Real.sqrt (2*a) := by
    rw [Real.sqrt_eq_rpow]
    exact Real.rpow_le_rpow_of_exponent_ge' ha₀ ha₁ (by norm_num) (by norm_num)
  change D ≤ 320*κ*τ*min (Real.sqrt (a*b)) (min (a^(9/17:ℝ)*b^(8/17:ℝ)) (a^(8/17:ℝ)*b^(9/17:ℝ)))
  rw [mul_min_of_nonneg _ _ (by positivity : 0 ≤ (320:ℝ)*κ*τ),mul_min_of_nonneg _ _ (by positivity : 0 ≤ (320:ℝ)*κ*τ)]
  refine le_min ?_ (le_min ?_ ?_)
  · refine (hL.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hA₂ hC) (Real.sqrt_nonneg _))).trans_eq ?_
    rw [Real.sqrt_mul (by norm_num : 0 ≤ (2:ℝ)),Real.sqrt_mul (by norm_num : 0 ≤ (2:ℝ))]
    rw [Real.sqrt_mul ha]
    have he : (Real.sqrt 2)^2 = 2 := Real.sq_sqrt (by norm_num)
    linear_combination (160*κ*τ*Real.sqrt a*Real.sqrt b)*he
  · refine (hL.trans (mul_le_mul_of_nonneg_left (hS (2*b) hb₀ hb₁ (8/17) (by norm_num) (by norm_num)) (by positivity))).trans_eq ?_
    rw [mul_assoc (160*κ*τ),h₂ a b ha hb]
    ring
  · refine (hR.trans (mul_le_mul_of_nonneg_left (hS (2*a) ha₀ ha₁ (8/17) (by norm_num) (by norm_num)) (by positivity))).trans_eq ?_
    rw [mul_assoc (160*κ*τ),h₂ b a hb ha]
    ring

end
end WindowMerge
