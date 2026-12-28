module

public import Joined.WindowMerge.NormalizedJoint
public import Joined.WindowMerge.PerturbedCorrelation
public import Joined.WindowMerge.ProductJumpKernel
public import Joined.WindowMerge.StartObservedLaw

@[expose] public section

open scoped BigOperators

namespace WindowMerge

noncomputable section

def tripleAtomDelta (a b x : Fin 3) : ℝ :=
  (if x = a then 1 else 0)-(if x = b then 1 else 0)

/-- The signed kernel from the two alternating exchanges of one triple. -/
def tripleJumpKernel (v : Fin 3 → ℝ) (κ : ℝ) (a b : Fin 3) : ℝ :=
  (∑ e : Equiv.Perm (Fin 3), κ*max (v (e tripleFirst)-v (e tripleSecond)) 0 *
    tripleAtomDelta (e tripleFirst) (e tripleSecond) a * tripleAtomDelta (e tripleSecond) (e tripleThird) b) /
    (Fintype.card (Equiv.Perm (Fin 3)) : ℝ)

private theorem triple_atom_delta_pairing (a b : Fin 3) (f : Fin 3 → ℝ) :
    (∑ x, tripleAtomDelta a b x*f x) = f a-f b := by
  simp only [tripleAtomDelta,sub_mul,Finset.sum_sub_distrib,ite_mul,one_mul,zero_mul,
    Finset.sum_ite_eq',Finset.mem_univ,ite_true]

theorem triple_jump_kernel_pairing (v f g : Fin 3 → ℝ) (κ : ℝ) :
    (∑ a, ∑ b, tripleJumpKernel v κ a b*f a*g b) =
      (∑ e : Equiv.Perm (Fin 3), κ*max (v (e tripleFirst)-v (e tripleSecond)) 0 *
        (f (e tripleFirst)-f (e tripleSecond))*(g (e tripleSecond)-g (e tripleThird))) /
        (Fintype.card (Equiv.Perm (Fin 3)) : ℝ) := by
  simp only [tripleJumpKernel,div_mul_eq_mul_div,← Finset.sum_div,Finset.sum_mul]
  congr 1
  rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin 3)))
    (t := (Finset.univ : Finset (Fin 3)))]
  simp_rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin 3)))
    (t := (Finset.univ : Finset (Equiv.Perm (Fin 3))))]
  refine Finset.sum_congr rfl fun e _ => ?_
  have h (a b : Fin 3) :
      κ*max (v (e tripleFirst)-v (e tripleSecond)) 0*tripleAtomDelta (e tripleFirst) (e tripleSecond) a*tripleAtomDelta (e tripleSecond) (e tripleThird) b*f a*g b =
        (κ*max (v (e tripleFirst)-v (e tripleSecond)) 0*(tripleAtomDelta (e tripleFirst) (e tripleSecond) a*f a))*
          (tripleAtomDelta (e tripleSecond) (e tripleThird) b*g b) := by ring
  simp only [h,← Finset.mul_sum,← Finset.sum_mul,triple_atom_delta_pairing]

theorem triple_jump_kernel_L2 (v f g μ ν : Fin 3 → ℝ) (κ τ : ℝ)
    (hκ : 0 ≤ κ) (hτ : 0 ≤ τ) (hv : ∀ i, |v i| ≤ τ)
    (hμ : ∀ i, 1/4 ≤ μ i) (hν : ∀ i, 1/4 ≤ ν i) :
    |∑ a, ∑ b, tripleJumpKernel v κ a b*f a*g b| ≤
      32*κ*τ*finiteMarginalL2 μ f*finiteMarginalL2 ν g := by
  rw [triple_jump_kernel_pairing]
  let F := finiteMarginalL2 μ f
  let G := finiteMarginalL2 ν g
  have hF : 0 ≤ F := Real.sqrt_nonneg _
  have hG : 0 ≤ G := Real.sqrt_nonneg _
  have hab (i j : Fin 3) : max (v i-v j) 0 ≤ 2*τ :=
    max_le (by linarith only [le_abs_self (v i),neg_le_abs (v j),hv i,hv j]) (by positivity)
  have hf (i j : Fin 3) : |f i-f j| ≤ 4*F := by
    have hi := finite_marginal_atom_bound μ f (fun i => (by norm_num : (0:ℝ) ≤ 1/4).trans (hμ i)) i (hμ i)
    have hj := finite_marginal_atom_bound μ f (fun i => (by norm_num : (0:ℝ) ≤ 1/4).trans (hμ i)) j (hμ j)
    have ht := abs_add_le (f i) (-f j)
    rw [← sub_eq_add_neg,abs_neg] at ht
    linarith only [hi,hj,ht]
  have hg (i j : Fin 3) : |g i-g j| ≤ 4*G := by
    have hi := finite_marginal_atom_bound ν g (fun i => (by norm_num : (0:ℝ) ≤ 1/4).trans (hν i)) i (hν i)
    have hj := finite_marginal_atom_bound ν g (fun i => (by norm_num : (0:ℝ) ≤ 1/4).trans (hν i)) j (hν j)
    have ht := abs_add_le (g i) (-g j)
    rw [← sub_eq_add_neg,abs_neg] at ht
    linarith only [hi,hj,ht]
  have hn : 0 < (Fintype.card (Equiv.Perm (Fin 3)) : ℝ) := by exact_mod_cast Fintype.card_pos
  rw [abs_div,abs_of_pos hn]
  apply (div_le_iff₀ hn).2
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have hterm (e : Equiv.Perm (Fin 3)) :
      |κ*max (v (e tripleFirst)-v (e tripleSecond)) 0*(f (e tripleFirst)-f (e tripleSecond))*(g (e tripleSecond)-g (e tripleThird))| ≤ 32*κ*τ*F*G := by
    simp only [abs_mul,abs_of_nonneg hκ,abs_of_nonneg (show 0 ≤ max (v (e tripleFirst)-v (e tripleSecond)) 0 from le_max_right _ _)]
    have h₁ := mul_le_mul_of_nonneg_left (hab (e tripleFirst) (e tripleSecond)) hκ
    have h₂ := mul_le_mul h₁ (hf (e tripleFirst) (e tripleSecond)) (abs_nonneg _) (by positivity : 0 ≤ κ*(2*τ))
    have h₃ := mul_le_mul h₂ (hg (e tripleSecond) (e tripleThird)) (abs_nonneg _) (by positivity : 0 ≤ κ*(2*τ)*(4*F))
    exact h₃.trans_eq (by ring)
  exact (Finset.sum_le_sum (fun e _ => hterm e)).trans_eq
    (by simp [nsmul_eq_mul,mul_comm,F,G])

theorem triple_jump_annihilates_mean (v μ ν : Fin 3 → ℝ) (κ : ℝ)
    (hμ : ∀ a, 0 < μ a) (hν : ∀ b, 0 < ν b) :
    matrixAnnihilatesMean (normalizedJoint μ ν (tripleJumpKernel v κ))
      (fun a => Real.sqrt (μ a)) (fun b => Real.sqrt (ν b)) := by
  have hrow (a : Fin 3) : (∑ b, tripleJumpKernel v κ a b) = 0 := by
    simpa only [mul_one,mul_ite,Finset.sum_ite_eq',Finset.mem_univ,ite_true,mul_zero,
      Finset.sum_const_zero,sub_self,zero_mul,zero_div,Finset.sum_ite_irrel] using
      triple_jump_kernel_pairing v (fun x => if x = a then 1 else 0) (fun _ => 1) κ
  have hcol (b : Fin 3) : (∑ a, tripleJumpKernel v κ a b) = 0 := by
    simpa only [mul_one,mul_ite,Finset.sum_ite_eq',Finset.mem_univ,ite_true,mul_zero,
      Finset.sum_const_zero,sub_self,zero_mul,zero_div] using
      triple_jump_kernel_pairing v (fun _ => 1) (fun y => if y = b then 1 else 0) κ
  constructor
  · funext a
    have h (b : Fin 3) : normalizedJoint μ ν (tripleJumpKernel v κ) a b*(Real.sqrt (ν b)) =
        tripleJumpKernel v κ a b*(Real.sqrt (μ a))⁻¹ := by
      unfold normalizedJoint
      field_simp [(Real.sqrt_pos.2 (hμ a)).ne',(Real.sqrt_pos.2 (hν b)).ne']
    simp only [matrixAct,h,← Finset.sum_mul,hrow,zero_mul,Pi.zero_apply]
  · intro g
    rw [normalized_joint_pairing]
    have hx (a : Fin 3) : unweightTest μ (fun a => Real.sqrt (μ a)) a = 1 :=
      div_self (Real.sqrt_pos.2 (hμ a)).ne'
    simp only [hx,mul_one]
    rw [Finset.sum_comm]
    simp only [← Finset.sum_mul,hcol,zero_mul,Finset.sum_const_zero]

end
end WindowMerge
