module

public import Joined.WindowMerge.JumpNoiseFactor
public import Joined.WindowMerge.ProductJumpKernel

@[expose] public section

open scoped BigOperators

namespace WindowMerge

noncomputable section

universe conditionalA conditionalB

def rescaledConditional {A : Type conditionalA} {B : Type conditionalB} (T : A → B → ℝ)
    (u : A → ℝ) (v : B → ℝ) (r : ℝ) (a : A) (b : B) : ℝ :=
  r*T a b+(1-r)*(u a*v b)

theorem rescaled_conditional_act {A B : Type*} [Fintype B]
    (T : A → B → ℝ) (u : A → ℝ) (v : B → ℝ) (r : ℝ) (g : B → ℝ) (a : A) :
    matrixAct (rescaledConditional T u v r) g a =
      r*matrixAct T g a+(1-r)*(u a*vectorDot g v) := by
  unfold matrixAct rescaledConditional vectorDot
  simp only [add_mul,Finset.sum_add_distrib,Finset.mul_sum]
  congr 1
  · exact Finset.sum_congr rfl fun _ _ => by ring
  · exact Finset.sum_congr rfl fun _ _ => by ring

/-- Rescaling the centered component of a normalized conditional
operator preserves its constant component. If the new centered
contraction factor is at most one, the full operator is a contraction. -/
theorem rescaled_conditional_contraction {A B : Type*} [Fintype A] [Fintype B]
    (T : A → B → ℝ) (u : A → ℝ) (v : B → ℝ)
    (r ρ : ℝ) (hr : 0 ≤ r) (_hρ : 0 ≤ ρ) (hrρ : r*ρ ≤ 1)
    (hu : vectorEnergy u = 1) (hv : vectorEnergy v = 1)
    (hT : matrixPreservesMean T u v)
    (hcent : ∀ f, vectorDot f v = 0 → vectorL2 (matrixAct T f) ≤ ρ*vectorL2 f) :
    matrixPreservesMean (rescaledConditional T u v r) u v ∧
      (∀ g, vectorL2 (matrixAct (rescaledConditional T u v r) g) ≤ vectorL2 g) ∧
      (∀ g, vectorDot g v = 0 →
        vectorL2 (matrixAct (rescaledConditional T u v r) g) ≤ r*ρ*vectorL2 g) := by
  let U := rescaledConditional T u v r
  have hdot (z : B → ℝ) : vectorDot z z = vectorEnergy z := by
    simp only [vectorDot,vectorEnergy,sq]
  have hd (s z : B → ℝ) (m : ℝ) :
      vectorDot (fun i => m*s i) z = m*vectorDot s z := by
    simp only [vectorDot,← Finset.mul_sum,mul_assoc]
  have hpres : matrixPreservesMean U u v := by
    constructor
    · funext a
      change matrixAct (rescaledConditional T u v r) v a = u a
      rw [rescaled_conditional_act,hT.1,hdot,hv]
      ring
    · intro g
      have he : (∑ a, (r*matrixAct T g a+(1-r)*(u a*vectorDot g v))*u a) =
          r*vectorDot (matrixAct T g) u+(1-r)*(vectorDot g v*vectorEnergy u) := by
        have hpoint (a : A) :
            (r*matrixAct T g a+(1-r)*(u a*vectorDot g v))*u a =
              r*(matrixAct T g a*u a)+((1-r)*vectorDot g v)*(u a)^2 := by ring
        simp_rw [hpoint]
        rw [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum]
        change r*vectorDot (matrixAct T g) u+((1-r)*vectorDot g v)*vectorEnergy u = _
        ring
      change (∑ a, matrixAct U g a*u a) = vectorDot g v
      simp only [U,rescaled_conditional_act]
      rw [he,hT.2,hu]
      ring
  have hcenter (g : B → ℝ) (hg : vectorDot g v = 0) :
      vectorL2 (matrixAct U g) ≤ r*ρ*vectorL2 g := by
    have hact (a : A) : matrixAct U g a = r*matrixAct T g a := by
      simp only [U,rescaled_conditional_act,hg,mul_zero,add_zero]
    simp only [vectorL2,vectorEnergy,hact,mul_pow,← Finset.mul_sum,Real.sqrt_mul (sq_nonneg r),
      Real.sqrt_sq hr]
    have hh := (mul_le_mul_of_nonneg_left (hcent g hg) hr).trans_eq (by ring :
      r*(ρ*vectorL2 g) = r*ρ*vectorL2 g)
    exact hh
  refine ⟨hpres,?_,hcenter⟩
  intro g
  let m := vectorDot g v
  let f (b : B) := g b-m*v b
  let c (a : A) := m*u a
  let e (b : B) := m*v b
  have hf : vectorDot f v = 0 := by
    have h : vectorDot f v = vectorDot g v-vectorDot e v := by
      simp only [f,e,vectorDot,sub_mul,Finset.sum_sub_distrib]
    rw [h,show e = (fun b => m*v b) from rfl,hd,hdot,hv,mul_one]
    exact sub_self m
  have hg : g = e+f := by funext b; simp [e,f]
  have heq : matrixAct U g = c+matrixAct U f := by
    conv_lhs => rw [hg]
    rw [matrix_act_add]
    congr 1
    have hact (a : A) : matrixAct U e a = m*matrixAct U v a := by
      simp only [matrixAct,e,Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => by ring
    funext a
    rw [hact,hpres.1]
  have hc_in : vectorEnergy e = m^2 := by
    simp only [e,vectorEnergy,mul_pow,← Finset.mul_sum]
    change m^2*vectorEnergy v = _
    rw [hv,mul_one]
  have hc_out : vectorEnergy c = m^2 := by
    simp only [c,vectorEnergy,mul_pow,← Finset.mul_sum]
    change m^2*vectorEnergy u = _
    rw [hu,mul_one]
  have h_in : vectorEnergy g = m^2+vectorEnergy f := by
    conv_lhs => rw [hg]
    rw [vector_energy_orthogonal_add e f, hc_in]
    have he : (∑ b, e b*f b) = m*vectorDot f v := by
      simp only [e,vectorDot,mul_assoc,← Finset.mul_sum,mul_comm (v _) (f _)]
    rw [he,hf,mul_zero]
  have h_out : vectorEnergy (matrixAct U g) = m^2+vectorEnergy (matrixAct U f) := by
    rw [heq,vector_energy_orthogonal_add c (matrixAct U f),hc_out]
    have he : (∑ a, c a*matrixAct U f a) = m*vectorDot (matrixAct U f) u := by
      simp only [c,vectorDot,mul_assoc,← Finset.mul_sum,mul_comm (u _) (matrixAct U f _)]
    rw [he,hpres.2,hf,mul_zero]
  have hb := (hcenter f hf).trans (mul_le_of_le_one_left (Real.sqrt_nonneg _) hrρ)
  apply Real.sqrt_le_sqrt
  rw [h_in,h_out]
  have he := (vector_energy_bound_iff _ _ 1 zero_le_one).1 (by simpa only [one_mul] using hb)
  simpa only [one_pow,one_mul] using add_le_add (le_refl (m^2)) he

end
end WindowMerge
