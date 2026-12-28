module

public import Joined.WindowMerge.NormalizedNoise

@[expose] public section

open scoped BigOperators

namespace WindowMerge

noncomputable section

private theorem matrix_column_mean {A B : Type*} [Fintype A] [Fintype B]
    (T : A → B → ℝ) (u : A → ℝ) (v : B → ℝ)
    (h : ∀ f, vectorDot (matrixAct T f) u = vectorDot f v) (b : B) :
    (∑ a, T a b*u a) = v b := by
  classical
  have he := h (fun j => if j=b then 1 else 0)
  simpa only [vectorDot,matrixAct,mul_ite,ite_mul,mul_one,one_mul,mul_zero,zero_mul,
    Finset.sum_ite_eq',Finset.mem_univ,ite_true] using he

private theorem matrix_column_centered {A B : Type*} [Fintype A] [Fintype B]
    (K : A → B → ℝ) (u : A → ℝ)
    (h : ∀ f, vectorDot (matrixAct K f) u = 0) (b : B) :
    (∑ a, K a b*u a) = 0 := by
  apply matrix_column_mean K u (fun _ => 0)
  intro f
  rw [h]
  simp only [vectorDot,mul_zero,Finset.sum_const_zero]

private theorem normalized_noise_comp_apply {A B : Type*} [Fintype A] [DecidableEq A]
    (w : A → ℝ) (T : A → B → ℝ) (a : A) (b : B) :
    matrixCompose (normalizedFiniteNoise w) T a b =
      (4/5)*T a b+(1/5)*(Real.sqrt (w a)*(∑ i, T i b*Real.sqrt (w i))) := by
  unfold matrixCompose normalizedFiniteNoise
  simp only [add_mul,ite_mul,zero_mul,Finset.sum_add_distrib,Finset.sum_ite_eq,
    Finset.mem_univ,ite_true,Finset.mul_sum]
  congr 1
  exact Finset.sum_congr rfl fun _ _ => by ring

/-- On normalized conditional operators, removing the noise factor
only rescales the centered component. On a centered jump operator,
it rescales the whole operator. -/
theorem normalized_noise_factor_ops {A B : Type*} [Fintype A] [Fintype B] [DecidableEq A]
    (w : A → ℝ) (v : B → ℝ) (T K : A → B → ℝ)
    (hW : ∀ a, 0 ≤ w a) (hM : ∑ a, w a = 1)
    (hT : matrixPreservesMean T (fun a => Real.sqrt (w a)) v)
    (hK : matrixAnnihilatesMean K (fun a => Real.sqrt (w a)) v) :
    matrixCompose (normalizedFiniteNoise w)
      (rescaledConditional T (fun a => Real.sqrt (w a)) v (5/4)) = T ∧
    matrixCompose (normalizedFiniteNoise w) (fun a b => (5/4)*K a b) = K := by
  let u (a : A) := Real.sqrt (w a)
  have hs : ∑ a, (u a)^2 = 1 := by simp only [u,Real.sq_sqrt (hW _),hM]
  have hcol (b : B) : ∑ a, T a b*u a = v b := matrix_column_mean T u v hT.2 b
  have hk0 (b : B) : ∑ a, K a b*u a = 0 := matrix_column_centered K u hK.2 b
  constructor
  · funext a b
    rw [normalized_noise_comp_apply]
    have he : (∑ i, rescaledConditional T u v (5/4) i b*u i) = v b := by
      have h (i : A) : rescaledConditional T u v (5/4) i b*u i =
          (5/4)*(T i b*u i)+(1-5/4)*v b*(u i)^2 := by
        unfold rescaledConditional
        ring
      simp only [h,Finset.sum_add_distrib,← Finset.mul_sum,hcol,hs,mul_one]
      ring
    change (4/5)*rescaledConditional T u v (5/4) a b+
      (1/5)*(u a*(∑ i, rescaledConditional T u v (5/4) i b*u i)) = T a b
    rw [he]
    unfold rescaledConditional
    ring
  · funext a b
    rw [normalized_noise_comp_apply]
    change (4/5)*((5/4)*K a b)+(1/5)*(u a*(∑ i, (5/4)*K i b*u i)) = K a b
    simp only [mul_assoc,← Finset.mul_sum,hk0,mul_zero,add_zero]
    ring

end
end WindowMerge
