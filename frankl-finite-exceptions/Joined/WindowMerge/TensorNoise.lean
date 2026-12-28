module

public import Joined.WindowMerge.StartProductPairing
public import Joined.WindowMerge.ThreeAtoms

@[expose] public section

open scoped BigOperators

namespace WindowMerge

noncomputable section

def finiteNoise {A : Type*} [DecidableEq A] (w : A → ℝ) (a b : A) : ℝ :=
  (if a=b then 4/5 else 0)+(1/5)*w b

theorem finite_noise_apply {A : Type*} [Fintype A] [DecidableEq A]
    (w f : A → ℝ) (a : A) :
    matrixAct (finiteNoise w) f a = weightedMean w f+(4/5)*(f a-weightedMean w f) := by
  unfold matrixAct finiteNoise weightedMean
  simp only [add_mul,Finset.sum_add_distrib,ite_mul,zero_mul,
    Finset.sum_ite_eq,Finset.mem_univ,ite_true]
  have he : (∑ x, (1/5:ℝ)*w x*f x) = (1/5)*(∑ x, w x*f x) := by
    simp only [mul_assoc,← Finset.mul_sum]
  rw [he]
  ring

set_option backward.isDefEq.respectTransparency false in
/-- The single-site estimate tensorizes over any finite number of
independent coordinates. The weights may vary with the coordinate. -/
theorem repeated_noise_hypercontractive {A : Type*} [Fintype A] [DecidableEq A]
    (n : ℕ) (w : Fin n → A → ℝ) (hw : ∀ i a, 1/4 ≤ w i a) (hm : ∀ i, ∑ a, w i a = 1)
    (f : RepeatedStates A n → ℝ) :
    (∑ a, repeatedWeight n w a*|matrixAct (repeatedMatrix n (fun i => finiteNoise (w i))) f a|^(17/8:ℝ))^(16/17:ℝ)
      ≤ ∑ a, repeatedWeight n w a*(f a)^2 := by
  induction n with
  | zero =>
    letI : Unique (RepeatedStates A 0) := inferInstanceAs (Unique (ULift Unit))
    simp only [repeated_weight_zero,repeated_matrix_zero,matrixAct,one_mul,Fintype.sum_unique,
      ← Real.rpow_mul (abs_nonneg _)]
    norm_num
  | succ n ih =>
    let u (i : Fin n) := w i.castSucc
    let v := w (Fin.last n)
    let T := repeatedMatrix n (fun i => finiteNoise (u i))
    let S := finiteNoise v
    have hu (a : RepeatedStates A n) : 0 ≤ repeatedWeight n u a :=
      repeated_weight_nonneg n u (fun i a => by linarith only [hw i.castSucc a]) a
    have hv (a : A) : 0 ≤ v a := by exact (by norm_num : (0:ℝ) ≤ 1/4).trans (hw (Fin.last n) a)
    have hT (g : RepeatedStates A n → ℝ) :
        (weightedMean (repeatedWeight n u) (fun a => |matrixAct T g a|^(17/8:ℝ)))^(16/17:ℝ) ≤
          weightedMean (repeatedWeight n u) (fun a => (g a)^2) :=
      ih u (fun i a => hw i.castSucc a) (fun i => hm i.castSucc) g
    have hS (g : A → ℝ) :
        (weightedMean v (fun a => |matrixAct S g a|^(17/8:ℝ)))^(16/17:ℝ) ≤
          weightedMean v (fun a => (g a)^2) := by
      simp only [S,finite_noise_apply]
      exact three_atom_estimate v g (hw (Fin.last n)) (hm (Fin.last n))
    letI : Fintype (RepeatedStates A n × A) :=
      @instFintypeProd (RepeatedStates A n) A (repeatedStatesFintype n) _
    have h := tensor_estimate (repeatedWeight n u) v (matrixAct T) (matrixAct S)
      hu hv hT hS (fun a b => f (a,b))
    change (∑ a : RepeatedStates A n × A, repeatedWeight n u a.1*v a.2*
        |matrixAct (matrixTensor T S) f a|^(17/8:ℝ))^(16/17:ℝ) ≤
      ∑ a : RepeatedStates A n × A, repeatedWeight n u a.1*v a.2*(f a)^2
    rw [Fintype.sum_prod_type (f := fun a : RepeatedStates A n × A =>
      repeatedWeight n u a.1*v a.2*|matrixAct (matrixTensor T S) f a|^(17/8:ℝ)),
      Finset.sum_comm,Fintype.sum_prod_type]
    have ht (a : RepeatedStates A n) (b : A) :
        matrixAct (matrixTensor T S) f (a,b) =
          matrixAct T (fun k => matrixAct S (fun c => f (k,c)) b) a :=
      matrix_tensor_apply T S f a b
    simp only [ht]
    have hleft (b : A) :
        (∑ a, repeatedWeight n u a*v b*|matrixAct T (fun k => matrixAct S (fun c => f (k,c)) b) a|^(17/8:ℝ)) =
          v b*weightedMean (repeatedWeight n u)
            (fun a => |matrixAct T (fun k => matrixAct S (fun c => f (k,c)) b) a|^(17/8:ℝ)) := by
      simp only [weightedMean,Finset.mul_sum]
      refine Finset.sum_congr rfl fun _ _ => ?_
      ring
    simp only [hleft]
    simpa only [weightedMean,Finset.mul_sum,mul_assoc] using h

end
end WindowMerge
