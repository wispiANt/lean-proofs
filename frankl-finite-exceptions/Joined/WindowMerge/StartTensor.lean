module

public import Joined.WindowMerge.FiniteMatrixProduct

@[expose] public section

open scoped BigOperators

namespace WindowMerge

noncomputable section

def vectorDot {A : Type*} [Fintype A] (f g : A → ℝ) : ℝ :=
  ∑ a, f a*g a

def matrixPreservesMean {C D : Type*} [Fintype C] [Fintype D]
    (U : C → D → ℝ) (u : C → ℝ) (v : D → ℝ) : Prop :=
  matrixAct U v = u ∧ ∀ x, vectorDot (matrixAct U x) u = vectorDot x v

def liftMean {B D : Type*} (f : B → ℝ) (v : D → ℝ) : B × D → ℝ :=
  fun x => f x.1*v x.2

theorem lift_mean_energy {B D : Type*} [Fintype B] [Fintype D]
    (g : B → ℝ) (v : D → ℝ) (hv : vectorEnergy v = 1) :
    vectorEnergy (liftMean g v) = vectorEnergy g := by
  rw [vector_energy_prod]
  refine Finset.sum_congr rfl fun b _ => ?_
  simp only [vectorEnergy,liftMean,mul_pow,← Finset.mul_sum]
  change g b^2*vectorEnergy v = g b^2
  rw [hv,mul_one]

theorem matrix_act_add {A B : Type*} [Fintype B]
    (T : A → B → ℝ) (f g : B → ℝ) :
    matrixAct T (f+g) = matrixAct T f+matrixAct T g := by
  funext a
  simp [matrixAct,mul_add,Finset.sum_add_distrib]

theorem matrix_act_sub_left {A B : Type*} [Fintype B]
    (T S : A → B → ℝ) (f : B → ℝ) :
    matrixAct (T-S) f = matrixAct T f-matrixAct S f := by
  funext a
  simp [matrixAct,sub_mul,Finset.sum_sub_distrib]

theorem matrix_lift_mean {A B C D : Type*} [Fintype B] [Fintype D]
    (T : A → B → ℝ) (U : C → D → ℝ) (g : B → ℝ) (u : C → ℝ) (v : D → ℝ)
    (h : matrixAct U v = u) :
    matrixAct (matrixTensor T U) (liftMean g v) = liftMean (matrixAct T g) u := by
  funext ⟨a,c⟩
  rw [matrix_tensor_apply]
  have he (b : B) : matrixAct U (fun d => liftMean g v (b,d)) c = g b*u c := by
    rw [← h]
    simp only [matrixAct,liftMean,Finset.mul_sum]
    exact Finset.sum_congr rfl fun d _ => by ring
  simp_rw [he]
  simp only [matrixAct,liftMean,Finset.sum_mul,mul_assoc]

theorem matrix_centered_slices {A B C D : Type*} [Fintype B] [Fintype C] [Fintype D]
    (T : A → B → ℝ) (U : C → D → ℝ) (f : B × D → ℝ) (u : C → ℝ) (v : D → ℝ)
    (hU : matrixPreservesMean U u v)
    (hf : ∀ b, vectorDot (fun d => f (b,d)) v = 0) (a : A) :
    vectorDot (fun c => matrixAct (matrixTensor T U) f (a,c)) u = 0 := by
  let g (b : B) (c : C) := matrixAct U (fun d => f (b,d)) c
  simp only [vectorDot,matrix_tensor_apply]
  change (∑ c, (∑ b, T a b*g b c)*u c) = 0
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm]
  calc
    _ = ∑ b, T a b*vectorDot (matrixAct U (fun d => f (b,d))) u := by
      refine Finset.sum_congr rfl fun b _ => ?_
      simp only [g,vectorDot,Finset.mul_sum,mul_assoc]
    _ = 0 := by simp only [hU.2,hf,mul_zero,Finset.sum_const_zero]

theorem matrix_tensor_sub_act {A B C D : Type*} [Fintype B] [Fintype D]
    (T S : A → B → ℝ) (U V : C → D → ℝ) (f : B × D → ℝ) :
    matrixAct (matrixTensor T U - matrixTensor S V) f =
      matrixAct (matrixTensor (T-S) U) f + matrixAct (matrixTensor S (U-V)) f := by
  funext ⟨a,c⟩
  simp only [matrixAct,matrixTensor,Pi.sub_apply,Pi.add_apply,← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ => by ring

set_option maxHeartbeats 500000 in
/-- A perturbation of size E in the final coordinate adds at most E to
the centered block after contraction by rho. The constant block carries
only the previous difference. -/
theorem matrix_tensor_perturbation {A B C D : Type*}
    [Fintype A] [Fintype B] [Fintype C] [Fintype D]
    (T S : A → B → ℝ) (U V : C → D → ℝ) (u : C → ℝ) (v : D → ℝ)
    (P E rho : ℝ) (hP : 0 ≤ P) (hE : 0 ≤ E) (hrho : 0 ≤ rho)
    (hu : vectorEnergy u = 1) (hv : vectorEnergy v = 1)
    (hU : matrixPreservesMean U u v) (hV : matrixPreservesMean V u v)
    (hTdiff : ∀ f, vectorL2 (matrixAct (T-S) f) ≤ P*vectorL2 f)
    (hS : ∀ f, vectorL2 (matrixAct S f) ≤ vectorL2 f)
    (hUcent : ∀ f, vectorDot f v = 0 → vectorL2 (matrixAct U f) ≤ rho*vectorL2 f)
    (hUdiff : ∀ f, vectorL2 (matrixAct (U-V) f) ≤ E*vectorL2 f)
    (f : B × D → ℝ) :
    vectorL2 (matrixAct (matrixTensor T U-matrixTensor S V) f) ≤
      max P (P*rho+E)*vectorL2 f := by
  let m (b : B) := vectorDot (fun d => f (b,d)) v
  let F := liftMean m v
  let G := f-F
  let W := matrixTensor T U-matrixTensor S V
  let C₀ := liftMean (matrixAct (T-S) m) u
  let C₁ := matrixAct W G
  let q := max P (P*rho+E)
  have hq : 0 ≤ q := hP.trans (le_max_left _ _)
  have hsplit : f = F+G := by dsimp only [G]; abel
  have hG (b : B) : vectorDot (fun d => G (b,d)) v = 0 := by
    simp only [G,F,liftMean,vectorDot,Pi.sub_apply,sub_mul,Finset.sum_sub_distrib]
    have ht : (∑ d, m b*v d*v d) = m b := by
      simp only [mul_assoc,← Finset.mul_sum,← sq]
      change m b*vectorEnergy v = m b
      rw [hv,mul_one]
    rw [ht]
    change m b-m b = 0
    exact sub_self _
  have hinput : vectorEnergy f = vectorEnergy F+vectorEnergy G := by
    conv_lhs => rw [hsplit]
    apply vector_energy_orthogonal_add
    rw [Fintype.sum_prod_type]
    simp only [F,liftMean,mul_assoc,← Finset.mul_sum]
    have hh (b : B) : (∑ d, v d*G (b,d)) = 0 := by
      simpa only [vectorDot,mul_comm] using hG b
    simp only [hh,mul_zero,Finset.sum_const_zero]
  have hconst : matrixAct W F = C₀ := by
    rw [matrix_act_sub_left,matrix_lift_mean T U m u v hU.1,matrix_lift_mean S V m u v hV.1]
    change _ = liftMean (matrixAct (T-S) m) u
    rw [matrix_act_sub_left]
    funext x
    simp only [liftMean,Pi.sub_apply,sub_mul]
  have hsplitout : matrixAct W f = C₀+C₁ := by
    rw [hsplit,matrix_act_add,hconst]
  have hC₁ (a : A) : vectorDot (fun c => C₁ (a,c)) u = 0 := by
    simp only [C₁,W,matrix_act_sub_left,Pi.sub_apply,vectorDot,sub_mul,Finset.sum_sub_distrib]
    change vectorDot (fun c => matrixAct (matrixTensor T U) G (a,c)) u -
      vectorDot (fun c => matrixAct (matrixTensor S V) G (a,c)) u = 0
    rw [matrix_centered_slices T U G u v hU hG a,matrix_centered_slices S V G u v hV hG a,sub_zero]
  have houtput : vectorEnergy (matrixAct W f) = vectorEnergy C₀+vectorEnergy C₁ := by
    rw [hsplitout]
    apply vector_energy_orthogonal_add
    rw [Fintype.sum_prod_type]
    simp only [C₀,liftMean,mul_assoc,← Finset.mul_sum]
    have hh (a : A) : (∑ c, u c*C₁ (a,c)) = 0 := by
      simpa only [vectorDot,mul_comm] using hC₁ a
    simp only [hh,mul_zero,Finset.sum_const_zero]
  have hbound₀ : vectorL2 C₀ ≤ q*vectorL2 F := by
    simpa only [vectorL2,C₀,F,lift_mean_energy _ _ hu,lift_mean_energy _ _ hv] using
      (hTdiff m).trans (mul_le_mul_of_nonneg_right (le_max_left P (P*rho+E))
        (Real.sqrt_nonneg (vectorEnergy m)))
  have hbound₁ : vectorL2 C₁ ≤ q*vectorL2 G := by
    have h1 := matrix_tensor_bound (T-S) U G P rho hP hrho hTdiff
      (fun b => hUcent _ (hG b))
    have h2 := matrix_tensor_bound S (U-V) G 1 E zero_le_one hE
      (fun f => by simpa only [one_mul] using hS f) (fun _ => hUdiff _)
    change vectorL2 (matrixAct (matrixTensor T U-matrixTensor S V) G) ≤ _
    rw [matrix_tensor_sub_act]
    refine (vector_l2_add_le _ _).trans ((add_le_add h1 h2).trans ?_)
    rw [one_mul,← add_mul]
    exact mul_le_mul_of_nonneg_right (le_max_right P (P*rho+E)) (Real.sqrt_nonneg _)
  apply (vector_energy_bound_iff _ _ q hq).2
  rw [houtput,hinput,mul_add]
  exact add_le_add ((vector_energy_bound_iff _ _ _ hq).1 hbound₀)
    ((vector_energy_bound_iff _ _ _ hq).1 hbound₁)

end
end WindowMerge
