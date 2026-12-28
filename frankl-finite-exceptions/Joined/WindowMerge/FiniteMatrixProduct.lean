module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section

open scoped BigOperators

namespace WindowMerge

noncomputable section

def vectorEnergy {A : Type*} [Fintype A] (f : A → ℝ) : ℝ :=
  ∑ a, (f a)^2

def vectorL2 {A : Type*} [Fintype A] (f : A → ℝ) : ℝ :=
  Real.sqrt (vectorEnergy f)

def matrixAct {A B : Type*} [Fintype B] (T : A → B → ℝ) (f : B → ℝ) : A → ℝ :=
  fun a => ∑ b, T a b*f b

def matrixTensor {A B C D : Type*} (T : A → B → ℝ) (U : C → D → ℝ) :
    (A × C) → (B × D) → ℝ :=
  fun x y => T x.1 y.1*U x.2 y.2

theorem vector_energy_nonneg {A : Type*} [Fintype A] (f : A → ℝ) : 0 ≤ vectorEnergy f :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem vector_l2_sq {A : Type*} [Fintype A] (f : A → ℝ) :
    (vectorL2 f)^2 = vectorEnergy f :=
  Real.sq_sqrt (vector_energy_nonneg f)

theorem vector_l2_add_le {A : Type*} [Fintype A] (f g : A → ℝ) :
    vectorL2 (f+g) ≤ vectorL2 f+vectorL2 g := by
  have h (a : A → ℝ) : ‖WithLp.toLp 2 a‖ = vectorL2 a := by
    rw [EuclideanSpace.norm_eq]
    simp only [vectorL2,vectorEnergy,Real.norm_eq_abs,sq_abs]
  rw [← h,← h,← h]
  exact norm_add_le (WithLp.toLp 2 f) (WithLp.toLp 2 g)

theorem vector_energy_bound_iff {A B : Type*} [Fintype A] [Fintype B]
    (f : A → ℝ) (g : B → ℝ) (c : ℝ) (hc : 0 ≤ c) :
    vectorL2 f ≤ c*vectorL2 g ↔ vectorEnergy f ≤ c^2*vectorEnergy g := by
  rw [← vector_l2_sq f,← vector_l2_sq g,← mul_pow]
  exact sq_le_sq₀ (Real.sqrt_nonneg _) (mul_nonneg hc (Real.sqrt_nonneg _)) |>.symm

theorem vector_energy_prod {A B : Type*} [Fintype A] [Fintype B] (f : A × B → ℝ) :
    vectorEnergy f = ∑ a, vectorEnergy (fun b => f (a,b)) :=
  Fintype.sum_prod_type _

theorem vector_energy_prod_swap {A B : Type*} [Fintype A] [Fintype B] (f : A × B → ℝ) :
    vectorEnergy f = ∑ b, vectorEnergy (fun a => f (a,b)) := by
  rw [vector_energy_prod]
  exact Finset.sum_comm

theorem matrix_tensor_apply {A B C D : Type*} [Fintype B] [Fintype D]
    (T : A → B → ℝ) (U : C → D → ℝ) (f : B × D → ℝ) (a : A) (c : C) :
    matrixAct (matrixTensor T U) f (a,c) =
      matrixAct T (fun b => matrixAct U (fun d => f (b,d)) c) a := by
  unfold matrixAct matrixTensor
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun d _ => by ring

theorem matrix_tensor_bound {A B C D : Type*}
    [Fintype A] [Fintype B] [Fintype C] [Fintype D]
    (T : A → B → ℝ) (U : C → D → ℝ) (f : B × D → ℝ)
    (K L : ℝ) (hK : 0 ≤ K) (hL : 0 ≤ L)
    (hT : ∀ x, vectorL2 (matrixAct T x) ≤ K*vectorL2 x)
    (hU : ∀ b, vectorL2 (matrixAct U (fun d => f (b,d))) ≤ L*vectorL2 (fun d => f (b,d))) :
    vectorL2 (matrixAct (matrixTensor T U) f) ≤ (K*L)*vectorL2 f := by
  let g (b : B) (c : C) := matrixAct U (fun d => f (b,d)) c
  apply (vector_energy_bound_iff _ _ _ (mul_nonneg hK hL)).2
  rw [vector_energy_prod_swap (matrixAct _ _),vector_energy_prod f]
  simp only [matrix_tensor_apply]
  change (∑ c, vectorEnergy (matrixAct T (fun b => g b c))) ≤
    (K*L)^2*(∑ b, vectorEnergy (fun d => f (b,d)))
  calc
    _ ≤ ∑ c, K^2*vectorEnergy (fun b => g b c) := Finset.sum_le_sum fun c _ =>
      (vector_energy_bound_iff _ _ _ hK).1 (hT _)
    _ = K^2*(∑ b, vectorEnergy (g b)) := by
      rw [← Finset.mul_sum]
      congr 1
      exact Finset.sum_comm
    _ ≤ K^2*(∑ b, L^2*vectorEnergy (fun d => f (b,d))) :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun b _ =>
        (vector_energy_bound_iff _ _ _ hL).1 (hU b)) (sq_nonneg _)
    _ = _ := by rw [← Finset.mul_sum]; ring

theorem vector_energy_orthogonal_add {A : Type*} [Fintype A] (f g : A → ℝ)
    (h : ∑ a, f a*g a = 0) : vectorEnergy (f+g) = vectorEnergy f+vectorEnergy g := by
  have he : vectorEnergy (f+g) =
      vectorEnergy f+vectorEnergy g+2*(∑ a, f a*g a) := by
    simp only [vectorEnergy,Pi.add_apply,Finset.mul_sum,← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun a _ => by ring
  rw [he,h,mul_zero,add_zero]

end
end WindowMerge
