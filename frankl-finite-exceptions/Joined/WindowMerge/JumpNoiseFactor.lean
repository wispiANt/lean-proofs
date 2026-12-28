module

public import Joined.WindowMerge.TensorNoise

@[expose] public section

open scoped BigOperators

namespace WindowMerge

noncomputable section

universe composeA composeB composeC

def matrixCompose {A : Type composeA} {B : Type composeB} {C : Type composeC} [Fintype B] (T : A → B → ℝ) (U : B → C → ℝ) :
    A → C → ℝ := fun a c => ∑ b, T a b*U b c

/-- The inverse noise acts on the centered component by 5/4 and
leaves the marginal component fixed. -/
def inverseFiniteNoise {A : Type composeA} [DecidableEq A] (w : A → ℝ) (a b : A) : ℝ :=
  (if a=b then 5/4 else 0)-(1/4)*w b

theorem finite_noise_comp_inverse {A B : Type*} [Fintype A] [DecidableEq A]
    (w : A → ℝ) (T : A → B → ℝ) (hw : ∑ a, w a = 1) :
    matrixCompose (finiteNoise w) (matrixCompose (inverseFiniteNoise w) T) = T := by
  have hf (a : A) (b : B) :
      matrixCompose (inverseFiniteNoise w) T a b =
        (5/4)*T a b-(1/4)*(∑ i, w i*T i b) := by
    unfold matrixCompose inverseFiniteNoise
    simp only [sub_mul,ite_mul,zero_mul,Finset.sum_sub_distrib,Finset.sum_ite_eq,
      Finset.mem_univ,ite_true,mul_assoc,← Finset.mul_sum]
  ext a b
  rw [show matrixCompose (finiteNoise w) (matrixCompose (inverseFiniteNoise w) T) a b =
    matrixAct (finiteNoise w) (fun i => matrixCompose (inverseFiniteNoise w) T i b) a from rfl,
    finite_noise_apply]
  have hsum : weightedMean w (fun i => matrixCompose (inverseFiniteNoise w) T i b) =
      ∑ i, w i*T i b := by
    simp only [weightedMean,hf,mul_sub,Finset.sum_sub_distrib]
    rw [show (∑ i, w i*(5/4*T i b)) = 5/4*(∑ i, w i*T i b) by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl (fun _ _ => by ring),
      ← Finset.sum_mul,hw,one_mul]
    ring
  rw [hsum,hf]
  ring

theorem finite_noise_comp_centered {A B : Type*} [Fintype A] [DecidableEq A]
    (w : A → ℝ) (K : A → B → ℝ) (hK : ∀ b, ∑ a, w a*K a b = 0) :
    matrixCompose (finiteNoise w) (fun a b => (5/4)*K a b) = K := by
  ext a b
  rw [show matrixCompose (finiteNoise w) (fun a b => (5/4)*K a b) a b =
    matrixAct (finiteNoise w) (fun i => (5/4)*K i b) a from rfl,finite_noise_apply]
  have he : weightedMean w (fun i => (5/4)*K i b) = 0 := by
    unfold weightedMean
    rw [show (∑ i, w i*(5/4*K i b)) = (5/4)*(∑ i, w i*K i b) by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl (fun _ _ => by ring)]
    rw [hK,mul_zero]
  rw [he]
  ring

end
end WindowMerge
