module

public import Joined.WindowMerge.StartTensor

@[expose] public section

open scoped BigOperators

namespace WindowMerge

noncomputable section

universe u

set_option backward.isDefEq.respectTransparency false

/-- A finite product with one coordinate appended at each step. -/
def RepeatedStates (A : Type u) (n : ℕ) : Type u :=
  Nat.rec (ULift.{u} Unit) (fun _ B => B × A) n

instance repeatedStatesFintype {A : Type u} [Fintype A] (n : ℕ) :
    Fintype (RepeatedStates A n) :=
  Nat.rec (motive := fun k => Fintype (RepeatedStates A k))
    (inferInstanceAs (Fintype (ULift.{u} Unit)))
    (fun k inst => @instFintypeProd (RepeatedStates A k) A inst _) n

def repeatedMatrix {A B : Type*} (n : ℕ) (T : Fin n → A → B → ℝ) :
    RepeatedStates A n → RepeatedStates B n → ℝ :=
  Nat.rec (motive := fun k => (Fin k → A → B → ℝ) →
    RepeatedStates A k → RepeatedStates B k → ℝ) (fun _ _ _ => 1)
    (fun k smaller family => matrixTensor (smaller (fun i => family i.castSucc)) (family (Fin.last k))) n T

theorem repeated_matrix_zero {A B : Type*} (T : Fin 0 → A → B → ℝ) :
    repeatedMatrix 0 T = fun _ _ => 1 := rfl

theorem repeated_matrix_succ {A B : Type*} (n : ℕ) (T : Fin (n+1) → A → B → ℝ) :
    repeatedMatrix (n+1) T =
      matrixTensor (repeatedMatrix n (fun i => T i.castSucc)) (T (Fin.last n)) := rfl

theorem repeated_matrix_contraction {A B : Type*} [Fintype A] [Fintype B]
    (n : ℕ) (T : Fin n → A → B → ℝ)
    (hT : ∀ i f, vectorL2 (matrixAct (T i) f) ≤ vectorL2 f)
    (f : RepeatedStates B n → ℝ) :
    vectorL2 (matrixAct (repeatedMatrix n T) f) ≤ vectorL2 f := by
  induction n with
  | zero =>
    letI : Unique (RepeatedStates A 0) := inferInstanceAs (Unique (ULift Unit))
    letI : Unique (RepeatedStates B 0) := inferInstanceAs (Unique (ULift Unit))
    change vectorL2 (fun _ : RepeatedStates A 0 => ∑ b : RepeatedStates B 0, (1 : ℝ)*f b) ≤ vectorL2 f
    simp only [one_mul,Fintype.sum_unique,vectorL2,vectorEnergy]
    apply le_refl
  | succ n ih =>
    change vectorL2 (matrixAct (matrixTensor
      (repeatedMatrix n (fun i => T i.castSucc)) (T (Fin.last n))) f) ≤ vectorL2 f
    simpa only [one_mul] using
      @matrix_tensor_bound (RepeatedStates A n) (RepeatedStates B n) A B
        (repeatedStatesFintype n) (repeatedStatesFintype n) _ _ _ _ f 1 1 zero_le_one zero_le_one
        (fun g => by
          have hh := ih (fun (i : Fin n) => T i.castSucc) (fun i => hT i.castSucc) g
          simpa only [one_mul] using hh)
        (fun _ => by simpa only [one_mul] using hT (Fin.last n) _)

theorem repeated_matrix_perturbation {A B : Type*} [Fintype A] [Fintype B]
    (E rho : ℝ) (hE : 0 ≤ E) (hrho : 0 ≤ rho) (hrho₁ : rho < 1)
    (n : ℕ) (T S : Fin n → A → B → ℝ) (u : Fin n → A → ℝ) (v : Fin n → B → ℝ)
    (hu : ∀ i, vectorEnergy (u i) = 1) (hv : ∀ i, vectorEnergy (v i) = 1)
    (hT : ∀ i, matrixPreservesMean (T i) (u i) (v i))
    (hS : ∀ i, matrixPreservesMean (S i) (u i) (v i))
    (hSbound : ∀ i f, vectorL2 (matrixAct (S i) f) ≤ vectorL2 f)
    (hTcent : ∀ i f, vectorDot f (v i) = 0 → vectorL2 (matrixAct (T i) f) ≤ rho*vectorL2 f)
    (hdiff : ∀ i f, vectorL2 (matrixAct (T i-S i) f) ≤ E*vectorL2 f)
    (f : RepeatedStates B n → ℝ) :
    vectorL2 (matrixAct (repeatedMatrix n T-repeatedMatrix n S) f) ≤
      (E/(1-rho))*vectorL2 f := by
  let P := E/(1-rho)
  have hden : 0 < 1-rho := sub_pos.mpr hrho₁
  have hP : 0 ≤ P := div_nonneg hE hden.le
  have he : P*rho+E = P := by
    dsimp only [P]
    field_simp
    <;> ring
  induction n with
  | zero =>
    letI : Unique (RepeatedStates A 0) := inferInstanceAs (Unique (ULift Unit))
    letI : Unique (RepeatedStates B 0) := inferInstanceAs (Unique (ULift Unit))
    change vectorL2 (fun _ : RepeatedStates A 0 => ∑ b : RepeatedStates B 0, ((1 : ℝ)-1)*f b) ≤ _
    simp only [sub_self,zero_mul,Finset.sum_const_zero,vectorL2,vectorEnergy,zero_pow two_ne_zero,
      Real.sqrt_zero]
    exact mul_nonneg hP (Real.sqrt_nonneg _)
  | succ n ih =>
    let U := repeatedMatrix n (fun i => T i.castSucc)
    let V := repeatedMatrix n (fun i => S i.castSucc)
    let k := Fin.last n
    have hd : ∀ g, vectorL2 (matrixAct (U-V) g) ≤ P*vectorL2 g :=
      ih (fun i => T i.castSucc) (fun i => S i.castSucc) (fun i => u i.castSucc)
        (fun i => v i.castSucc) (fun i => hu i.castSucc) (fun i => hv i.castSucc)
        (fun i => hT i.castSucc) (fun i => hS i.castSucc) (fun i => hSbound i.castSucc)
        (fun i => hTcent i.castSucc) (fun i => hdiff i.castSucc)
    have hV : ∀ g, vectorL2 (matrixAct V g) ≤ vectorL2 g :=
      repeated_matrix_contraction n _ (fun i => hSbound i.castSucc)
    change vectorL2 (matrixAct (matrixTensor U (T k)-matrixTensor V (S k)) f) ≤ P*vectorL2 f
    simpa only [he,max_self] using
      matrix_tensor_perturbation U V (T k) (S k) (u k) (v k) P E rho hP hE hrho
        (hu k) (hv k) (hT k) (hS k) hd hV (hTcent k) (hdiff k) f

end
end WindowMerge
