module

public import Joined.WindowMerge.ProductJumpNoise

@[expose] public section

open scoped BigOperators

namespace WindowMerge

noncomputable section

set_option backward.isDefEq.respectTransparency false

def normalizedFiniteNoise {A : Type*} [DecidableEq A] (w : A → ℝ) (a b : A) : ℝ :=
  (if a=b then 4/5 else 0)+(1/5)*(Real.sqrt (w a)*Real.sqrt (w b))

theorem repeated_weight_pos {A : Type*} (n : ℕ) (w : Fin n → A → ℝ)
    (hw : ∀ i a, 0 < w i a) (a : RepeatedStates A n) : 0 < repeatedWeight n w a := by
  induction n with
  | zero => exact zero_lt_one
  | succ n ih => exact mul_pos (ih _ (fun i => hw i.castSucc) a.1) (hw _ _)

private theorem normalized_finite_noise_eq {A : Type*} [DecidableEq A]
    (w : A → ℝ) (hw : ∀ a, 0 < w a) (a b : A) :
    normalizedFiniteNoise w a b = normalizedJoint w w (fun a b => w a*finiteNoise w a b) a b := by
  have hs : ∀ i, 0 < Real.sqrt (w i) := fun i => Real.sqrt_pos.2 (hw i)
  by_cases h : a=b
  · subst b
    simp only [normalizedFiniteNoise,finiteNoise,normalizedJoint,ite_true,← sq,Real.sq_sqrt (hw _).le]
    field_simp [(hw a).ne']
  · simp only [normalizedFiniteNoise,finiteNoise,normalizedJoint,h,ite_false,zero_add]
    field_simp [(hs a).ne',(hs b).ne']
    rw [Real.sq_sqrt (hw a).le,Real.sq_sqrt (hw b).le]

private theorem repeated_weighted_matrix {A : Type*} (n : ℕ) (w : Fin n → A → ℝ)
    (T : Fin n → A → A → ℝ) (a b : RepeatedStates A n) :
    repeatedMatrix n (fun i a b => w i a*T i a b) a b =
      repeatedWeight n w a*repeatedMatrix n T a b := by
  induction n with
  | zero => simp [repeated_matrix_zero,repeated_weight_zero]
  | succ n ih =>
    change repeatedMatrix n (fun i a b => w i.castSucc a*T i.castSucc a b) a.1 b.1 *
        (w (Fin.last n) a.2*T (Fin.last n) a.2 b.2) = _
    rw [ih]
    simp only [repeated_weight_succ,repeated_matrix_succ,matrixTensor]
    ring

theorem normalized_noise_unweight {A : Type*} [Fintype A] [DecidableEq A]
    (n : ℕ) (w : Fin n → A → ℝ) (hw : ∀ i a, 0 < w i a) (f : RepeatedStates A n → ℝ) :
    unweightTest (repeatedWeight n w)
      (matrixAct (repeatedMatrix n (fun i => normalizedFiniteNoise (w i))) f) =
      matrixAct (repeatedMatrix n (fun i => finiteNoise (w i))) (unweightTest (repeatedWeight n w) f) := by
  have h1 : (fun i a b => normalizedFiniteNoise (w i) a b) =
      (fun i => normalizedJoint (w i) (w i) (fun a b => w i a*finiteNoise (w i) a b)) := by
    funext i a b
    exact normalized_finite_noise_eq (w i) (hw i) a b
  rw [h1,repeated_normalized_joint _ _ _ _ (fun i a => (hw i a).le) (fun i a => (hw i a).le)]
  funext a
  have ha := repeated_weight_pos n w hw a
  have hs (b : RepeatedStates A n) : 0 < Real.sqrt (repeatedWeight n w b) :=
    Real.sqrt_pos.2 (repeated_weight_pos n w hw b)
  simp only [unweightTest,matrixAct,normalizedJoint,Finset.sum_div,repeated_weighted_matrix]
  exact Finset.sum_congr rfl fun b _ => by
    field_simp [(hs a).ne',(hs b).ne']
    rw [Real.sq_sqrt ha.le]
    ring

/-- An arbitrary normalized operator after product noise is controlled
in the weighted 17/8 power by its unweighted squared norm. -/
theorem normalized_product_noise_power {A : Type*} [Fintype A] [DecidableEq A]
    (n : ℕ) (w : Fin n → A → ℝ) (hw : ∀ i a, 1/4 ≤ w i a)
    (hm : ∀ i, ∑ a, w i a = 1) (g : RepeatedStates A n → ℝ) :
    (∑ a, repeatedWeight n w a*|unweightTest (repeatedWeight n w)
        (matrixAct (repeatedMatrix n (fun i => normalizedFiniteNoise (w i))) g) a|^(17/8:ℝ))^(16/17:ℝ) ≤
      vectorEnergy g := by
  have hw₀ (i : Fin n) (a : A) : 0 < w i a := (by norm_num : (0:ℝ) < 1/4).trans_le (hw i a)
  have h := repeated_noise_hypercontractive n w hw hm (unweightTest (repeatedWeight n w) g)
  rw [normalized_noise_unweight n w hw₀]
  have henergy : (∑ a, repeatedWeight n w a*(unweightTest (repeatedWeight n w) g a)^2) =
      vectorEnergy g := by
    rw [vectorEnergy]
    refine Finset.sum_congr rfl fun a _ => ?_
    have ha := repeated_weight_pos n w hw₀ a
    rw [unweightTest,div_pow,Real.sq_sqrt ha.le]
    field_simp [ha.ne']
  exact h.trans_eq henergy

end
end WindowMerge
