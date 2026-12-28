module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Fin.Tuple.Basic
public import Joined.WindowMerge.StartProductPairing

@[expose] public section

open scoped BigOperators

namespace WindowMerge

noncomputable section

universe repeatedCoordinatesIndex

def repeatedStateCoordinates (A : Type repeatedCoordinatesIndex) (n : ℕ) : RepeatedStates A n ≃ (Fin n → A) :=
  Nat.rec (motive := fun k => RepeatedStates A k ≃ (Fin k → A))
    (show ULift.{repeatedCoordinatesIndex} Unit ≃ (Fin 0 → A) from Equiv.ofUnique _ _)
    (fun n e => ((Equiv.prodCongr e (Equiv.refl A)).trans (Equiv.prodComm _ _)).trans
      (Fin.snocEquiv (fun _ => A))) n

theorem repeated_state_coordinates_succ {A : Type*} (n : ℕ) (x : RepeatedStates A (n+1)) :
    repeatedStateCoordinates A (n+1) x = Fin.snoc (repeatedStateCoordinates A n x.1) x.2 := rfl

theorem repeated_matrix_coordinates {A B : Type*} (n : ℕ)
    (J : Fin n → A → B → ℝ) (x : RepeatedStates A n) (y : RepeatedStates B n) :
    repeatedMatrix n J x y = ∏ i, J i (repeatedStateCoordinates A n x i) (repeatedStateCoordinates B n y i) := by
  induction n with
  | zero => simp [repeated_matrix_zero]
  | succ n ih =>
    rw [repeated_matrix_succ,Fin.prod_univ_castSucc]
    simp only [matrixTensor,repeated_state_coordinates_succ,Fin.snoc_castSucc,Fin.snoc_last]
    rw [ih]

theorem repeated_weight_coordinates {A : Type*} (n : ℕ)
    (J : Fin n → A → ℝ) (x : RepeatedStates A n) :
    repeatedWeight n J x = ∏ i, J i (repeatedStateCoordinates A n x i) := by
  induction n with
  | zero => simp [repeated_weight_zero]
  | succ n ih =>
    rw [repeated_weight_succ,Fin.prod_univ_castSucc]
    simp only [repeated_state_coordinates_succ,Fin.snoc_castSucc,Fin.snoc_last]
    exact congrArg (fun q => q*J (Fin.last n) x.2) (ih (fun i => J i.castSucc) x.1)

theorem repeated_matrix_row_marginal {A B : Type*} [Fintype B] (n : ℕ)
    (J : Fin n → A → B → ℝ) (a : RepeatedStates A n) :
    (∑ b, repeatedMatrix n J a b) = repeatedWeight n (fun i a => ∑ b, J i a b) a := by
  induction n with
  | zero =>
    letI : Unique (RepeatedStates B 0) := inferInstanceAs (Unique (ULift Unit))
    simp only [repeated_matrix_zero,repeated_weight_zero,Finset.sum_const,Finset.card_univ,
      Fintype.card_unique,nsmul_eq_mul,Nat.cast_one,mul_one]
  | succ n ih =>
    change (∑ b : RepeatedStates B n × B, repeatedMatrix n (fun i => J i.castSucc) a.1 b.1 *
      J (Fin.last n) a.2 b.2) =
      repeatedWeight n (fun i a => ∑ b, J i.castSucc a b) a.1 * (∑ b, J (Fin.last n) a.2 b)
    rw [Fintype.sum_prod_type]
    simp only [← Finset.mul_sum,← Finset.sum_mul]
    exact congrArg (fun x => x * (∑ b, J (Fin.last n) a.2 b)) (ih _ a.1)

theorem repeated_matrix_col_marginal {A B : Type*} [Fintype A] (n : ℕ)
    (J : Fin n → A → B → ℝ) (b : RepeatedStates B n) :
    (∑ a, repeatedMatrix n J a b) = repeatedWeight n (fun i b => ∑ a, J i a b) b := by
  induction n with
  | zero =>
    letI : Unique (RepeatedStates A 0) := inferInstanceAs (Unique (ULift Unit))
    simp only [repeated_matrix_zero,repeated_weight_zero,Finset.sum_const,Finset.card_univ,
      Fintype.card_unique,nsmul_eq_mul,Nat.cast_one,mul_one]
  | succ n ih =>
    change (∑ a : RepeatedStates A n × A, repeatedMatrix n (fun i => J i.castSucc) a.1 b.1 *
      J (Fin.last n) a.2 b.2) =
      repeatedWeight n (fun i b => ∑ a, J i.castSucc a b) b.1 * (∑ a, J (Fin.last n) a b.2)
    rw [Fintype.sum_prod_type]
    simp only [← Finset.mul_sum,← Finset.sum_mul]
    exact congrArg (fun x => x * (∑ a, J (Fin.last n) a b.2)) (ih _ b.1)


end
end WindowMerge
