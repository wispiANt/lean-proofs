module

public import Joined.WindowMerge.ProductJumpKernel
public import Joined.WindowMerge.RepeatedStateCoordinates

@[expose] public section

open Finset
namespace WindowMerge
noncomputable section

theorem jump_coordinates {A B : Type*} (n : ℕ) (J K : Fin n → A → B → ℝ)
    (x : RepeatedStates A n) (y : RepeatedStates B n) :
    let a := repeatedStateCoordinates A n x
    let b := repeatedStateCoordinates B n y
    repeatedJumpKernel n J K x y =
      ∑ i, ∏ j, if j = i then K j (a j) (b j) else J j (a j) (b j) := by
  induction n with
  | zero => simp [repeatedJumpKernel]; rfl
  | succ n ih =>
    intro a b
    change repeatedJumpKernel n (fun i => J i.castSucc) (fun i => K i.castSucc) x.1 y.1 *
        J (Fin.last n) x.2 y.2 + repeatedMatrix n (fun i => J i.castSucc) x.1 y.1 *
        K (Fin.last n) x.2 y.2 = _
    erw [ih (fun i => J i.castSucc) (fun i => K i.castSucc) x.1 y.1, repeated_matrix_coordinates n (fun i => J i.castSucc) x.1 y.1,Fin.sum_univ_castSucc,Finset.sum_mul]
    congr 1
    · apply sum_congr rfl
      intro i _
      rw [Fin.prod_univ_castSucc]
      simp [a,b,repeated_state_coordinates_succ,(Fin.castSucc_ne_last i).symm]
    · rw [Fin.prod_univ_castSucc]
      simp [a,b,repeated_state_coordinates_succ,Fin.castSucc_ne_last]

theorem jump_slot_sum {n : ℕ} (i : Fin (n+1)) (J K : Fin (n+1) → Fin 3 → Fin 3 → ℝ)
    (F G : (Fin (n+1) → Fin 3) → ℝ) :
    (∑ a : Fin (n+1) → Fin 3, ∑ b : Fin (n+1) → Fin 3,
      (∏ j, if j = i then K j (a j) (b j) else J j (a j) (b j))*F a*G b) =
    ∑ a : Fin n → Fin 3, ∑ b : Fin n → Fin 3,
      (∏ j, J (i.succAbove j) (a j) (b j))*
      ∑ u, ∑ z, K i u z*F (i.insertNth u a)*G (i.insertNth z b) := by
  let e := (Equiv.prodComm _ _).trans (i.insertNthEquiv (fun _ => Fin 3))
  have he (x : (Fin n → Fin 3) × Fin 3) : e x = i.insertNth x.2 x.1 := rfl
  rw [← Equiv.sum_comp e,Fintype.sum_prod_type]
  apply sum_congr rfl
  intro a _
  simp_rw [← Equiv.sum_comp e (fun b => _),Fintype.sum_prod_type]
  rw [sum_comm]
  apply sum_congr rfl
  intro b _
  rw [mul_sum]
  apply sum_congr rfl
  intro u _
  rw [mul_sum]
  apply sum_congr rfl
  intro z _
  rw [Fin.prod_univ_succAbove _ i]
  simp only [he,Fin.insertNth_apply_same,Fin.insertNth_apply_succAbove,
    ite_true,Fin.succAbove_ne,ite_false]
  ring

theorem jump_pairing_coordinates {n : ℕ} (J K : Fin (n+1) → Fin 3 → Fin 3 → ℝ)
    (F G : (Fin (n+1) → Fin 3) → ℝ) :
    let e := repeatedStateCoordinates (Fin 3) (n+1)
    (∑ a, ∑ b, repeatedJumpKernel (n+1) J K a b*F (e a)*G (e b)) =
      ∑ i : Fin (n+1), ∑ a : Fin n → Fin 3, ∑ b : Fin n → Fin 3,
        (∏ j, J (i.succAbove j) (a j) (b j))*
        ∑ u, ∑ z, K i u z*F (i.insertNth u a)*G (i.insertNth z b) := by
  intro e
  simp only [jump_coordinates,Finset.sum_mul]
  simp_rw [sum_comm (s := (univ : Finset (RepeatedStates (Fin 3) (n+1))))
    (t := (univ : Finset (Fin (n+1))))]
  apply sum_congr rfl
  intro i _
  rw [← jump_slot_sum i J K F G]
  refine Fintype.sum_equiv e _ _ fun a => ?_
  exact Fintype.sum_equiv e _ _ fun b => rfl
end
end WindowMerge
