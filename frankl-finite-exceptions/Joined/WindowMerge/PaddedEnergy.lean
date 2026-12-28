module

public import Joined.WindowMerge.CubicFourthOrder
public import Joined.WindowMerge.PaddedRow

@[expose] public section

open Finset
open scoped BigOperators
namespace WindowMerge

variable {P Λ : Type*} [Fintype P] [Fintype Λ]
    [DecidableEq P] [DecidableEq Λ] [Nonempty (P ≃ Λ)]

theorem single_position_energy (v : Λ → ℝ) (d : ℝ) (hd : 0 < d)
    (hn : d * (∑ i, (v i)^2) = (Fintype.card Λ : ℝ)-1) (i : P) :
    (𝔼 p : P ≃ Λ, (v (p i))^2) ≤ 1/d := by
  letI : Nonempty P := ⟨i⟩
  have h (j : P) : (𝔼 p : P ≃ Λ, (v (p j))^2) = 𝔼 p : P ≃ Λ, (v (p i))^2 := by
    refine Fintype.expect_equiv (Equiv.equivCongr (Equiv.swap i j) (Equiv.refl Λ)) _ _ ?_
    intro p
    simp
  have he (p : P ≃ Λ) : (𝔼 j, (v (p j))^2) = 𝔼 j, (v j)^2 :=
    Fintype.expect_equiv p _ _ (fun _ => rfl)
  have hcard : 0 < (Fintype.card Λ : ℝ) := by
    rw [← Fintype.card_congr (Classical.choice inferInstance : P ≃ Λ)]
    positivity
  calc
    _ = 𝔼 j, 𝔼 p : P ≃ Λ, (v (p j))^2 := by simp_rw [h,Fintype.expect_const]
    _ = 𝔼 j, (v j)^2 := by rw [expect_comm]; simp_rw [he,Fintype.expect_const]
    _ ≤ _ := by rw [Fintype.expect_eq_sum_div_card,div_le_div_iff₀ hcard hd]; linarith

theorem padded_energy {n : ℕ} (slot : Fin n × Fin 3 ↪ P) (v : Λ → ℝ)
    (d : ℝ) (hd : 0 < d) (hn : d * (∑ i, (v i)^2) = (Fintype.card Λ : ℝ)-1) :
    (𝔼 p : P ≃ Λ, ∑ i, ∑ j, (paddedScores slot p v i j)^2) ≤ n*(3/d) := by
  simp only [paddedScores,Fin.sum_univ_succ (n := n),Fin.cons_zero,Fin.cons_succ,
    ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,sum_const_zero,zero_add]
  rw [expect_sum_comm]
  calc
    _ ≤ ∑ _i : Fin n, ∑ _j : Fin 3, 1/d := by
      refine sum_le_sum fun i _ => ?_
      rw [expect_sum_comm]
      exact sum_le_sum fun j _ => single_position_energy v d hd hn _
    _ = _ := by simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat]; ring

theorem reset_padded_energy (v : Λ → ℝ) (d l : ℝ) (hd : 0 < d) (hl : 0 ≤ l)
    (hn : d * (∑ i, (v i)^2) = (Fintype.card Λ : ℝ)-1)
    (slot : ∀ n : Fin (⌊l+l⌋₊+1), Fin n.val × Fin 3 ↪ P) :
    (∑ n, resetCountMass l n*(𝔼 p : P ≃ Λ, ∑ i, ∑ j, (paddedScores (slot n) p v i j)^2)) ≤
      6*l/d := by
  calc
    _ ≤ ∑ n, resetCountMass l n*(6*l/d) := by
      refine sum_le_sum fun n _ => mul_le_mul_of_nonneg_left ((padded_energy (slot n) v d hd hn).trans ?_)
        (reset_count_mass_nonneg l hl n)
      have ha := (Nat.le_floor_iff (show 0 ≤ l+l by positivity)).mp (Nat.le_of_lt_succ n.isLt)
      exact (mul_le_mul_of_nonneg_right ha (by positivity : 0 ≤ 3/d)).trans_eq (by ring)
    _ = _ := by rw [← sum_mul,reset_count_mass_sum,one_mul]

end WindowMerge
