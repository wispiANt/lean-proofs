module
public import OneSymbol.Pieces

@[expose] public noncomputable section
namespace OneSymbol
open Finset SpreadLemma
open scoped Classical

variable {n : ℕ} {p t : ℝ}

def flag (P : Prop) : ℝ := if P then 1 else 0

@[simp] theorem flag_yes {P : Prop} (h : P) : flag P = 1 := by simp [flag,h]
@[simp] theorem flag_no {P : Prop} (h : ¬ P) : flag P = 0 := by simp [flag,h]
theorem flag_nonneg (P : Prop) : 0 ≤ flag P := by unfold flag; split <;> norm_num

theorem avg_flag (p : ℝ) (f : Sites n → Prop) :
    avg p (fun W => flag (f W)) = ∑ W, if f W then biasedW p W else 0 := by
  simp [avg,flag,mul_ite]

theorem avg_union (t : ℝ) (S : Sites n) (f : Sites n → Prop) :
    avg t (fun X => flag (f (S ∪ X))) =
      ∑ U, if S ⊆ U ∧ f U then t^(U.card-S.card) * (1-t)^(n-U.card) else 0 := by
  rw [avg_flag t (fun X => f (S ∪ X))]
  let a := fun U X => if S ∪ X = U ∧ f U then biasedW t X else 0
  calc
    _ = ∑ X, ∑ U, a U X := by
      refine sum_congr rfl fun X _ => ?_
      rw [sum_eq_single_of_mem (S ∪ X) (mem_univ _) (fun U _ hu => by simp [a,Ne.symm hu])]
      simp [a]
    _ = _ := by
      rw [sum_comm]
      apply sum_congr rfl
      intro U _
      by_cases h : S ⊆ U
      · by_cases hf : f U
        · simpa [a,h,hf] using sum_biasedW_union_fiber t h
        · simp [a,hf]
      have hn (X : Sites n) : S ∪ X ≠ U := fun he => h (he ▸ subset_union_left)
      simp [a,hn,h]

theorem split_weight (ht : (1-p)*t = p) (S U : Sites n) (h : S ⊆ U) :
    biasedW p S * (t^(U.card-S.card) * (1-t)^(n-U.card)) =
      p^U.card * (1-2*p)^(n-U.card) := by
  have hu : U.card ≤ n := by simpa using U.card_le_univ
  have hs := card_le_card h
  have he : 1-2*p = (1-p)*(1-t) := by linarith
  unfold biasedW
  conv_lhs => arg 1; arg 2; rw [show n-S.card = U.card-S.card+(n-U.card) by omega,pow_add]
  calc
    _ = (p^S.card * ((1-p)*t)^(U.card-S.card)) * ((1-p)*(1-t))^(n-U.card) := by
      rw [mul_pow,mul_pow]; ring
    _ = _ := by rw [ht, ← pow_add, Nat.add_sub_of_le hs, ← he]

theorem law (ht : (1-p)*t = p) (A : Sites n → Finset (Sites n))
    (hA : ∀ U, ∀ S ∈ A U, S ⊆ U) :
    avg p (fun S => avg t (fun X => flag (S ∈ A (S ∪ X)))) =
      ∑ U, p^U.card * (1-2*p)^(n-U.card) * (A U).card := by
  have he (S : Sites n) := avg_union t S (fun U => S ∈ A U)
  simp only [he]
  unfold avg
  simp_rw [mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro U _
  calc
    _ = ∑ S, if S ∈ A U then p^U.card * (1-2*p)^(n-U.card) else 0 := by
      apply sum_congr rfl
      intro S _
      by_cases h : S ∈ A U
      · simp [h,hA U S h,split_weight ht S U (hA U S h)]
      · simp [h]
    _ = _ := by rw [← sum_filter]; simp [mul_comm]

theorem charge (ht : (1-p)*t = p) (S Z : Sites n) (h : S ⊆ Z) :
    biasedW p S * t^(Z \ S).card = biasedW p Z := by
  have hz : Z.card ≤ n := by simpa using Z.card_le_univ
  have hs := card_le_card h
  unfold biasedW
  rw [card_sdiff_of_subset h,show n-S.card = Z.card-S.card+(n-Z.card) by omega,pow_add]
  calc
    _ = p^S.card * ((1-p)*t)^(Z.card-S.card) * (1-p)^(n-Z.card) := by rw [mul_pow]; ring
    _ = _ := by rw [ht,← pow_add,Nat.add_sub_of_le hs]

end OneSymbol
