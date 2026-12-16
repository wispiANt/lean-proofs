module

public import OrdinaryDiversity.MachineRank
public import OrdinaryDiversity.CrossRank

@[expose] public section

open Finset Matrix
namespace FranklWang.Slice

variable {n k t : ℕ} {F : Family n}
abbrev ind (F : Family n) (t : ℕ) :=
  indicator (Function.Embedding.refl (Fin n)) (up F t) t

theorem ind_bool (F : Family n) (t : ℕ) (A : Rank (Fin n) t) :
    ind F t A = 0 ∨ ind F t A = 1 := by
  unfold ind indicator
  split <;> simp

theorem ind_sum (F : Family n) (ht : t ≤ n) :
    ∑ A, ind F t A = wholeDen (up F t) t * n.choose t := by
  unfold ind
  rw [indicator_count _ up_uniform,wholeDen,div_mul_cancel₀ _ (show (n.choose t : ℝ) ≠ 0 by
    exact_mod_cast (Nat.choose_pos ht).ne')]
  simp

theorem ind_norm (F : Family n) (ht : t ≤ n) :
    ind F t ⬝ᵥ ind F t = wholeDen (up F t) t * n.choose t := by
  rw [← ind_sum F ht]
  apply sum_congr rfl
  intro A _
  rcases ind_bool F t A with g | g <;> simp [g]

theorem ind_mono (F : Family n) (A : Rank (Fin n) k) (B : Rank (Fin n) t)
    (hs : A.val ⊆ B.val) : ind F k A ≤ ind F t B := by
  simp only [ind,indicator,map_refl]
  split_ifs with ha hb
  · exact le_rfl
  · obtain ⟨_,_,X,hx,h⟩ := mem_filter.mp ha
    exact False.elim (hb (mem_filter.mpr ⟨mem_univ _,B.property,X,hx,h.trans hs⟩))
  all_goals simp

theorem ind_disjoint (hf : intersecting F) (A B : Rank (Fin n) t)
    (hd : Disjoint A.val B.val) : ind F t A * ind F t B = 0 :=
  indicator_disjoint _ (up_intersecting hf) A B hd

theorem ind_cross (hf : intersecting F) (A B : Rank (Fin n) t)
    (hd : Disjoint A.val B.val) : avg t (ind F k) A * ind F t B = 0 := by
  rw [avg,Pi.smul_apply,smul_eq_mul,mul_assoc,mulVec,dotProduct,sum_mul]
  suffices (∑ X : Rank (Fin n) k, inc (Fin n) k t A X * ind F k X * ind F t B) = 0 by
    rw [this,mul_zero]
  apply sum_eq_zero
  intro X _
  simp only [inc,of_apply]
  split
  · next g =>
    rw [one_mul]
    rcases ind_bool F k X with e | e
    · simp [e]
    have h := ind_mono F X A g
    rw [e] at h
    rcases ind_bool F t A with f | f
    · linarith
    rw [e,← f]
    exact ind_disjoint hf A B hd
  simp

theorem ind_cross_dot (hf : intersecting F) (k t : ℕ) :
    avg t (ind F k) ⬝ᵥ (disj (Fin n) t *ᵥ ind F t) = 0 := by
  unfold dotProduct
  apply sum_eq_zero
  intro A _
  rw [mulVec,dotProduct,mul_sum]
  apply sum_eq_zero
  intro B _
  simp only [disj,of_apply]
  split
  · next h =>
      rw [one_mul]
      apply ind_cross hf
      exact h.symm
  simp

theorem ind_avg_dot (F : Family n) (hk : k ≤ t) (ht : t ≤ n) :
    (avg t (ind F k) ⬝ᵥ ind F t) / (n.choose t:ℝ) = wholeDen (up F k) k := by
  have e : (inc (Fin n) k t *ᵥ ind F k) ⬝ᵥ ind F t =
      (inc (Fin n) k t *ᵥ ind F k) ⬝ᵥ (∅ : Finset (Fin n)).containsVec t := by
    rw [containsVec_empty]
    apply sum_congr rfl
    intro A _
    rw [Pi.one_apply,mul_one]
    rcases ind_bool F t A with h | h
    · rw [h,mul_zero,mulVec,dotProduct]
      symm
      apply sum_eq_zero
      intro B _
      simp only [inc,of_apply]
      split
      · next sub =>
        have m := ind_mono F B A sub
        rcases ind_bool F k B with g | g
        · simp [g]
        linarith
      simp
    rw [h,mul_one]
  rw [avg,smul_dotProduct,smul_eq_mul,e,inc_dot _ hk (by simp),card_empty,Nat.sub_zero,
    containsVec_empty,Fintype.card_fin]
  have eq : ind F k ⬝ᵥ 1 = wholeDen (up F k) k * n.choose k := by
    simpa [dotProduct] using ind_sum F (hk.trans ht)
  rw [eq]
  have g : (n.choose t : ℝ) * t.choose k = (n.choose k : ℝ) * (n-k).choose (t-k) := by
    exact_mod_cast (Nat.choose_mul (n := n) hk)
  have a : 0 < (t.choose k : ℝ) := by exact_mod_cast Nat.choose_pos hk
  have b : 0 < (n.choose t : ℝ) := by exact_mod_cast Nat.choose_pos ht
  field_simp
  linear_combination -(wholeDen (up F k) k)*g

end FranklWang.Slice
