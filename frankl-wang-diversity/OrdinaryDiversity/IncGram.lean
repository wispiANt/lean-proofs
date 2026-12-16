module

public import OrdinaryDiversity.CrossRank

@[expose] public section

open Finset Matrix
noncomputable section
namespace FranklWang.Slice
variable {α : Type} [DecidableEq α] [Fintype α] {k t j : ℕ}

def moment {t : ℕ} (v w : Vec α t) := (v ⬝ᵥ w) / ((Fintype.card α).choose t : ℝ)

theorem lap {f : ℕ → Vec α k} {v : Vec α k}
    (hf : ∀ i ≤ k, Level i (f i)) (hs : ∑ i ∈ range (k+1), f i = v)
    (hk : 1 ≤ k) (hm : 2*k ≤ Fintype.card α) :
    ∑ j ∈ range (k+1), (j:ℝ)*(Fintype.card α-j+1:ℝ)*weight f j =
    ((k:ℝ)+1)*(Fintype.card α-k:ℝ)*(moment v v - moment (avg (k+1) v) (avg (k+1) v)) := by
  have ht : k < Fintype.card α := by omega
  have h₁ : 0 < ((Fintype.card α).choose k : ℝ) := by exact_mod_cast Nat.choose_pos ht.le
  have h₂ : 0 < ((Fintype.card α).choose (k+1) : ℝ) := by exact_mod_cast Nat.choose_pos ht
  have he : ((Fintype.card α).choose (k+1) : ℝ)*(k+1:ℝ) =
      ((Fintype.card α).choose k : ℝ)*(Fintype.card α-k:ℝ) := by
    rw [← Nat.cast_sub ht.le]
    exact_mod_cast Nat.choose_succ_right_eq (Fintype.card α) k
  have lev (i : ℕ) (hi : i ≤ k) := (hf i hi).avg_level hi (Nat.le_succ k)
  have eq : moment (avg (k+1) v) (avg (k+1) v) =
      ∑ i ∈ range (k+1), moment (avg (k+1) (f i)) (avg (k+1) (f i)) := by
    have a : avg (k+1) v = ∑ i ∈ range (k+1), avg (k+1) (f i) := by
      rw [← hs,avg,mulVec_sum,Finset.smul_sum]
      rfl
    unfold moment
    rw [a,sum_dotProduct,sum_div]
    apply sum_congr rfl
    intro i hi
    rw [dotProduct_sum,sum_eq_single_of_mem i hi]
    intro j hj h
    exact (lev i (Nat.le_of_lt_succ (mem_range.mp hi))).orthogonal
      (lev j (Nat.le_of_lt_succ (mem_range.mp hj))) h.symm
  rw [eq,show moment v v = ∑ i ∈ range (k+1), weight f i from (weights_sum hf hs).symm,
    ← sum_sub_distrib,mul_sum]
  apply sum_congr rfl
  intro j hj
  have h := Nat.le_of_lt_succ (mem_range.mp hj)
  unfold moment avg weight
  rw [smul_dotProduct,dotProduct_smul,smul_eq_mul,smul_eq_mul,
    (hf j h).inc_norm h (Nat.le_succ k),Nat.choose_succ_self_right,
    show k+1-j = (k-j)+1 by omega,Nat.choose_succ_self_right,show k.succ-k = 1 by omega,
    Nat.choose_one_right,Nat.cast_sub (by omega : k ≤ Fintype.card α-j),
    Nat.cast_sub (by omega : j ≤ Fintype.card α)]
  push_cast [Nat.cast_sub h]
  have pos : (0:ℝ) < Fintype.card α-k := by exact sub_pos.mpr (by exact_mod_cast ht)
  rw [show ((Fintype.card α).choose (k+1) : ℝ) =
    ((Fintype.card α).choose k : ℝ)*(Fintype.card α-k:ℝ)/(k+1:ℝ) from
    (eq_div_iff (by positivity)).mpr he]
  field_simp
  ring

end FranklWang.Slice
