module

public import OrdinaryDiversity.LeafWeights
public import OrdinaryDiversity.SliceWeights

@[expose] public section

open Finset Matrix
noncomputable section
namespace FranklWang.Slice
variable {α : Type} [Fintype α] [DecidableEq α] {n k t j : ℕ}
variable {f : ℕ → Vec α k} {u g : ℕ → Vec α t} {v : Vec α k} {z : Vec α t}

theorem ratio_as_falling (hn : 2*k ≤ n) (hj : j ≤ k) :
    ratio n k j = Replay.fallRatio n k j := by
  induction j with
  | zero =>
    rw [ratio_zero hn]
    simp [Replay.fallRatio]
  | succ j ih =>
    rw [Replay.fallRatio_step,← ih (by omega)]
    have hp : (0 : ℝ) < (n-k-j : ℕ) := Nat.cast_pos.mpr (by omega)
    rw [div_mul_eq_mul_div,eq_div_iff hp.ne',mul_comm ((k-j : ℕ) : ℝ)]
    rw [Nat.cast_sub (by omega : j ≤ n-k),Nat.cast_sub (by omega : k ≤ n),
      Nat.cast_sub (by omega : j ≤ k)]
    exact ratio_succ hn hj

def mixed (u g : ℕ → Vec α t) (j : ℕ) :=
  (u j ⬝ᵥ g j)/((Fintype.card α).choose t : ℝ)

omit [DecidableEq α] in
theorem mixed_cs (u g : ℕ → Vec α t) (j : ℕ) :
    mixed u g j ^ 2 ≤ weight u j * weight g j := by
  unfold mixed weight
  rw [div_pow,div_mul_div_comm,← pow_two]
  apply div_le_div_of_nonneg_right _ (sq_nonneg _)
  simp only [dotProduct,← pow_two]
  exact sum_mul_sq_le_sq_mul_sq _ _ _

theorem dot_cross (hg : ∀ i ≤ t, Level i (g i)) (hs : ∑ i ∈ range (t+1), g i = z)
    (hu : Level j (u j)) (hj : j ≤ t) : u j ⬝ᵥ z = u j ⬝ᵥ g j := by
  rw [← hs,dotProduct_sum]
  exact sum_eq_single_of_mem j (mem_range.mpr (by omega)) fun i hi h =>
    hu.orthogonal (hg i (Nat.le_of_lt_succ (mem_range.mp hi))) h.symm

theorem mixed_sum (hk : k ≤ t) (hu : ∀ i ≤ k, Level i (u i))
    (hg : ∀ i ≤ t, Level i (g i)) (hs : ∑ i ∈ range (t+1), g i = z) :
    ∑ i ∈ range (k+1), mixed u g i =
      ((∑ i ∈ range (k+1), u i) ⬝ᵥ z)/((Fintype.card α).choose t : ℝ) := by
  rw [sum_dotProduct]
  simp only [mixed,div_eq_mul_inv,sum_mul]
  apply sum_congr rfl
  intro i hi
  have h := Nat.le_of_lt_succ (mem_range.mp hi)
  rw [dot_cross hg hs (hu i h) (h.trans hk)]

theorem mixed_disjoint (hk : k ≤ t) (hu : ∀ i ≤ k, Level i (u i))
    (hg : ∀ i ≤ t, Level i (g i)) (hs : ∑ i ∈ range (t+1), g i = z)
    (hd : ∀ A B : Rank α t, Disjoint A.val B.val →
      (∑ i ∈ range (k+1), u i) A * z B = 0) :
    ∑ j ∈ range (k+1), ((-1 : ℝ)^j * ratio (Fintype.card α) t j) * mixed u g j = 0 := by

  let U := ∑ i ∈ range (k+1), u i
  have e : z ⬝ᵥ (disj α t *ᵥ U) = 0 := by
    unfold dotProduct
    apply sum_eq_zero
    intro A _
    rw [mulVec,dotProduct,mul_sum]
    apply sum_eq_zero
    intro B _
    simp only [disj,of_apply]
    split
    · next h =>
        rw [one_mul,mul_comm]
        apply hd
        apply Disjoint.symm
        exact h.symm
    simp
  unfold U at e
  rw [mulVec_sum,dotProduct_sum] at e
  rw [← zero_div (((Fintype.card α-t).choose t : ℝ) * (Fintype.card α).choose t),
    ← e,div_eq_mul_inv,sum_mul]
  apply sum_congr rfl
  intro j hj
  have h := Nat.le_of_lt_succ (mem_range.mp hj)
  rw [(hu j h).eigen (h.trans hk),dotProduct_smul,dotProduct_comm z,dot_cross hg hs (hu j h) (h.trans hk)]
  unfold ratio mixed
  simp only [smul_eq_mul,_root_.mul_inv_rev]
  ring

end FranklWang.Slice
