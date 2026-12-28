module

public import Joined.ChainStepWitness
public import Joined.FrozenRankTestNest
public import Joined.PrivateFirstStopMass

@[expose] public section

open Finset Window
open scoped BigOperators

namespace WindowRanks

theorem private_rank_mean_mem_unit {a : Parameters} {b : Split a} {M : ℕ} {L : ℤ}
    (f : PrivateRankTests b M L) (hf : f.Valid) (i : ℤ) (X : Row a.n) :
    private_rank_mean f i X ∈ Set.Icc 0 1 := by
  unfold private_rank_mean
  refine ⟨sum_nonneg fun u _ => mul_nonneg (hf.1 u) (by split_ifs <;> norm_num),?_⟩
  apply le_trans (sum_le_sum (fun u _ => mul_le_of_le_one_right (hf.1 u) (by split_ifs <;> norm_num)))
  exact (hf.2.1).le

/-- At a fixed observed row and a selected outside label, replacing it
by an unused inside label gives the test at the next rank. The accepted
private choices for this next row are among the choices at the current row. -/
theorem private_rank_mean_advance_le {a : Parameters} {b : Split a} {M : ℕ} {L : ℤ}
    (f : PrivateRankTests b M L) (hf : f.Valid) (hm : b.m ≤ a.n)
    (i : ℤ) (hi : -(M : ℤ) ≤ i) (hi' : i < M)
    (U : Row b.m) (V : Row b.N)
    (hU : (U.card : ℤ) = (b.K : ℤ)+i) (hV : (V.card : ℤ) = (b.g : ℤ)-i)
    (x : Fin b.m) (hx : x ∉ U) (y : Fin b.N) (hy : y ∈ V) :
    private_rank_mean f (i+1) (rankPairRow b hm (insert x U,V.erase y)) ≤
      private_rank_mean f i (rankPairRow b hm (U,V)) := by
  classical
  unfold private_rank_mean
  apply sum_le_sum
  intro u _
  let A := insert x U
  let B := V.erase y
  have hA : (A.card : ℤ) = (b.K : ℤ)+(i+1) := by
    rw [card_insert_of_notMem hx,Nat.cast_add,Nat.cast_one,hU]
    ring
  have hVB := card_erase_add_one hy
  have hVB' : (B.card : ℤ)+1 = V.card := by exact_mod_cast hVB
  have hB : (B.card : ℤ) = (b.g : ℤ)-(i+1) := by omega
  let P j (X : Row a.n) : ℝ := if f.test u j X then 1 else 0
  have h := chain_insert_across_parts hm M L P (hf.2.2 u) (i+1) (by omega) (by omega)
    A B hA hB x y (mem_insert_self _ _) (notMem_erase _ _)
  rw [show i+1-1 = i by omega,show A.erase x = U from erase_insert hx,
    show insert y B = V from insert_erase hy] at h
  unfold rankPairRow
  rw [rank_pair_inside_eq,rank_pair_outside_eq]
  exact mul_le_mul_of_nonneg_left h (hf.1 u)

/-- The next-label first-stop kernel is a bounded function of the
unused inside label; the outside label is uniformly erased. -/
theorem first_stop_label_kernel_mem_unit {a : Parameters} {b : Split a} {M : ℕ} {L : ℤ}
    (f : PrivateRankTests b M L) (hf : f.Valid) (hm : b.m ≤ a.n)
    (i : ℤ) (hi : -(M : ℤ) ≤ i) (hi' : i < M)
    (U : Row b.m) (V : Row b.N)
    (hU : (U.card : ℤ) = (b.K : ℤ)+i) (hV : (V.card : ℤ) = (b.g : ℤ)-i)
    (x : Fin b.m) (hx : x ∉ U) :
    (Finset.expect V (fun y : Fin b.N => private_rank_mean f i (rankPairRow b hm (U,V)) -
      private_rank_mean f (i+1) (rankPairRow b hm (insert x U,V.erase y)))) ∈ Set.Icc 0 1 := by
  have H (y : Fin b.N) (hy : y ∈ V) :
      private_rank_mean f i (rankPairRow b hm (U,V)) -
        private_rank_mean f (i+1) (rankPairRow b hm (insert x U,V.erase y)) ∈ Set.Icc 0 1 := by
    have h₁ := private_rank_mean_advance_le f hf hm i hi hi' U V hU hV x hx y hy
    have h₂ := (private_rank_mean_mem_unit f hf (i+1) (rankPairRow b hm (insert x U,V.erase y))).1
    have h₃ := (private_rank_mean_mem_unit f hf i (rankPairRow b hm (U,V))).2
    exact ⟨sub_nonneg.mpr h₁,by linarith⟩
  refine ⟨expect_nonneg (fun y hy => (H y hy).1),?_⟩
  by_cases hV : V.Nonempty
  · rw [← expect_const hV (1 : ℝ)]
    exact expect_le_expect (fun y hy => (H y hy).2)
  · rw [not_nonempty_iff_eq_empty.mp hV,expect_empty]
    norm_num


/-- The next-label kernel remains bounded at the upper end of the
clip, where the next passing probability is identically zero. -/
theorem first_stop_label_kernel_mem_unit_closed {a : Parameters} {b : Split a} {M : ℕ} {L : ℤ}
    (f : PrivateRankTests b M L) (hf : f.Valid) (hm : b.m ≤ a.n)
    (i : ℤ) (hi : -(M : ℤ) ≤ i) (hi' : i ≤ M)
    (U : Row b.m) (V : Row b.N)
    (hU : (U.card : ℤ) = (b.K : ℤ)+i) (hV : (V.card : ℤ) = (b.g : ℤ)-i)
    (x : Fin b.m) (hx : x ∉ U) :
    (Finset.expect V (fun y : Fin b.N => private_rank_mean f i (rankPairRow b hm (U,V)) -
      private_rank_mean f (i+1) (rankPairRow b hm (insert x U,V.erase y)))) ∈ Set.Icc 0 1 := by
  by_cases h : i < M
  · exact first_stop_label_kernel_mem_unit f hf hm i hi h U V hU hV x hx
  · have hAbove (W : Row a.n) : private_rank_mean f (i+1) W = 0 := by
      unfold private_rank_mean
      apply sum_eq_zero
      intro u _
      have hL : L ≤ M := (hf.2.2 u).2.2.2.2.2.2.2.1
      have hF := (hf.2.2 u).2.2.2.2.2.2.2.2.2.2.1 (i+1) (by omega) W
      dsimp only at hF
      rw [hF,mul_zero]
    simp only [hAbove,sub_zero]
    by_cases hV : V.Nonempty
    · rw [expect_const hV]
      exact private_rank_mean_mem_unit f hf i _
    · rw [not_nonempty_iff_eq_empty.mp hV,expect_empty]
      exact ⟨le_rfl,zero_le_one⟩

end WindowRanks
