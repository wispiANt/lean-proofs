module

public import Joined.HiddenHistoryUniformBound
public import Joined.PairHiddenFieldRoom

@[expose] public section

open Finset Window
open scoped BigOperators

namespace WindowRanks

noncomputable def pairRankField {a : Parameters} {b : Split a} {M : ℕ} {L : ℤ}
    (f : PrivateRankTests b M L) (mode : HiddenFieldMode) (j : ℤ) : HiddenField a :=
  HiddenFieldMode.rec (motive := fun _ => HiddenField a)
    (pairContainingField f j) (pairAvoidingField f j) mode

/-- Every summand of the pair projection has conditional drift
O(1/min(K,g)) along the actual chain in either reading direction. -/
theorem pair_rank_field_history_drift {a : Parameters} {b : Split a} {M : ℕ} {L : ℤ}
    (f : PrivateRankTests b M L) (hf : f.Valid) (hm : b.m ≤ a.n)
    (hKM : 6*(M+1) ≤ b.K) (hgM : 6*(M+1) ≤ b.g)
    (hKi : 9*b.K ≤ b.m) (hgi : 9*b.g ≤ b.N)
    (mode : HiddenFieldMode) (i j : ℤ)
    (hi : |i| ≤ (M : ℤ))
    (hj : |j| ≤ HiddenFieldMode.rec (motive := fun _ => ℤ) (2*(M : ℤ)) (M : ℤ) mode) :
    let F := pairRankField f mode j
    let C := (∑' h : ℕ, (2*(h : ℝ))*(Real.sqrt (3/4))^h) / (((min b.K b.g : ℕ) : ℝ)/2)
    (𝔼 e : ChainOrders b, |finiteHistoryAverage (fun _ => 1)
      (fun p : ChainOrders b => F.value b ((chainOfOrders p).row (i-1))-F.value b ((chainOfOrders p).row i))
      (backwardChainHistory i) e|) ≤ C ∧
    (𝔼 e : ChainOrders b, |finiteHistoryAverage (fun _ => 1)
      (fun p : ChainOrders b => F.value b ((chainOfOrders p).row (i+1))-F.value b ((chainOfOrders p).row i))
      (forwardChainHistory i) e|) ≤ C := by
  intro F C
  let s := (((min b.K b.g : ℕ) : ℝ)/2)
  let z := match mode with | .contains => j | .avoids => 0
  let q := match mode with | .contains => 0 | .avoids => j
  have hz : |z| ≤ 2*(M : ℤ) := by
    cases mode
    · exact hj
    · dsimp [z]
      positivity
  have hq : |q| ≤ (M : ℤ) := by
    cases mode
    · dsimp [q]
      positivity
    · exact hj
  have hI := pair_hidden_field_part_room b.m b.K M hKM hKi i z q hi hz hq
  have hO := pair_hidden_field_part_room b.N b.g M hgM hgi (-i) (-z) (-q)
    (by rwa [abs_neg]) (by rwa [abs_neg]) (by rwa [abs_neg])
  dsimp only at hI hO
  simp only [← sub_eq_add_neg,sub_neg_eq_add] at hO
  obtain ⟨_,hCardI,hContI,hAvoidI,hCfitI,hAfitI,hHalfI,hCrhoI,hArhoI⟩ := hI
  obtain ⟨_,hCardO,hContO,hAvoidO,hCfitO,hAfitO,hHalfO,hCrhoO,hArhoO⟩ := hO
  have hi' := abs_le.mp hi
  have hPosI : 0 < (b.K : ℤ)+i := by omega
  have hPosO : 0 < (b.g : ℤ)-i := by omega
  have hRoomI : (b.K : ℤ)+i < b.m := by omega
  have hRoomO : (b.g : ℤ)-i < b.N := by omega
  have hS : 0 < s := div_pos (by exact_mod_cast (show 0 < min b.K b.g by omega)) (by norm_num)
  have hSi : s ≤ ((b.K : ℤ)+i).toNat := by
    exact (div_le_div_of_nonneg_right (by exact_mod_cast min_le_left b.K b.g) (by norm_num)).trans hHalfI
  have hSo : s ≤ ((b.g : ℤ)-i).toNat := by
    exact (div_le_div_of_nonneg_right (by exact_mod_cast min_le_right b.K b.g) (by norm_num)).trans hHalfO
  have hρ : (3/4 : ℝ) ∈ Set.Ico 0 1 := by constructor <;> norm_num
  cases mode with
  | contains =>
    have hB (X : Row a.n) : |F.test X| ≤ 1 :=
      (abs_of_nonneg (frozen_aggregate_trial_probability f hf j X).1) ▸
        (frozen_aggregate_trial_probability f hf j X).2
    exact hidden_history_uniform_abs_bound hm F i hPosI hRoomI hPosO hRoomO hContI hContO
      (3/4 : ℝ) hρ hB s hS ⟨hSi,hCardI⟩ ⟨hSo,hCardO⟩ ⟨hCfitI,hCrhoI⟩ ⟨hCfitO,hCrhoO⟩
  | avoids =>
    have hB (X : Row a.n) : |F.test X| ≤ 1 :=
      (abs_of_nonneg (private_rank_mean_mem_unit f hf j X).1) ▸
        (private_rank_mean_mem_unit f hf j X).2
    exact hidden_history_uniform_abs_bound hm F i hPosI hRoomI hPosO hRoomO hAvoidI hAvoidO
      (3/4 : ℝ) hρ hB s hS ⟨hSi,hCardI⟩ ⟨hSo,hCardO⟩ ⟨hAfitI,hArhoI⟩ ⟨hAfitO,hArhoO⟩

end WindowRanks
