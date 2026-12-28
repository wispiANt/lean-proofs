module

public import Joined.PairFieldHistoryDrift

@[expose] public section

open Finset Window WindowRanks
open scoped BigOperators

namespace WindowTree

/-- Bounded tests of the central partner, including the real and
imaginary parts of a Fourier phase, have the avoiding-field drift
in both directions of the private continuation. -/
theorem curvature_central_partner_phase_drift {a : Parameters} {b : Split a} {M : ℕ}
    (hm : b.m ≤ a.n) (hKM : 6*(M+1) ≤ b.K) (hgM : 6*(M+1) ≤ b.g)
    (hKi : 9*b.K ≤ b.m) (hgi : 9*b.g ≤ b.N)
    (i : ℤ) (hi : |i| ≤ (M : ℤ)) (q : Row a.n → ℝ) (hq : ∀ X, |q X| ≤ 1) :
    let F : HiddenField a := ⟨.avoids,b.K,b.g,q,0⟩
    let C := (∑' h : ℕ, (2*(h : ℝ))*(Real.sqrt (3/4))^h) / (((min b.K b.g : ℕ) : ℝ)/2)
    (𝔼 e : ChainOrders b, |finiteHistoryAverage (fun _ => 1)
      (fun p : ChainOrders b => F.value b ((chainOfOrders p).row (i-1))-F.value b ((chainOfOrders p).row i))
      (backwardChainHistory i) e|) ≤ C ∧
    (𝔼 e : ChainOrders b, |finiteHistoryAverage (fun _ => 1)
      (fun p : ChainOrders b => F.value b ((chainOfOrders p).row (i+1))-F.value b ((chainOfOrders p).row i))
      (forwardChainHistory i) e|) ≤ C := by
  intro F C
  let s := (((min b.K b.g : ℕ) : ℝ)/2)
  have hI := pair_hidden_field_part_room b.m b.K M hKM hKi i 0 0 hi (by simp) (by simp)
  have hO := pair_hidden_field_part_room b.N b.g M hgM hgi (-i) 0 0
    (by rwa [abs_neg]) (by simp) (by simp)
  dsimp only at hI hO
  simp only [add_zero,← sub_eq_add_neg,sub_neg_eq_add] at hI hO
  obtain ⟨_,hCardI,_,hAvoidI,_,hAfitI,hHalfI,_,hArhoI⟩ := hI
  obtain ⟨_,hCardO,_,hAvoidO,_,hAfitO,hHalfO,_,hArhoO⟩ := hO
  have hi' := abs_le.mp hi
  have hPosI : 0 < (b.K : ℤ)+i := by omega
  have hPosO : 0 < (b.g : ℤ)-i := by omega
  have hRoomI : (b.K : ℤ)+i < b.m := by omega
  have hRoomO : (b.g : ℤ)-i < b.N := by omega
  have hS : 0 < s := div_pos (by exact_mod_cast (show 0 < min b.K b.g by omega)) (by norm_num)
  have hSi : s ≤ ((b.K : ℤ)+i).toNat :=
    (div_le_div_of_nonneg_right (by exact_mod_cast min_le_left b.K b.g) (by norm_num)).trans hHalfI
  have hSo : s ≤ ((b.g : ℤ)-i).toNat :=
    (div_le_div_of_nonneg_right (by exact_mod_cast min_le_right b.K b.g) (by norm_num)).trans hHalfO
  have hρ : (3/4 : ℝ) ∈ Set.Ico 0 1 := by constructor <;> norm_num
  exact hidden_history_uniform_abs_bound hm F i hPosI hRoomI hPosO hRoomO hAvoidI hAvoidO
    (3/4 : ℝ) hρ hq s hS ⟨hSi,hCardI⟩ ⟨hSo,hCardO⟩ ⟨hAfitI,hArhoI⟩ ⟨hAfitO,hArhoO⟩

end WindowTree
