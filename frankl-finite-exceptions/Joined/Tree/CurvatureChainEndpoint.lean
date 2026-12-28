module

public import Joined.ForwardChainHistory
public import Joined.Tree.CurvatureEndpointPath

@[expose] public section

open Finset Window WindowRanks
open scoped BigOperators

namespace WindowTree

/-- Pair a bounded test of one endpoint with the change along an
actual rank interval. Either direction uses its own exposed history. -/
theorem curvature_chain_endpoint_pairing {a : Parameters} {b : Split a} {M : ℕ}
    (hm : b.m ≤ a.n) (hI : b.K+M ≤ b.m) (hO : b.g+M ≤ b.N)
    (F X : Row a.n → ℝ) (B : ℝ) (hB : 0 ≤ B) (hF : ∀ s, |F s| ≤ 1)
    (hForward : ∀ i ∈ Ico (-(M : ℤ)) (M : ℤ),
      (𝔼 o : ChainOrders b, |finiteHistoryAverage (fun _ => 1)
        (fun p => X ((chainOfOrders p).row (i+1))-X ((chainOfOrders p).row i)) (forwardChainHistory i) o|) ≤ B)
    (hBackward : ∀ i ∈ Ioc (-(M : ℤ)) (M : ℤ),
      (𝔼 o : ChainOrders b, |finiteHistoryAverage (fun _ => 1)
        (fun p => X ((chainOfOrders p).row (i-1))-X ((chainOfOrders p).row i)) (backwardChainHistory i) o|) ≤ B)
    (i j : ℤ) (hi : |i| ≤ (M : ℤ)) (hj : |j| ≤ (M : ℤ)) :
    |𝔼 o : ChainOrders b, F ((chainOfOrders o).row i)*
      (X ((chainOfOrders o).row j)-X ((chainOfOrders o).row i))| ≤ (j-i).natAbs*B := by
  obtain ⟨hi₁,hi₂⟩ := abs_le.mp hi
  obtain ⟨hj₁,hj₂⟩ := abs_le.mp hj
  by_cases hij : i ≤ j
  · let n := (j-i).natAbs
    have hn : (n : ℤ) = j-i := Int.natAbs_of_nonneg (by omega)
    let r (d : ℕ) := i+(d : ℤ)
    have hr₀ : r 0 = i := by simp [r]
    have hrn : r n = j := by dsimp [r]; omega
    have hrs (d : ℕ) : r (d+1) = r d+1 := by simp only [r,Nat.cast_add,Nat.cast_one,add_assoc]
    have h := curvature_endpoint_path_pairing
      (fun (d : ℕ) (p : ChainOrders b) => X ((chainOfOrders p).row (r d)))
      (fun d => forwardChainHistory (b := b) (r d))
      (fun p => F ((chainOfOrders p).row i)) n B hB
      (fun _ => hF _) (fun d hd p q hh => by
        have he : i ≤ r d := by dsimp only [r]; omega
        exact congrArg F (forward_chain_history_row hm i (by omega)
          (forward_chain_history_nested he hh)))
      (fun d hd => by
        have hrd : r d ∈ Ico (-(M : ℤ)) (M : ℤ) := by
          rw [mem_Ico]
          dsimp only [r]
          omega
        simpa only [hrs] using hForward (r d) hrd)
    simpa only [hrn,hr₀] using h
  · let n := (j-i).natAbs
    have hn : (n : ℤ) = i-j := by dsimp only [n]; omega
    let r (d : ℕ) := i-(d : ℤ)
    have hr₀ : r 0 = i := by simp [r]
    have hrn : r n = j := by dsimp [r]; omega
    have hrs (d : ℕ) : r (d+1) = r d-1 := by simp only [r,Nat.cast_add,Nat.cast_one,sub_add_eq_sub_sub]
    have h := curvature_endpoint_path_pairing
      (fun (d : ℕ) (p : ChainOrders b) => X ((chainOfOrders p).row (r d)))
      (fun d => backwardChainHistory (b := b) (r d))
      (fun p => F ((chainOfOrders p).row i)) n B hB
      (fun _ => hF _) (fun d hd p q hh => by
        have he : r d ≤ i := by dsimp only [r]; omega
        exact congrArg F (backward_chain_history_row hm i (by omega)
          (backward_chain_history_nested he hh)))
      (fun d hd => by
        have hrd : r d ∈ Ioc (-(M : ℤ)) (M : ℤ) := by
          rw [mem_Ioc]
          dsimp only [r]
          omega
        simpa only [hrs] using hBackward (r d) hrd)
    simpa only [hrn,hr₀] using h

end WindowTree
