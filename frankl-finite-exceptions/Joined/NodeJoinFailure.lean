module

public import Joined.NodeClippedPass
public import Joined.NodeFirstFailure
public import Joined.NodeUpperFailure
public import Joined.Tree.FirstGroup

@[expose] public section

open Window WindowTree
open Finset
open scoped NNReal BigOperators
namespace Window.Pairs
set_option maxHeartbeats 1200000

theorem node_join_failure {n a b : ℕ} (I : Row n) (c : Fin n → ℝ) (K g L M q J : ℕ)
    (h₀ δ ε P : ℝ) (D : Family n) (X Y : Row n)
    (hq : 2 ≤ q) (ht : (a < q ∧ b < q ∧ a+b ≤ q+2) ∨ (q ≤ a ∧ q ≤ b))
    (hab : a ≤ 4*b) (hba : b ≤ 4*a)
    (hm : M = 10*q*L) (hk : M ≤ K) (hP : 0 ≤ P) (he : 0 ≤ ε) (hed : ε ≤ δ/(100*q))
    (hd : Disjoint X Y)
    (hX : X.card = a*(K+g) ∧ (X ∩ I).card ∈ Icc (a*(K-M)) (a*(K+L)))
    (hY : Y.card = b*(K+g) ∧ (Y ∩ I).card ∈ Icc (b*(K-M)) (b*(K+L)))
    (hx : nodePass I c K g L M q J h₀ δ ε P D a X)
    (hy : nodePass I c K g L M q J h₀ δ ε P D b Y)
    (hf : ¬ nodePass I c K g L M q J h₀ δ ε P D (a+b) (X ∪ Y)) :
    q ≤ a+b ∧ (((a+b:ℕ)*δ*P/(4*q) ≤ nodeResidual I c K (a+b) h₀ (X ∪ Y) ∧
      nodeResidual I c K (a+b) h₀ (X ∪ Y) < (a+b:ℕ)*δ*P) ∨
    (((X ∪ Y) ∩ I).card:ℝ) - (a+b:ℕ)*K ≤ -((a+b:ℕ):ℝ)*L) := by
  rcases ht with ⟨ha,hb,hs⟩|⟨ha,hb⟩
  · have h := clippedPartition_merge hd
      (node_clipped_pass I c K g L M q J h₀ δ ε P D X ha hX.1 (mem_Icc.mp hX.2).1 hx)
      (node_clipped_pass I c K g L M q J h₀ δ ε P D Y hb hY.1 (mem_Icc.mp hY.2).1 hy)
    have ht : q ≤ a+b := le_of_not_gt fun hl => hf (Or.inr (by simpa only [ite_eq_left hl] using h))
    exact ⟨ht,node_first_failure I c K g L M q J h₀ δ ε P D _ hq ht hs hm hk hP he hed h hf⟩
  · exact ⟨by omega,node_upper_failure I c K g L M q J h₀ δ ε P D X Y hq ha hb hab hba hm hk
      hP he hed hd (mem_Icc.mp hX.2).2 (mem_Icc.mp hY.2).2 hx hy hf⟩

end Window.Pairs
