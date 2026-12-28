module

public import Joined.ArtificialSuccess
public import Joined.NodePartitionSums

@[expose] public section

open Window WindowTree
open Finset
open scoped NNReal BigOperators
namespace Window.Pairs
set_option maxHeartbeats 1200000

theorem node_first_failure {n b : ℕ} (I : Row n) (c : Fin n → ℝ) (K g L M q J : ℕ)
    (h₀ δ ε P : ℝ) (D : Family n) (X : Row n)
    (hq : 2 ≤ q) (hb : q ≤ b) (hs : b ≤ q+2) (hm : M = 10*q*L) (hk : M ≤ K)
    (hP : 0 ≤ P) (he : 0 ≤ ε) (hed : ε ≤ δ/(100*q))
    (hx : clippedPartition (modifiedRows I c K h₀ δ ε P D) I b (K+g) (K-M) (K+L) X)
    (hf : ¬ nodePass I c K g L M q J h₀ δ ε P D b X) :
    (b*δ*P/(4*q) ≤ nodeResidual I c K b h₀ X ∧ nodeResidual I c K b h₀ X < b*δ*P) ∨
    ((X ∩ I).card:ℝ) - b*K ≤ -(b:ℝ)*L := by
  obtain ⟨R,hu,hd,hp⟩ := hx
  have hh := node_partition_sums I c K h₀ X R hu hd
  simp only [nodePass, ite_eq_right (not_lt.mpr hb), not_or, not_le] at hf
  let z (i : Fin b) := ((R i ∩ I).card:ℝ) - K
  let r (i : Fin b) := nodeResidual I c K 1 h₀ (R i)
  let good (i : Fin b) := R i ∈ D ∧ -ε*P ≤ r i
  have hn : ¬ ∀ i ∈ univ, good i := by
    intro h
    apply hf.2.2
    refine ⟨R,R,?_,fun _ _ h => hd h,?_,by simp⟩
    · intro x
      rw [← hu]
      simp
    · intro i
      exact ⟨⟨(hp i).1,(hp i).2.2.1,(h i (mem_univ _)).2⟩,(h i (mem_univ _)).1,rfl⟩
  have hz (i : Fin b) (_ : i ∈ univ) : z i ≤ L := by
    unfold z
    have h := (hp i).2.2.1
    exact sub_le_iff_le_add.mpr (by rw [add_comm]; exact_mod_cast h)
  have ha (i : Fin b) (_ : i ∈ univ) : z i ≤ -(10*(q:ℝ)*L) ∨ δ*P ≤ r i ∨ good i := by
    rcases (hp i).2.2.2 with h|h
    · left
      unfold z
      rw [h,Nat.cast_sub hk,hm]
      push_cast
      linarith
    · right
      exact (mem_filter.mp h).2
  have h := artificial_success_first_group univ q δ ε P L z r good
    (by exact_mod_cast hq) (by simp; exact_mod_cast hs) hP (by positivity) he hed hz ha
    (fun _ _ h => h.2) hn (by simpa [r,hh.1] using hf.2.1)
  simp only [r,z,hh.1,hh.2,card_univ,Fintype.card_fin] at h
  exact h.imp_right And.right

end Window.Pairs
