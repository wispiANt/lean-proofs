module

public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
public import Mathlib.Topology.MetricSpace.PiNat
public import Joined.Tree.ClipDiagonal
public import Joined.Tree.RepartitionBootstrap

@[expose] public section

open Filter Set
open scoped Topology

namespace WindowTree

/-- All fixed cutoff ranks converge along one common subsequence.
This keeps every fixed descendant count available for the
polynomial bootstrap. -/
theorem repartition_rank_subsequence (d : ℕ → ℕ → ℝ)
    (hd : ∀ n k, d n k ∈ Set.Icc 0 1) :
    ∃ f : ℕ → ℕ, StrictMono f ∧ ∃ u : ℕ → ℝ,
      (∀ k, u k ∈ Set.Icc 0 1) ∧ ∀ k, Tendsto (fun n => d (f n) k) atTop (𝓝 (u k)) := by
  let S : Set (ℕ → ℝ) := {x | ∀ k, x k ∈ Icc (0 : ℝ) 1}
  have hs : IsCompact S := isCompact_pi_infinite (s := fun _ : ℕ => Icc (0 : ℝ) 1) (fun _ => isCompact_Icc)
  obtain ⟨u,hu,f,hf,ht⟩ := hs.isSeqCompact (fun n : ℕ => show d n ∈ S from hd n)
  exact ⟨f,hf,u,hu,fun k => tendsto_pi_nhds.mp ht k⟩

end WindowTree
