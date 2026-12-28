module

public import Joined.TripleMarginReads
public import Joined.TripleParentLaw
public import Joined.TriplePartitionRank

@[expose] public section

open Finset
open scoped NNReal BigOperators
namespace Window.Pairs
set_option maxHeartbeats 1200000

theorem triple_partition_law {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] (A C : Finset α) (B D : Finset β)
    (l h : ℤ) (hl : l ≤ 0) (hh : 0 ≤ h) (n₁ n₂ : ℕ) (η P : ℝ)
    (ha : TripleMargins (Fintype.card α) n₁ A.card C.card l h η P)
    (hb : TripleMargins (Fintype.card β) n₂ B.card D.card (-h) (-l) η P)
    (hac : Disjoint A C) (hbd : Disjoint B D)
    (f g : ℤ → Finset α → Finset β → Bool) (hf : TrialRankTest l h A B f)
    (hg : TrialRankTest l h C D g) :
    let j := triplePartitionTest A C B D l h f g
    let s (z : ℤ) := (A.card : ℤ)+C.card+z
    let t (z : ℤ) := (B.card : ℤ)+D.card-z
    TrialRankTest (l+l) (h+h) (A ∪ C) (B ∪ D) j ∧
    TrialReadFits (A ∪ C) (B ∪ D) (l+l) (h+h) (Fintype.card α) (Fintype.card β) ∧
    (∑ z ∈ Icc (l+l) (h+h), 𝔼 p : TrialOrders α β,
      ((if j z ((trialFront α (s z)).map p.1.toEmbedding)
        ((trialFront β (t z)).map p.2.toEmbedding) then (1:ℝ) else 0) - baseline z)) =
      trialCutoffAverage (A ∪ C) (B ∪ D) (l+l) (h+h) j (fun i => (i:ℝ)) := by
  intro j s t
  have fit := (triple_margin_reads A C B D l h hl hh n₁ n₂ η P ha hb).2
  have hl' := add_nonpos hl hl
  have hh' := add_nonneg hh hh
  have hj := triple_partition_rank A C B D l h hl hh
    (fit 0 (mem_Icc.mpr ⟨hl',hh'⟩)).1.1 (fit 0 (mem_Icc.mpr ⟨hl',hh'⟩)).2.1.1 hac hbd f g hf hg
  have hfit : TrialReadFits (A ∪ C) (B ∪ D) (l+l) (h+h) (Fintype.card α) (Fintype.card β) := by
    have h₁ := (fit (l+l) (left_mem_Icc.mpr (hl'.trans hh'))).1
    have h₂ := (fit (h+h) (right_mem_Icc.mpr (hl'.trans hh'))).1
    simp only [TrialReadFits,card_union_of_disjoint hac,card_union_of_disjoint hbd,Nat.cast_add] at *
    omega
  refine ⟨hj,hfit,?_⟩
  have he := triple_parent_law (A ∪ C) (B ∪ D) (l+l) (h+h) _ _ hl' hh' hfit j hj (fun _ _ => 1)
  simpa only [s,t,trialCutoffAverage,trialSigned,Int.cast_zero,zero_add,Int.cast_sub,Int.cast_one,
    sub_sub_cancel,mul_one,one_mul,card_union_of_disjoint hac,card_union_of_disjoint hbd,Nat.cast_add] using he

end Window.Pairs
