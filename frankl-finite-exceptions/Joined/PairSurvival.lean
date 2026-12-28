module

public import Joined.TrialAggregatePair
public import Joined.TrialMarginReads
public import Joined.TriplePartitionRank

@[expose] public section

open Finset
open scoped NNReal BigOperators
namespace Window.Pairs
set_option maxHeartbeats 1200000

noncomputable def pairSurvival {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] (A C : Finset α) (B D : Finset β)
    (l h : ℤ) (f g : ℤ → Finset α → Finset β → Bool) (i : ℤ) : ℝ≥0 :=
  let z := max (l+l) (min i (h+h))
  (trialAtRank (A ∪ C) (B ∪ D) z (trialPartitionBit A C B D l h z f g)).toNNReal

theorem pair_survival {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] (A C : Finset α) (B D : Finset β)
    (l h : ℤ) (hl : l ≤ 0) (hh : 0 ≤ h) (n₁ n₂ : ℕ) (η P : ℝ)
    (ha : TrialMargins (Fintype.card α) n₁ A.card C.card l h η P)
    (hb : TrialMargins (Fintype.card β) n₂ B.card D.card (-h) (-l) η P)
    (hac : Disjoint A C) (hbd : Disjoint B D)
    (f g : ℤ → Finset α → Finset β → Bool) (hf : TrialRankTest l h A B f)
    (hg : TrialRankTest l h C D g) :
    let upper := pairSurvival A C B D l h f g
    let s (z : ℤ) := (A.card : ℤ)+C.card+z
    let t (z : ℤ) := (B.card : ℤ)+D.card-z
    (∃ X : TrialOrders α β → ℤ, TrialReads (A ∪ C) (B ∪ D) true (l+l) (h+h)
      (Fintype.card α) (Fintype.card β) (triplePartitionTest A C B D l h f g) X ∧
      ∀ z ∈ Icc (l+l) (h+h), (𝔼 p, if z ≤ X p then (1:ℝ) else 0) = upper z) ∧
    Antitone upper ∧ ∀ z ∈ Icc (l+l) (h+h),
      (𝔼 p : TrialOrders α β, trialPartitionBit A C B D l h z f g
        ((trialFront α (s z)).map p.1.toEmbedding)
        ((trialFront β (t z)).map p.2.toEmbedding)) = upper z := by
  classical
  intro upper s t
  have hl' := add_nonpos hl hl
  have hh' := add_nonneg hh hh
  have fit := (trial_margin_reads A C B D l h hl hh n₁ n₂ η P ha hb).2
  have hj := triple_partition_rank A C B D l h hl hh
    (fit 0 (mem_Icc.mpr ⟨hl',hh'⟩)).1.1 (fit 0 (mem_Icc.mpr ⟨hl',hh'⟩)).2.1.1 hac hbd f g hf hg
  have hfit : TrialReadFits (A ∪ C) (B ∪ D) (l+l) (h+h) (Fintype.card α) (Fintype.card β) := by
    have h₁ := (fit (l+l) (left_mem_Icc.mpr (hl'.trans hh'))).1
    have h₂ := (fit (h+h) (right_mem_Icc.mpr (hl'.trans hh'))).1
    simp only [TrialReadFits,card_union_of_disjoint hac,card_union_of_disjoint hbd,Nat.cast_add] at *
    omega
  choose X hx hr using trial_read_cutoff _ _ true _ _ _ _ (hl'.trans hh') hfit _ hj
  let H (z : ℤ) (p : TrialOrders α β) := trialPartitionBit A C B D l h z f g
    ((trialFront α (s z)).map p.1.toEmbedding) ((trialFront β (t z)).map p.2.toEmbedding)
  have hh₀ (z) (hz : z ∈ Icc (l+l) (h+h)) :
      (𝔼 p, H z p) = trialAtRank (A ∪ C) (B ∪ D) z (trialPartitionBit A C B D l h z f g) := by
    rw [← trial_read_marginal _ _ true _ _ _ _ hfit z hz]
    simp only [H,s,t,trialRead,trialSegment,↓reduceIte,card_union_of_disjoint hac,
      card_union_of_disjoint hbd,Nat.cast_add]
  have he (z) (hz : z ∈ Icc (l+l) (h+h)) (p) : H z p = if z ≤ X p then 1 else 0 := by
    have ht := hr p z hz
    simp only [triplePartitionTest,trialRead,trialSegment,↓reduceIte,card_union_of_disjoint hac,
      card_union_of_disjoint hbd,Nat.cast_add,decide_eq_true_eq] at ht
    simp only [H,s,t,trialPartitionBit,ht]
  have eqn (i) (hi : i ∈ Icc (l+l) (h+h)) : (𝔼 p, H i p) = upper i := by
    have he' : 0 ≤ 𝔼 p, H i p := expect_nonneg fun p _ => by rw [he _ hi]; split <;> norm_num
    unfold upper pairSurvival
    dsimp only
    rw [show max (l+l) (min i (h+h)) = i by rw [mem_Icc] at hi; omega,← hh₀ i hi,
      Real.coe_toNNReal _ he']
  refine ⟨⟨X,fun p => ⟨hx p,hr p⟩,?_⟩,?_,eqn⟩
  · intro z hz
    simpa only [he z hz] using eqn z hz
  · intro i j hij
    let z (i : ℤ) := max (l+l) (min i (h+h))
    have hz (i) : z i ∈ Icc (l+l) (h+h) := by unfold z; rw [mem_Icc]; omega
    apply Real.toNNReal_mono
    rw [← hh₀ _ (hz j),← hh₀ _ (hz i)]
    apply expect_le_expect
    intro p _
    rw [he _ (hz j),he _ (hz i)]
    unfold z
    split_ifs <;> first | omega | norm_num


end Window.Pairs
