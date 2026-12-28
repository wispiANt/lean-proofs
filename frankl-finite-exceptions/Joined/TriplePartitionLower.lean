module

public import Joined.TripleLowerComparison
public import Joined.TriplePartitionLaw

@[expose] public section

open Finset
open scoped NNReal BigOperators
namespace Window.Pairs
set_option maxHeartbeats 1200000

theorem triple_partition_lower {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] (A C : Finset α) (B D : Finset β)
    (l h : ℤ) (hl : l ≤ 0) (hh : 0 ≤ h) (n₁ n₂ : ℕ) (η P : ℝ)
    (ha : TripleMargins (Fintype.card α) n₁ A.card C.card l h η P)
    (hb : TripleMargins (Fintype.card β) n₂ B.card D.card (-h) (-l) η P)
    (hac : Disjoint A C) (hbd : Disjoint B D)
    (f g : ℤ → Finset α → Finset β → Bool) (hf : TrialRankTest l h A B f)
    (hg : TrialRankTest l h C D g)
    (ψ : ℤ → ℝ) (hm : Antitone ψ) (hψ : ∀ i, 0 ≤ i → ψ i = 0) :
    let j := triplePartitionTest A C B D l h f g
    trialCutoffAverage (A ∪ C) (B ∪ D) (l+l) (h+h) j ψ ≤
      trialCutoffAverage A B l h f (fun i => ψ (i+i)) +
      trialCutoffAverage C D l h g (fun i => ψ (i+i)) := by
  classical
  intro j
  obtain ⟨hj,hfit,_⟩ := triple_partition_law A C B D l h hl hh n₁ n₂ η P ha hb hac hbd f g hf hg
  have fit := (triple_margin_reads A C B D l h hl hh n₁ n₂ η P ha hb).2
  have hl' := add_nonpos hl hl
  have hh' := add_nonneg hh hh
  have hz := mem_Icc.mpr ⟨hl',hh'⟩
  choose Z hZ hread using trial_read_cutoff (A ∪ C) (B ∪ D) true (l+l) (h+h) _ _
    (hl'.trans hh') hfit j hj
  obtain ⟨X,Y,hr⟩ := trial_split_laws A C B D l h hl hh f g hf hg
    (fun i hi => (fit i hi).1) (fun i hi => (fit i hi).2.1)
  have hx (i) (hi : i ∈ Icc (l+l) (h+h)) (w : ℤ → ℝ) :=
    trial_read_law A B true l h _ _ hl hh (fit i hi).1 f (X i)
      (fun o => ((hr i hi).1 o).1) w (fun o => ((hr i hi).1 o).2)
  have hy (i) (hi : i ∈ Icc (l+l) (h+h)) (w : ℤ → ℝ) :=
    trial_read_law C D false l h _ _ hl hh (fit i hi).2.1 g (Y i)
      (fun o => ((hr i hi).2.1 o).1) w (fun o => ((hr i hi).2.1 o).2)
  rw [← trial_read_law _ _ true _ _ _ _ hl' hh' hfit j Z hZ ψ hread,
    ← hx 0 hz,← hy 0 hz,← expect_add_distrib]
  refine triple_lower_comparison l h hl hh Z (X 0) (Y 0) X Y hZ
    (fun o => ((hr 0 hz).1 o).1) (fun o => ((hr 0 hz).2.1 o).1) ?_ ?_ ψ hm hψ
  · intro i hi o ho
    have hi' := Ioc_subset_Icc_self hi
    apply (hread o i hi').mp
    simp only [trialRead,trialSegment,↓reduceIte,card_union_of_disjoint hac,card_union_of_disjoint hbd,
      Nat.cast_add]
    apply decide_eq_true
    apply (hr i hi').2.2.1 o 1
    · refine mem_filter.mpr ⟨mem_univ _,?_⟩
      constructor <;> ext x <;> simp <;> rfl
    · simpa using ho
  · intro i hi w
    have hi' := Ioc_subset_Icc_self hi
    rw [expect_add_distrib,expect_add_distrib,hx i hi',hy i hi',hx 0 hz,hy 0 hz]

end Window.Pairs
