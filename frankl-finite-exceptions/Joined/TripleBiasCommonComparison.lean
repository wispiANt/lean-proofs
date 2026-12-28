module

public import Joined.TripleBiasDesignComparison
public import Joined.TripleClipLaw
public import Joined.TripleDesignSizes
public import Joined.TripleDesignVariance
public import Joined.TripleExtendLaw
public import Joined.TripleGroupDraws
public import Joined.TripleNestedScore
public import Joined.TriplePartitionMean
public import Joined.TriplePartitionMoment

@[expose] public section

open Finset
open scoped NNReal BigOperators
namespace Window.Pairs
set_option maxHeartbeats 3500000

theorem triple_bias_common_comparison (L J d₀ : ℝ) (hL : 0 ≤ L) (hJ : 1 ≤ J) (hd₀ : 0 < d₀) :
    ∃ W M : ℝ, 0 ≤ W ∧ 1 ≤ M ∧ ∀ {α β : Type} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (A C E : Finset α) (B D F : Finset β) (l h : ℤ) (_ : l ≤ 0) (_ : 0 ≤ h)
    (f g k : ℤ → Finset α → Finset β → Bool)
    (_ : Disjoint A C) (_ : Disjoint B D) (_ : Disjoint (A ∪ C) E) (_ : Disjoint (B ∪ D) F)
    (_ : TrialRankTest l h A B f) (_ : TrialRankTest l h C D g)
    (_ : TrialRankTest l h E F k)
    (c : α → ℝ) (d : β → ℝ) (_ : ∑ x, c x = 0) (_ : ∑ y, d y = 0)
    (_ : ∀ x, |c x| ≤ L) (_ : ∀ y, |d y| ≤ L)
    (r t u P : ℝ) (v : ℝ≥0)
    (_ : TripleDesignSizes (Fintype.card α) A.card C.card E.card l h r t P J)
    (_ : TripleDesignSizes (Fintype.card β) B.card D.card F.card (-h) (-l) r u P J)
    (_ : (v:ℝ) = (1-1/r)*((∑ x, c x^2)+(∑ y, d y^2))/(r*P^2))
    (_ : d₀*(v:ℝ) ≤ 1/32)
    (_ : l+3*h ≤ 0) (e : ℝ) (_ : TripleResidualFloor A B l h f c d P e)
    (_ : TripleResidualFloor C D l h g c d P e)
    (_ : TripleResidualFloor E F l h k c d P e),
    let j := triplePartitionTest A C B D l h f g
    let b := triplePartitionTest (A ∪ C) E (B ∪ D) F (l+l) (h+h) j (tripleExtend l h k)
    let ψ (i : ℤ) := (i.natAbs : ℝ)^16
    let row := normalizedTilt d₀ v
    let m := trialCutoffAverage A B l h f ψ + trialCutoffAverage C D l h g ψ +
      trialCutoffAverage E F l h k ψ + Real.exp (6*e)*P^16
    let result := trialCutoffAverage ((A ∪ C) ∪ E) ((B ∪ D) ∪ F) (l+l+l) (h+h+h) b
    TrialRankTest (l+l+l) (h+h+h) ((A ∪ C) ∪ E) ((B ∪ D) ∪ F) b ∧
    result ψ ≤ M*(P^16+m) ∧
    tripleRow A B l h f c d P row + tripleRow C D l h g c d P row +
      tripleRow E F l h k c d P row - W*(1+m/P^16) ≤ result (fun i => (i:ℝ)) := by
  obtain ⟨W,M,hW,hM,cmp⟩ := triple_bias_design_comparison L J d₀ hL hJ hd₀
  refine ⟨W,M,hW,hM,?_⟩
  intro α β _ _ _ _ A C E B D F l h hl hh f g k hac hbd hae hbf hf hg hk c d hc hd hbc hbd'
    r t u P v hx hy hv hsmall hclip e ff fg fk j b ψ row m result
  obtain ⟨hk',fk'⟩ := triple_extend_test E F l h hl hh k hk c d P e fk
  obtain ⟨_,_,_,_,_,n₁,ma,mc⟩ := triple_design_sizes _ _ _ _ _ _ _ _ _ _ hx
  obtain ⟨_,_,_,_,_,n₂,mb,md⟩ := triple_design_sizes _ _ _ _ _ _ _ _ _ _ hy
  rw [← card_union_of_disjoint hac] at mc
  rw [← card_union_of_disjoint hbd,← neg_add,← neg_add] at md
  have hj := (triple_partition_law A C B D l h hl hh n₁ n₂ _ _ ma mb hac hbd f g hf hg).1
  obtain ⟨ht,he⟩ := triple_clip_law (A ∪ C) E (B ∪ D) F l h hl hh n₁ n₂ _ _ mc md hae hbf j k hj hk hk'
  obtain ⟨hψ,hw⟩ := triple_extend_law E F l h hl hh k ψ c d P row
  have H := cmp A C E B D F l h hl hh f g _ hac hbd hae hbf hf hg hk' c d hc hd hbc hbd'
    r t u P v hx hy hv hsmall hclip e ff fg fk'
  refine ⟨ht,?_⟩
  unfold result m
  rw [← he,← he,← hψ,← hw]
  exact H

end Window.Pairs
