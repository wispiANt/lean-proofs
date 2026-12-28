module

public import Joined.TriplePartitionLaw
public import Joined.TripleTwoMergers

@[expose] public section

open Finset
open scoped NNReal BigOperators
namespace Window.Pairs
set_option maxHeartbeats 1200000

theorem triple_partition_mean (L T η K d₀ : ℝ) (hL : 0 ≤ L) (hd₀ : 0 < d₀)
    (hT : 10*d₀ ≤ T) (hη : 0 < η) (hK : 0 ≤ K) :
    ∃ W : ℝ, 0 ≤ W ∧ ∀ {α β : Type} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (A C E : Finset α) (B D F : Finset β) (l h : ℤ) (_ : l ≤ 0) (_ : 0 ≤ h)
    (f g k : ℤ → Finset α → Finset β → Bool)
    (_ : Disjoint A C) (_ : Disjoint B D) (_ : Disjoint (A ∪ C) E) (_ : Disjoint (B ∪ D) F)
    (_ : TrialRankTest l h A B f) (_ : TrialRankTest l h C D g)
    (_ : TrialRankTest (l+l) (h+h) E F k)
    (c : α → ℝ) (d : β → ℝ) (_ : ∑ x, c x = 0) (_ : ∑ y, d y = 0)
    (_ : ∀ x, |c x| ≤ L) (_ : ∀ y, |d y| ≤ L)
    (P R : ℝ) (_ : 1 ≤ P) (_ : 1 ≤ R) (n₁ n₂ n₃ n₄ : ℕ)
    (_ : TripleMargins (Fintype.card α) n₁ A.card C.card l h η P)
    (_ : TripleMargins (Fintype.card β) n₂ B.card D.card (-h) (-l) η P)
    (_ : TripleMargins (Fintype.card α) n₃ (A ∪ C).card E.card (l+l) (h+h) η P)
    (_ : TripleMargins (Fintype.card β) n₄ (B ∪ D).card F.card (-(h+h)) (-(l+l)) η P)
    (a : ℝ) (v : ℝ≥0) (_ : 0 ≤ a) (_ : a ≤ 1/2) (_ : d₀*(v:ℝ) ≤ 1/32),
    let j := triplePartitionTest A C B D l h f g
    let b := triplePartitionTest (A ∪ C) E (B ∪ D) F (l+l) (h+h) j k
    let σ := (1+a)*(1-2*a)*(v:ℝ)
    let ψ (i : ℤ) := (i.natAbs : ℝ)^16
    let row := normalizedTilt d₀ v
    2^16*(trialCutoffAverage A B l h f ψ + trialCutoffAverage C D l h g ψ) ≤ R^4*P^16 →
    2^16*(trialCutoffAverage (A ∪ C) (B ∪ D) (l+l) (h+h) j ψ +
      trialCutoffAverage E F (l+l) (h+h) k ψ) ≤ R^4*P^16 →
    TripleDraws A C B D l h c d P T K 2 a a (Real.sqrt (2*(1+a)*(v:ℝ)))
      (Real.sqrt ((1-a^2)*(v:ℝ))) (Real.sqrt ((1-a^2)*(v:ℝ))) →
    TripleDraws (A ∪ C) E (B ∪ D) F (l+l) (h+h) c d P T K (3/2) (a/(1-a)) (2*a)
      (Real.sqrt (3/2*(1+a)*(v:ℝ))) (Real.sqrt (σ/(1-a))) (Real.sqrt (2*σ)) →
    tripleRow A B l h f c d P row + tripleRow C D l h g c d P row +
      tripleRow E F (l+l) (h+h) k c d P row - W*R^2 ≤
    trialCutoffAverage ((A ∪ C) ∪ E) ((B ∪ D) ∪ F) ((l+l)+(l+l)) ((h+h)+(h+h)) b
      (fun i => (i:ℝ)) := by
  classical
  obtain ⟨W,hW,merge⟩ := triple_two_mergers L T η K d₀ hL hd₀ hT hη hK
  refine ⟨W,hW,?_⟩
  intro α β _ _ _ _ A C E B D F l h hl hh f g k hac hbd hae hbf hf hg hk c d
    hc hd hbc hbd' P R hP hR n₁ n₂ n₃ n₄ ma mb mc md a v ha ha' hv j b σ ψ row hm₁ hm₂ hs₁ hs₂
  have hj := (triple_partition_law A C B D l h hl hh n₁ n₂ η P ma mb hac hbd f g hf hg).1
  have hb := (triple_partition_law (A ∪ C) E (B ∪ D) F (l+l) (h+h) (add_nonpos hl hl)
    (add_nonneg hh hh) n₃ n₄ η P mc md hae hbf j k hj hk).2.2
  let truth (z : ℤ) (o : TrialOrders α β) := b z
    ((trialFront α ((A ∪ C).card+E.card+z)).map o.1.toEmbedding)
    ((trialFront β (((B ∪ D).card:ℤ)+F.card-z)).map o.2.toEmbedding)
  refine le_trans ?_ hb.le
  exact merge A C E B D F l h hl hh f g j k hac hbd hae hbf hf hg hj hk c d hc hd hbc hbd'
    P R hP hR n₁ n₂ n₃ n₄ ma mb mc md a v ha ha' hv truth hm₁ hm₂
    (fun _ _ _ _ h => decide_eq_true h) (fun _ _ _ h => decide_eq_true h) hs₁ hs₂

end Window.Pairs
