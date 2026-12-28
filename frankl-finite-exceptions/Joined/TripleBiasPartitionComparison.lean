module

public import Joined.TripleBiasBudget
public import Joined.TripleNestedScore
public import Joined.TriplePartitionMean
public import Joined.TriplePartitionMoment

@[expose] public section

open Finset
open scoped NNReal BigOperators
namespace Window.Pairs
set_option maxHeartbeats 3500000

theorem triple_bias_partition_comparison (L T η K d₀ V : ℝ) (hL : 0 ≤ L) (hd₀ : 0 < d₀)
    (hT : 10*d₀ ≤ T) (hη : 0 < η) (hK : 0 ≤ K) (hV : 0 ≤ V) :
    ∃ W M : ℝ, 0 ≤ W ∧ 1 ≤ M ∧ ∀ {α β : Type} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (A C E : Finset α) (B D F : Finset β) (l h : ℤ) (_ : l ≤ 0) (_ : 0 ≤ h)
    (f g k : ℤ → Finset α → Finset β → Bool)
    (_ : Disjoint A C) (_ : Disjoint B D) (_ : Disjoint (A ∪ C) E) (_ : Disjoint (B ∪ D) F)
    (_ : TrialRankTest l h A B f) (_ : TrialRankTest l h C D g)
    (_ : TrialRankTest (l+l) (h+h) E F k)
    (c : α → ℝ) (d : β → ℝ) (_ : ∑ x, c x = 0) (_ : ∑ y, d y = 0)
    (_ : ∀ x, |c x| ≤ L) (_ : ∀ y, |d y| ≤ L)
    (P : ℝ) (_ : 1 ≤ P) (n₁ n₂ n₃ n₄ : ℕ)
    (_ : TripleMargins (Fintype.card α) n₁ A.card C.card l h η P)
    (_ : TripleMargins (Fintype.card β) n₂ B.card D.card (-h) (-l) η P)
    (_ : TripleMargins (Fintype.card α) n₃ (A ∪ C).card E.card (l+l) (h+h) η P)
    (_ : TripleMargins (Fintype.card β) n₄ (B ∪ D).card F.card (-(h+h)) (-(l+l)) η P)
    (a : ℝ) (v : ℝ≥0) (_ : 0 ≤ a) (_ : a ≤ 1/2) (_ : d₀*(v:ℝ) ≤ 1/32)
    (_ : l+3*h ≤ 0) (e : ℝ) (_ : TripleResidualFloor A B l h f c d P e)
    (_ : TripleResidualFloor C D l h g c d P e)
    (_ : TripleResidualFloor E F l (h+h) k c d P e),
    let j := triplePartitionTest A C B D l h f g
    let b := triplePartitionTest (A ∪ C) E (B ∪ D) F (l+l) (h+h) j k
    let σ := (1+a)*(1-2*a)*(v:ℝ)
    let ψ (i : ℤ) := (i.natAbs : ℝ)^16
    let row := normalizedTilt d₀ v
    let m := trialCutoffAverage A B l h f ψ + trialCutoffAverage C D l h g ψ +
      trialCutoffAverage E F (l+l) (h+h) k ψ + Real.exp (6*e)*P^16
    let result := trialCutoffAverage ((A ∪ C) ∪ E) ((B ∪ D) ∪ F) ((l+l)+(l+l)) ((h+h)+(h+h)) b
    let energy (X : Finset α) (U : Finset β) (l h : ℤ) :=
      (((X.card:ℤ)+h).toNat:ℝ)/Fintype.card α * (∑ x, c x^2) +
      (((U.card:ℤ)-l).toNat:ℝ)/Fintype.card β * (∑ y, d y^2)
    energy (A ∪ C) (B ∪ D) (l+l) (h+h) ≤ V*P^2 →
    energy ((A ∪ C) ∪ E) ((B ∪ D) ∪ F) ((l+l)+(l+l)) ((h+h)+(h+h)) ≤ V*P^2 →
    TripleDraws A C B D l h c d P T K 2 a a (Real.sqrt (2*(1+a)*(v:ℝ)))
      (Real.sqrt ((1-a^2)*(v:ℝ))) (Real.sqrt ((1-a^2)*(v:ℝ))) →
    TripleDraws (A ∪ C) E (B ∪ D) F (l+l) (h+h) c d P T K (3/2) (a/(1-a)) (2*a)
      (Real.sqrt (3/2*(1+a)*(v:ℝ))) (Real.sqrt (σ/(1-a))) (Real.sqrt (2*σ)) →
    result ψ ≤ M*(P^16+m) ∧
    tripleRow A B l h f c d P row + tripleRow C D l h g c d P row +
      tripleRow E F (l+l) (h+h) k c d P row - W*(1+m/P^16) ≤ result (fun i => (i:ℝ)) := by
  obtain ⟨M,hM,hbudget⟩ := triple_bias_budget L V
  obtain ⟨W,hW,hmean⟩ := triple_partition_mean L T η K d₀ hL hd₀ hT hη hK
  refine ⟨W*M,M,by positivity,hM,?_⟩
  intro α β _ _ _ _ A C E B D F l h hl hh f g k hac hbd hae hbf hf hg hk c d hc hd hbc hbd'
    P hP n₁ n₂ n₃ n₄ ma mb mc md a v ha ha' hv hclip e ff fg fk j b σ ψ row m result energy
    hv₁ hv₂ hs₁ hs₂
  have hl' := add_nonpos hl hl
  have hh' := add_nonneg hh hh
  have hfit := (triple_margin_reads A C B D l h hl hh n₁ n₂ η P ma mb).2
    0 (mem_Icc.mpr ⟨hl',hh'⟩)
  have hfit' := (triple_margin_reads (A ∪ C) E (B ∪ D) F (l+l) (h+h) hl' hh' n₃ n₄ η P mc md).2
    0 (mem_Icc.mpr ⟨add_nonpos hl' hl',add_nonneg hh' hh'⟩)
  have hj := (triple_partition_law A C B D l h hl hh n₁ n₂ η P ma mb hac hbd f g hf hg).1
  have h₁ := triple_partition_moment A C B D l h hl hh n₁ n₂ η P ma mb hac hbd f g hf hg
    c d hc hd L hL hbc hbd' V (e+e) hP hV hv₁
    (fun i _ hi X U => triple_partition_score A C B D l h f g c d P e e ff fg i (by omega) X U)
  have h₂ := triple_partition_moment (A ∪ C) E (B ∪ D) F (l+l) (h+h) hl' hh' n₃ n₄ η P mc md
    hae hbf j k hj hk c d hc hd L hL hbc hbd' V (3*e) hP hV hv₂
    (fun i _ hi => triple_nested_score A C E B D F l h hclip hh f g k c d P e ff fg fk i hi)
  obtain ⟨ht,R,hR,hm₁,hm₂,hr⟩ := hbudget _ _ _ _ _ P e hP
    (trial_cutoff_nonneg A B l h _ _ hl hh hfit.1 f hf)
    (trial_cutoff_nonneg C D l h _ _ hl hh hfit.2.1 g hg)
    (trial_cutoff_nonneg E F (l+l) (h+h) _ _ hl' hh' hfit'.2.1 k hk) h₁ h₂
  refine ⟨ht,?_⟩
  have hb := hmean A C E B D F l h hl hh f g k hac hbd hae hbf hf hg hk c d hc hd hbc hbd'
    P R hP hR n₁ n₂ n₃ n₄ ma mb mc md a v ha ha' hv hm₁ hm₂ hs₁ hs₂
  rw [mul_assoc W]
  exact (sub_le_sub_left (mul_le_mul_of_nonneg_left hr hW) _).trans hb

end Window.Pairs
