module

public import Joined.TripleRowWeights
public import Joined.TripleUniformBridge
public import Joined.TripleUniformMerger
public import Joined.TripleWeightBounds

@[expose] public section

open Finset
open scoped NNReal BigOperators
namespace Window.Pairs
set_option maxHeartbeats 1200000

private theorem combine_rows {x y z m n s W V R : ℝ}
    (hi : x+y-W*R^2 ≤ m) (hb : m-V*R^2 ≤ n)
    (ho : n+z-W*R^2 ≤ s) : x+y+z-(2*W+V)*R^2 ≤ s := by
  linarith

set_option maxHeartbeats 3500000
theorem triple_two_mergers (L T η K d₀ : ℝ) (hL : 0 ≤ L) (hd₀ : 0 < d₀)
    (hT : 10*d₀ ≤ T) (hη : 0 < η) (hK : 0 ≤ K) :
    ∃ W : ℝ, 0 ≤ W ∧ ∀ {α β : Type} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (A C E : Finset α) (B D F : Finset β) (l h : ℤ) (_ : l ≤ 0) (_ : 0 ≤ h)
    (f g j k : ℤ → Finset α → Finset β → Bool)
    (_ : Disjoint A C) (_ : Disjoint B D) (_ : Disjoint (A ∪ C) E) (_ : Disjoint (B ∪ D) F)
    (_ : TrialRankTest l h A B f) (_ : TrialRankTest l h C D g)
    (_ : TrialRankTest (l+l) (h+h) (A ∪ C) (B ∪ D) j)
    (_ : TrialRankTest (l+l) (h+h) E F k)
    (c : α → ℝ) (d : β → ℝ) (_ : ∑ x, c x = 0) (_ : ∑ y, d y = 0)
    (_ : ∀ x, |c x| ≤ L) (_ : ∀ y, |d y| ≤ L)
    (P R : ℝ) (_ : 1 ≤ P) (_ : 1 ≤ R) (n₁ n₂ n₃ n₄ : ℕ)
    (_ : TripleMargins (Fintype.card α) n₁ A.card C.card l h η P)
    (_ : TripleMargins (Fintype.card β) n₂ B.card D.card (-h) (-l) η P)
    (_ : TripleMargins (Fintype.card α) n₃ (A ∪ C).card E.card (l+l) (h+h) η P)
    (_ : TripleMargins (Fintype.card β) n₄ (B ∪ D).card F.card (-(h+h)) (-(l+l)) η P)
    (a : ℝ) (v : ℝ≥0) (_ : 0 ≤ a) (_ : a ≤ 1/2) (_ : d₀*(v:ℝ) ≤ 1/32)
    (truth : ℤ → TrialOrders α β → Bool),
    let Z := Icc ((l+l)+(l+l)) ((h+h)+(h+h))
    let s (z : ℤ) := ((A ∪ C).card : ℤ)+E.card+z
    let t (z : ℤ) := ((B ∪ D).card : ℤ)+F.card-z
    let σ := (1+a)*(1-2*a)*(v:ℝ)
    let ψ (i : ℤ) := (i.natAbs : ℝ)^16
    let row := normalizedTilt d₀ v
    2^16*(trialCutoffAverage A B l h f ψ + trialCutoffAverage C D l h g ψ) ≤ R^4*P^16 →
    2^16*(trialCutoffAverage (A ∪ C) (B ∪ D) (l+l) (h+h) j ψ +
      trialCutoffAverage E F (l+l) (h+h) k ψ) ≤ R^4*P^16 →
    (∀ z ∈ Icc (l+l) (h+h), ∀ X U, TrialPartition A C B D l h z f g X U → j z X U = true) →
    (∀ z ∈ Z, ∀ p : TrialOrders α β, TrialPartition (A ∪ C) E (B ∪ D) F (l+l) (h+h) z j k
      ((trialFront α (s z)).map p.1.toEmbedding) ((trialFront β (t z)).map p.2.toEmbedding) →
      truth z p = true) →
    TripleDraws A C B D l h c d P T K 2 a a (Real.sqrt (2*(1+a)*(v:ℝ)))
      (Real.sqrt ((1-a^2)*(v:ℝ))) (Real.sqrt ((1-a^2)*(v:ℝ))) →
    TripleDraws (A ∪ C) E (B ∪ D) F (l+l) (h+h) c d P T K (3/2) (a/(1-a)) (2*a)
      (Real.sqrt (3/2*(1+a)*(v:ℝ))) (Real.sqrt (σ/(1-a))) (Real.sqrt (2*σ)) →
    tripleRow A B l h f c d P row + tripleRow C D l h g c d P row +
      tripleRow E F (l+l) (h+h) k c d P row - W*R^2 ≤
    ∑ z ∈ Z, 𝔼 p, ((if truth z p then (1:ℝ) else 0) - baseline z) := by
  have ht : 0 ≤ T := by linarith
  obtain ⟨W,hW,merge⟩ := triple_uniform_merger L T 2 η K hL ht (by norm_num) hη hK
  obtain ⟨V,hV,bridge⟩ := triple_uniform_bridge L T η hL ht hη
  refine ⟨2*W+V,by positivity,?_⟩
  intro α β _ _ _ _ A C E B D F l h hl hh f g j k hac hbd hae hbf hf hg hj hk c d
    hc hd hbc hbd' P R hP hR n₁ n₂ n₃ n₄ ma mb mc md a v ha ha' hv truth Z s t σ ψ row
    hm₁ hm₂ hpart htruth hs₁ hs₂
  let X := A ∪ C
  let U := B ∪ D
  let L₀ := 1+a
  let D₀ := tripleStrength a d₀ v
  let N := 1+D₀*L₀*(v : ℝ)
  let p := D₀/2
  let q := 2*D₀/3
  let J := 1+q*(σ/(1-a))
  let u := q*(L₀/(2*(1-a)))^2/J
  let H := Real.sqrt (N/J)
  let w (x : ℝ) := H * Real.exp (-(u*x^2)/2)
  obtain ⟨hden,hp,hq,hu,hpu,hqt,hn,hH,hnH,hnp,hnq⟩ := triple_weight_bounds a d₀ v ha ha' hd₀ hv
  change 0 ≤ p at hp
  change 0 ≤ q at hq
  change 0 ≤ u at hu
  change p+u ≤ 10*d₀ at hpu
  change q ≤ 10*d₀ at hqt
  obtain ⟨h₁,h₂,h₃,h₄⟩ := triple_row_weights a d₀ v ha ha' hd₀ hden
  have hl' := add_nonpos hl hl
  have hh' := add_nonneg hh hh
  have hu' : (u.toNNReal:ℝ) ≤ T := by rw [Real.coe_toNNReal _ hu]; linarith
  have ho := merge q.toNNReal 0 (3/2) (Real.sqrt N) 1 (by norm_num) (by norm_num)
    zero_le_one (by norm_num) hn (by rw [mul_one]; exact hn)
    (by rw [Real.coe_toNNReal _ hq,NNReal.coe_zero,add_zero]; exact hqt.trans hT)
    X E U F (l+l) (h+h) hl' hh' j k hae hbf hj hk c d hc hd hbc hbd' P R hP hR n₃ n₄ mc md
    hm₂ _ _ _ _ _ hnq hs₂ truth w row htruth
    (by rw [mul_one,show (3:ℝ)/2-1=1/2 by norm_num]; exact h₁)
    (by rw [mul_one,show (3:ℝ)/2-1=1/2 by norm_num]; exact h₂)
  simp only [NNReal.coe_zero,zero_mul,neg_zero,zero_div,Real.exp_zero,one_mul] at ho
  have hfit := (triple_margin_reads X E U F (l+l) (h+h) hl' hh' n₃ n₄ η P mc md).2
    0 (mem_Icc.mpr ⟨add_nonpos hl' hl',add_nonneg hh' hh'⟩)
  have hj₀ := trial_cutoff_nonneg X U (l+l) (h+h) _ _ hl' hh' hfit.1 j hj
  have hk₀ := trial_cutoff_nonneg E F (l+l) (h+h) _ _ hl' hh' hfit.2.1 k hk
  have hmj : trialCutoffAverage X U (l+l) (h+h) j ψ ≤ R^4*P^16 := by
    unfold X U ψ at *
    linarith only [hj₀,hk₀,hm₂]
  have hb := bridge u.toNNReal H (Real.sqrt_nonneg _) hH hu' X E U F (l+l) (h+h) hl' hh'
    j hj c d hc hd hbc hbd' P R hP hR n₃ n₄ mc md hmj
  let pair (z : ℤ) (o : TrialOrders α β) := j z
    ((trialFront α (X.card+z)).map o.1.toEmbedding) ((trialFront β (U.card-z)).map o.2.toEmbedding)
  have hX : (X.card:ℤ) = (A.card:ℤ)+C.card := by
    unfold X; rw [card_union_of_disjoint hac,Nat.cast_add]
  have hU : (U.card:ℤ) = (B.card:ℤ)+D.card := by
    unfold U; rw [card_union_of_disjoint hbd,Nat.cast_add]
  have hi := merge p.toNNReal u.toNNReal 2 (Real.sqrt N) H (by norm_num) le_rfl
    (Real.sqrt_nonneg _) hH hn hnH
    (by rw [Real.coe_toNNReal _ hp,Real.coe_toNNReal _ hu]; exact hpu.trans hT)
    A C B D l h hl hh f g hac hbd hf hg c d hc hd hbc hbd' P R hP hR n₁ n₂ ma mb
    hm₁ _ _ _ _ _ hnp hs₁ pair row row
    (by intro z hz o h; unfold pair; rw [hX,hU]; exact hpart z hz _ _ h)
    (by rw [show (2:ℝ)-1=1 by norm_num]; exact h₃)
    (by rw [show (2:ℝ)-1=1 by norm_num]; exact h₄)
  simp only [Real.coe_toNNReal _ hu,hX,hU,trialSigned] at hb
  simp only [Real.coe_toNNReal _ hu,pair,hX,hU] at hi
  exact combine_rows hi hb ho

end Window.Pairs
