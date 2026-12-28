module

public import Joined.TripleParentBridge
public import Joined.TripleUniformCost

@[expose] public section

open Finset
open scoped NNReal BigOperators
namespace Window.Pairs
set_option maxHeartbeats 1200000

def TripleDraws {α β : Type*} [Fintype α] [Fintype β]
    (A C : Finset α) (B D : Finset β) (l h : ℤ) (c : α → ℝ) (d : β → ℝ)
    (P T K a b₁ b₂ τ τ₁ τ₂ : ℝ) : Prop :=
  let e (z : ℤ) := P/P^2 + (1/P+(1+z.natAbs)/P^2)*P/P
  (∀ z ∈ Icc (l+l) (h+h), TripleSampleScale univ univ c d ((A.card:ℤ)+C.card+z).toNat
    ((B.card:ℤ)+D.card-z).toNat A.card B.card a 1 P T (K*e z) τ) ∧
  TripleSampleScale univ univ c d (Fintype.card α-A.card) (Fintype.card β-B.card)
    C.card D.card 1 b₁ P T (K/P) τ₁ ∧
  TripleSampleScale univ univ c d (Fintype.card α-C.card) (Fintype.card β-D.card)
    A.card B.card 1 b₂ P T (K/P) τ₂

theorem triple_uniform_merger (L T M η K : ℝ) (hL : 0 ≤ L) (hT : 0 ≤ T)
    (hM : 1 ≤ M) (hη : 0 < η) (hK : 0 ≤ K) :
    ∃ W : ℝ, 0 ≤ W ∧ ∀ (p₁ p₂ : ℝ≥0) (a N H₀ : ℝ)
    (_ : 1 ≤ a) (_ : a ≤ 2) (_ : 0 ≤ H₀) (_ : H₀ ≤ M) (_ : N ≤ M) (_ : N*H₀ ≤ M)
    (_ : p₁ + (p₂:ℝ) ≤ T)
    {α β : Type} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (A C : Finset α) (B D : Finset β) (l h : ℤ) (hl : l ≤ 0) (hh : 0 ≤ h)
    (f g : ℤ → Finset α → Finset β → Bool) (hac : Disjoint A C) (hbd₀ : Disjoint B D)
    (hf : TrialRankTest l h A B f) (hg : TrialRankTest l h C D g)
    (c : α → ℝ) (d : β → ℝ) (hc : ∑ x : α, c x = 0) (hd : ∑ y : β, d y = 0)
    (hbc : ∀ x, |c x| ≤ L) (hbd : ∀ y, |d y| ≤ L)
    (P R : ℝ) (hP : 1 ≤ P) (hR : 1 ≤ R)
    (n₁ n₂ : ℕ)
    (ha : TripleMargins (Fintype.card α) n₁ A.card C.card l h η P)
    (hb : TripleMargins (Fintype.card β) n₂ B.card D.card (-h) (-l) η P)
    (hmom : 2^16 * (trialCutoffAverage A B l h f (fun x => (x.natAbs : ℝ)^16) +
      trialCutoffAverage C D l h g (fun x => (x.natAbs : ℝ)^16)) ≤ R^4*P^16)
    (b₁ b₂ τ τ₁ τ₂ : ℝ) (_ : N = Real.sqrt (1+p₁*τ^2))
    (_ : TripleDraws A C B D l h c d P T K a b₁ b₂ τ τ₁ τ₂)
    (truth : ℤ → TrialOrders α β → Bool) (w₁ w₂ : ℝ → ℝ),
    let Z := Icc (l+l) (h+h)
    let s (z : ℤ) := (A.card : ℤ)+C.card+z
    let t (z : ℤ) := (B.card : ℤ)+D.card-z
    let parent (z) (p : TrialOrders α β) :=
      H₀ * Real.exp (-((p₂:ℝ)*(trialAggregateScore c d P (s z) (t z) p)^2)/2)
    let u₁ : ℝ × ℝ := (a-1,1)
    let v₁ : ℝ × ℝ := (-1,1)
    (∀ z ∈ Z, ∀ p : TrialOrders α β, TrialPartition A C B D l h z f g
      ((trialFront α (s z)).map p.1.toEmbedding) ((trialFront β (t z)).map p.2.toEmbedding) →
      truth z p = true) →
    (∀ x, gaussianMean τ₁ (fun z => tripleProductWeight p₁ p₂ (N*H₀) u₁ v₁ x (-b₁*x+z)) = w₁ x) →
    (∀ x, gaussianMean τ₂ (fun z => tripleProductWeight p₁ p₂ (N*H₀) v₁ u₁ x (-b₂*x+z)) = w₂ x) →
    tripleRow A B l h f c d P w₁ + tripleRow C D l h g c d P w₂ - W*R^2 ≤
    ∑ z ∈ Z, 𝔼 p, parent z p * ((if truth z p then 1 else 0) - baseline z) := by
  obtain ⟨F,G,hF,hG,hmerge⟩ := triple_merger L T M hL hT hM
  obtain ⟨W,hW,hcost⟩ := triple_uniform_cost L T M η F G K hL hT hM hη hF.le hG.le hK
  refine ⟨W,hW,?_⟩
  intro p₁ p₂ a N H₀ ha₁ ha₂ hH hHM hNM hNH hq α β _ _ _ _ A C B D l h hl hh f g
    hac hbd₀ hf hg c d hc hd hbc hbd P R hP hR n₁ n₂ ha hb hmom b₁ b₂ τ τ₁ τ₂ hn
    hs truth w₁ w₂ Z s t parent u₁ v₁ htruth he₁ he₂
  have hp : 0 < P := by linarith
  have hN : 0 ≤ N := hn.symm ▸ Real.sqrt_nonneg _
  have hq' : p₁*(a-1)^2 + (p₂:ℝ) ≤ T := by
    have hx : (a-1)^2 ≤ 1 := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_left hx p₁.coe_nonneg]
  have hw := hcost p₁ p₂ a N H₀ R P ha₁ ha₂ hN hNM hH hHM hNH hq hR hP
  have hm := hmerge p₁ p₂ a N H₀ hH hNM hNH hq hq' A C B D l h hl hh f g hac hbd₀ hf hg
    c d hc hd hbc hbd P η R hP hη hR n₁ n₂ ha hb hmom (1/P) K b₁ b₂ τ τ₁ τ₂ (by positivity)
    hK hn truth htruth hs.1 hs.2.1 hs.2.2
  rw [← funext he₁,← funext he₂]
  exact (sub_le_sub_left hw _).trans hm

end Window.Pairs
