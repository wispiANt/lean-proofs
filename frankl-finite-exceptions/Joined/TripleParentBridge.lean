module

public import Joined.TripleParentLaw
public import Joined.TripleSplitSum

@[expose] public section

open Finset
open scoped NNReal BigOperators
namespace Window.Pairs
set_option maxHeartbeats 1200000

noncomputable def tripleRow {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] (A : Finset α) (B : Finset β) (l h : ℤ)
    (f : ℤ → Finset α → Finset β → Bool) (c : α → ℝ) (d : β → ℝ) (P : ℝ) (w : ℝ → ℝ) :=
  LastTools.smean univ A.card fun Y => LastTools.smean univ B.card fun U =>
    trialConditionalCutoff l h f (fun i => (i:ℝ)) Y U * w (trialPartScore c d P Y U)

theorem triple_parent_bridge (p : ℝ≥0) (N : ℝ) (hN : 0 ≤ N)
    {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (A C : Finset α) (B D : Finset β) (l h s t : ℤ) (hl : l ≤ 0) (hh : 0 ≤ h)
    (f : ℤ → Finset α → Finset β → Bool) (htest : TrialRankTest l h A B f)
    (c : α → ℝ) (d : β → ℝ) (hc : ∑ x, c x = 0) (hd : ∑ y, d y = 0)
    (L : ℝ) (hL : 0 ≤ L) (hbc : ∀ x, |c x| ≤ L) (hbd : ∀ y, |d y| ≤ L)
    (P η S R : ℝ) (hP : 1 ≤ P) (hη : 0 < η) (hS : 1 ≤ S) (hR : 1 ≤ R)
    (hf : trialCutoffAverage A B l h f (fun x => (x.natAbs : ℝ)^16) ≤ R^4*S^16)
    (n₁ n₂ : ℕ) (hfit : TrialReadFits A B l h s t)
    (layout : TripleLayout A C B D l h n₁ n₂ η P) :
    let w (x : ℝ) := N * Real.exp (-((p:ℝ)*x^2)/2)
    let Z := 2*(p:ℝ)
    let H := N*(1+Z)
    let Y (i) (o : TrialOrders α β) := (trialFront α (A.card+i)).map o.1.toEmbedding
    let U (i) (o : TrialOrders α β) := (trialFront β (B.card-i)).map o.2.toEmbedding
    |(∑ i ∈ Icc l h, 𝔼 o : TrialOrders α β, w (trialAggregateScore c d P (A.card+i) (B.card-i) o) *
        trialSigned f i (Y i o) (U i o)) - tripleRow A B l h f c d P w| ≤
      (8*L*H/η + 4*(N*Z)*L^2 + 800*N/η^2 + 10*L*H/η) * (64*R*S^2/P^2) := by
  intro w Z H Y U
  choose X hX hread using trial_read_cutoff A B true l h s t (hl.trans hh) hfit f htest
  have ht := triple_parent_law A B l h s t hl hh hfit f htest (fun Y U => w (trialPartScore c d P Y U))
  dsimp only at ht
  unfold trialAggregateScore Y U
  rw [ht]
  exact triple_parent_transport p N hN A C B D true l h s t hl hh f X c d hc hd L hL hbc hbd
    P η S R hP hη hS hR hf n₁ n₂ hfit (fun o => ⟨hX o,hread o⟩) layout

end Window.Pairs
