module

public import Joined.TrialReadLaw
public import Joined.TripleParentLaw

@[expose] public section

open Finset
open scoped NNReal BigOperators
namespace Window.Pairs
set_option maxHeartbeats 1200000

theorem triple_restrict_law {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] (A : Finset α) (B : Finset β)
    (a b l h s t : ℤ) (ha : a ≤ l) (hb : h ≤ b) (hl : l ≤ 0) (hh : 0 ≤ h)
    (hf : TrialReadFits A B a b s t)
    (f : ℤ → Finset α → Finset β → Bool) (ht : TrialRankTest a b A B f)
    (hbot : ∀ (X : Finset α) (U : Finset β), (X.card:ℤ) = A.card+l → (U.card:ℤ) = B.card-l →
      f l X U = true) (htop : ∀ i, h < i → ∀ X U, f i X U = false) :
    TrialRankTest l h A B f ∧
      ∀ ψ : ℤ → ℝ, trialCutoffAverage A B a b f ψ = trialCutoffAverage A B l h f ψ := by
  have hsub : Icc l h ⊆ Icc a b := by intro i hi; rw [mem_Icc] at hi ⊢; omega
  have hf' : TrialReadFits A B l h s t := by unfold TrialReadFits at *; omega
  refine ⟨⟨hbot,fun i hi j hj => ht.2 i (hsub hi) j (hsub hj)⟩,?_⟩
  choose X hx hr using trial_read_cutoff A B true a b s t (by omega) hf f ht
  have hx' (o) : X o ∈ Icc l h := by
    rw [mem_Icc]
    constructor
    · apply (hr o l (mem_Icc.mpr (by omega))).mp
      apply hbot
      · simp only [trialRead,trialSegment,↓reduceIte,card_map,trialFront]
        unfold TrialReadFits at hf
        rw [trialPrefix_card _ _ (by omega)]
        omega
      · simp only [trialRead,trialSegment,↓reduceIte,card_map,trialFront]
        unfold TrialReadFits at hf
        rw [trialPrefix_card _ _ (by omega)]
        omega
    · by_contra! he
      have ht' := (hr o (X o) (hx o)).mpr le_rfl
      rw [htop _ he] at ht'
      contradiction
  intro ψ
  exact (trial_read_law A B true a b s t (by omega) (by omega) hf f X hx ψ hr).symm.trans
    (trial_read_law A B true l h s t hl hh hf' f X hx' ψ (fun o i hi => hr o i (hsub hi)))

end Window.Pairs
