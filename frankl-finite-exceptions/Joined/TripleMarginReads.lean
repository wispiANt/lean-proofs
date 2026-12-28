module

public import Joined.TrialSplitLaws
public import Joined.TripleLayout
public import Joined.TripleMarginBand

@[expose] public section

open Finset
open scoped NNReal BigOperators
namespace Window.Pairs
set_option maxHeartbeats 1200000

theorem triple_margin_reads {α β : Type*} [Fintype α] [Fintype β]
    (A C : Finset α) (B D : Finset β) (l h : ℤ) (hl : l ≤ 0) (hh : 0 ≤ h)
    (n₁ n₂ : ℕ) (η P : ℝ)
    (ha : TripleMargins (Fintype.card α) n₁ A.card C.card l h η P)
    (hb : TripleMargins (Fintype.card β) n₂ B.card D.card (-h) (-l) η P) :
    TripleLayout A C B D l h n₁ n₂ η P ∧
    ∀ z ∈ Icc (l+l) (h+h),
    let s := (A.card : ℤ)+C.card+z
    let t := (B.card : ℤ)+D.card-z
    TrialReadFits A B l h s t ∧ TrialReadFits C D l h s t ∧
    ∀ i ∈ Icc l h, (η*P)^2 ≤ (((A.card : ℤ)+i).toNat : ℝ) ∧
      (η*P)^2 ≤ (((D.card : ℤ)-(z-i)).toNat : ℝ) := by
  constructor
  · intro i hi j hj
    rw [mem_Icc] at hi hj
    constructor
    · apply triple_margin_band _ _ _ _ l h _ _ hl hh ha <;> rw [mem_Icc] <;> omega
    · rw [sub_eq_add_neg,sub_eq_add_neg]
      apply triple_margin_band _ _ _ _ (-h) (-l) _ _ (by omega) (by omega) hb <;>
        rw [mem_Icc] <;> omega
  intro z hz s t
  rw [mem_Icc] at hz
  obtain ⟨hm,hn,he,h₁,h₂,h₃,h₄⟩ := ha
  obtain ⟨hm',hn',he',h₅,h₆,h₇,h₈⟩ := hb
  refine ⟨?_,?_,?_⟩
  · unfold TrialReadFits s t
    repeat' constructor <;> omega
  · unfold TrialReadFits s t
    repeat' constructor <;> omega
  · intro i hi
    rw [mem_Icc] at hi
    exact ⟨he.trans (Nat.cast_le.mpr (by omega)),he'.trans (Nat.cast_le.mpr (by omega))⟩

end Window.Pairs
