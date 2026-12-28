module

public import Joined.FrozenPairSymmetry

@[expose] public section

open Finset

namespace WindowRanks

open Classical in
/-- A midpoint split controls both tails of the actual frozen trial.
Success somewhere forces at least one midpoint test to pass, and
both midpoint passes imply success somewhere. -/
theorem frozen_trial_midpoint_sandwich (lo hi z s : ℤ) (P Q : ℤ → Prop)
    (hs : s ∈ Icc lo hi)
    (hP : ∀ i k, lo ≤ i → i ≤ k → k ≤ hi → P k → P i)
    (hQ : ∀ j k, z-hi ≤ j → j ≤ k → k ≤ z-lo → Q k → Q j) :
    let i := clippedCutoff (lo-1) hi P
    let A := lo ≤ i ∧ Q (z-i)
    (P s ∧ Q (z-s) → A) ∧ (A → P s ∨ Q (z-s)) := by
  intro i A
  have hA : A ↔ ∃ j ∈ Icc lo hi, P j ∧ Q (z-j) :=
    frozen_trial_iff_exists_split lo hi z P Q hQ
  constructor
  · intro h
    exact hA.mpr ⟨s,hs,h⟩
  · intro h
    obtain ⟨j,hj,hjP,hjQ⟩ := hA.mp h
    obtain ⟨hs₁,hs₂⟩ := mem_Icc.mp hs
    obtain ⟨hj₁,hj₂⟩ := mem_Icc.mp hj
    by_cases hj' : s ≤ j
    · exact Or.inl (hP _ _ hs₁ hj' hj₂ hjP)
    · exact Or.inr (hQ _ _ (by omega) (by omega) (by omega) hjQ)

open Classical in
/-- The midpoint split gives numerical upper bounds for both the
conditional passing probability and its complement. -/
theorem frozen_trial_midpoint_indicators (lo hi z s : ℤ) (P Q : ℤ → Prop)
    (hs : s ∈ Icc lo hi)
    (hP : ∀ i k, lo ≤ i → i ≤ k → k ≤ hi → P k → P i)
    (hQ : ∀ j k, z-hi ≤ j → j ≤ k → k ≤ z-lo → Q k → Q j) :
    let i := clippedCutoff (lo-1) hi P
    let A := lo ≤ i ∧ Q (z-i)
    ((if A then (1 : ℝ) else 0) ≤ (if P s then 1 else 0)+(if Q (z-s) then 1 else 0)) ∧
    ((if A then (0 : ℝ) else 1) ≤ (if P s then 0 else 1)+(if Q (z-s) then 0 else 1)) := by
  intro i A
  obtain ⟨hp,hq⟩ := frozen_trial_midpoint_sandwich lo hi z s P Q hs hP hQ
  by_cases hA : A <;> by_cases hL : P s <;> by_cases hR : Q (z-s) <;>
    simp only [hA,hL,hR,if_true,if_false] <;> norm_num
  · exact (hq hA).elim (False.elim ∘ hL) (False.elim ∘ hR)
  · exact hA (hp ⟨hL,hR⟩)

end WindowRanks
