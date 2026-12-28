module

public import Joined.ClippedCutoff

@[expose] public section

open Finset

namespace WindowRanks

/-- At a fixed aggregate rank, a passing feasible split exists iff
the partner passes at the last feasible first-row success. -/
theorem frozen_trial_iff_exists_split (lo hi z : ℤ) (P Q : ℤ → Prop)
    (hQ : ∀ j k, z-hi ≤ j → j ≤ k → k ≤ z-lo → Q k → Q j) :
    let i := clippedCutoff (lo-1) hi P
    (lo ≤ i ∧ Q (z-i)) ↔ ∃ s ∈ Icc lo hi, P s ∧ Q (z-s) := by
  classical
  intro i
  let A := insert (lo-1) ((Ioc (lo-1) hi).filter P)
  have hA : A.Nonempty := ⟨lo-1,mem_insert_self _ _⟩
  have hiA : i ∈ A := max'_mem A hA
  constructor
  · rintro ⟨hLo,hPass⟩
    rcases mem_insert.mp hiA with he | he
    · omega
    · obtain ⟨hI,hP⟩ := mem_filter.mp he
      exact ⟨i,mem_Icc.mpr ⟨hLo,(mem_Ioc.mp hI).2⟩,hP,hPass⟩
  · rintro ⟨s,hs,hP,hPass⟩
    obtain ⟨hs₁,hs₂⟩ := mem_Icc.mp hs
    have hsA : s ∈ A := mem_insert_of_mem (mem_filter.mpr ⟨mem_Ioc.mpr ⟨by omega,hs₂⟩,hP⟩)
    have hsi : s ≤ i := le_max' A s hsA
    have hiHi := (clippedCutoff_bounds (lo-1) hi (by omega) P).2
    exact ⟨hs₁.trans hsi, hQ (z-i) (z-s) (by omega) (by omega) (by omega) hPass⟩

/-- The frozen aggregate trial is symmetric under reading the opposite
row first, for nested tests on their respective opposite-end chains. -/
theorem frozen_trials_reverse (lo hi z : ℤ) (P Q : ℤ → Prop)
    (hP : ∀ i k, lo ≤ i → i ≤ k → k ≤ hi → P k → P i)
    (hQ : ∀ j k, z-hi ≤ j → j ≤ k → k ≤ z-lo → Q k → Q j) :
    let i := clippedCutoff (lo-1) hi P
    let j := clippedCutoff (z-hi-1) (z-lo) Q
    (lo ≤ i ∧ Q (z-i)) ↔ (z-hi ≤ j ∧ P (z-j)) := by
  intro i j
  have hP' : ∀ s t, z-(z-lo) ≤ s → s ≤ t → t ≤ z-(z-hi) → P t → P s := by
    intro s t hs hst ht hpt
    exact hP s t (by omega) hst (by omega) hpt
  have H₁ : (lo ≤ i ∧ Q (z-i)) ↔ ∃ s ∈ Icc lo hi, P s ∧ Q (z-s) :=
    frozen_trial_iff_exists_split lo hi z P Q hQ
  have H₂ : (z-hi ≤ j ∧ P (z-j)) ↔ ∃ s ∈ Icc (z-hi) (z-lo), Q s ∧ P (z-s) :=
    frozen_trial_iff_exists_split (z-hi) (z-lo) z Q P hP'
  rw [H₁,H₂]
  constructor
  · rintro ⟨s,hs,hsP,hsQ⟩
    obtain ⟨hs₁,hs₂⟩ := mem_Icc.mp hs
    exact ⟨z-s,mem_Icc.mpr ⟨by omega,by omega⟩,hsQ,by simpa using hsP⟩
  · rintro ⟨t,ht,htQ,htP⟩
    obtain ⟨ht₁,ht₂⟩ := mem_Icc.mp ht
    exact ⟨z-t,mem_Icc.mpr ⟨by omega,by omega⟩,htP,by simpa using htQ⟩

end WindowRanks
