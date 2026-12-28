module

public import Joined.Long.FreeClip
public import Joined.RankStatements

@[expose] public section

/-! The clips of private rank tests changed: below `-M₁` every row passes and above `L'` none.
The cutoff is clamped to `[-M₁, L']`. This clips the stop of §33.5 and gives the second row of
the trial as much room below as its offsets need. -/

open Finset Window WindowRanks
open scoped BigOperators

namespace WindowLong

variable {a : Parameters} {b : Split a} {M : ℕ} {L : ℤ}

open Classical in
/-- The tests of `f` with passing below `-M₁` and failure above `L'`, as tests with the clips
`M'` and `L'`. -/
noncomputable def reclip (f : PrivateRankTests b M L) (M₁ M' : ℕ) (L' : ℤ) :
    PrivateRankTests b M' L' :=
  ⟨f.count, f.weight, fun u j X => decide (j ≤ -(M₁ : ℤ) ∨ (j ≤ L' ∧ f.test u j X = true))⟩

theorem reclip_test (f : PrivateRankTests b M L) (M₁ M' : ℕ) (L' : ℤ) (u : Fin f.count) (j : ℤ)
    (X : Row a.n) : (reclip f M₁ M' L').test u j X = true ↔
      (j ≤ -(M₁ : ℤ) ∨ (j ≤ L' ∧ f.test u j X = true)) := by
  classical
  unfold reclip; exact decide_eq_true_iff

/-- The tests of `f` are nested along each chain. -/
theorem valid_nested {f : PrivateRankTests b M L} (hf : f.Valid) (u : Fin f.count)
    (o : ChainOrders b) (j : ℤ) (h1 : -(M : ℤ) ≤ j) (h2 : j < M)
    (h : f.test u (j+1) ((chainOfOrders o).row (j+1)) = true) :
    f.test u j ((chainOfOrders o).row j) = true := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, hn⟩ := hf.2.2 u
  have h3 := hn (chainOfOrders o) j h1 h2
  dsimp only at h3
  rw [if_pos h] at h3
  by_contra h4
  rw [if_neg h4] at h3
  norm_num at h3

theorem valid_nested_le {f : PrivateRankTests b M L} (hf : f.Valid) (u : Fin f.count)
    (o : ChainOrders b) {j k : ℤ} (h1 : -(M : ℤ) ≤ j) (hjk : j ≤ k) (h2 : k ≤ L)
    (h : f.test u k ((chainOfOrders o).row k) = true) :
    f.test u j ((chainOfOrders o).row j) = true := by
  have hL : L ≤ M := (hf.2.2 u).2.2.2.2.2.2.2.1
  obtain ⟨n, rfl⟩ := Int.le.dest hjk
  induction n with
  | zero => simpa using h
  | succ n ih =>
    refine ih (by omega) (by push_cast at h2; omega) ?_
    refine valid_nested hf u o _ (by omega) (by push_cast at h2; omega) ?_
    rw [show j + (n:ℤ) + 1 = j + ((n + 1 : ℕ) : ℤ) by push_cast; ring]
    exact h

theorem cutoff_survival {f : PrivateRankTests b M L} (hf : f.Valid) (u : Fin f.count)
    (o : ChainOrders b) {j : ℤ} (h1 : -(M : ℤ) < j) (h2 : j ≤ L) :
    j ≤ f.cutoff o u ↔ f.test u j ((chainOfOrders o).row j) = true :=
  clippedCutoff_survival _ _ j _ h1 h2 fun _ hk hjk h =>
    valid_nested_le hf u o h1.le hjk (mem_Ioc.mp hk).2 h

/-- The cutoff is clamped. -/
theorem reclip_cutoff {f : PrivateRankTests b M L} (hf : f.Valid) {M₁ M' : ℕ} {L' : ℤ}
    (h1 : M₁ ≤ M) (h2 : M₁ ≤ M') (h3 : L' ≤ L) (h4 : -(M₁ : ℤ) ≤ L') (o : ChainOrders b)
    (u : Fin f.count) : (reclip f M₁ M' L').cutoff o u = max (-(M₁ : ℤ)) (min (f.cutoff o u) L') := by
  have pass (j : ℤ) : (reclip f M₁ M' L').test u j ((chainOfOrders o).row j) = true ↔
      (j ≤ -(M₁ : ℤ) ∨ (j ≤ L' ∧ j ≤ f.cutoff o u)) := by
    rw [reclip_test]
    by_cases hj : j ≤ -(M₁ : ℤ)
    · simp [hj]
    · refine or_congr_right (and_congr_right fun hj' => ?_)
      exact (cutoff_survival hf u o (by omega) (by omega)).symm
  have hb := clippedCutoff_bounds (-(M' : ℤ)) L' (by omega) fun j =>
    (reclip f M₁ M' L').test u j ((chainOfOrders o).row j) = true
  refine int_eq_of_thresholds hb ⟨by omega, max_le h4 (min_le_right _ _)⟩ fun j hj hj' => ?_
  have hs := clippedCutoff_survival (-(M' : ℤ)) L' j (fun j =>
    (reclip f M₁ M' L').test u j ((chainOfOrders o).row j) = true) hj hj' fun k hk hjk hp =>
      (pass j).mpr (by have := (pass k).mp hp; omega)
  refine hs.trans ((pass j).trans ?_)
  rw [le_max_iff, le_min_iff]
  constructor
  · rintro (h | h)
    · exact Or.inl h
    · exact Or.inr ⟨h.2, h.1⟩
  · rintro (h | h)
    · exact Or.inl h
    · exact Or.inr ⟨h.2, h.1⟩

theorem reclip_valid {f : PrivateRankTests b M L} (hf : f.Valid) {M₁ M' : ℕ} {L' : ℤ}
    (h1 : M₁ ≤ M) (h2 : M₁ ≤ M') (h3 : L' ≤ L) (h4 : -(M₁ : ℤ) ≤ L') (h5 : L' ≤ M')
    (hK : M' ≤ b.K) (hm : b.K + M' ≤ b.m) (hg : M' ≤ b.g) (hN : b.g + M' ≤ b.N) :
    (reclip f M₁ M' L').Valid := by
  refine ⟨hf.1, hf.2.1, fun u => ?_⟩
  have hle (p q : Prop) [Decidable p] [Decidable q] (h : p → q) :
      (if p then (1:ℝ) else 0) ≤ if q then 1 else 0 := by
    by_cases hp : p
    · rw [if_pos hp, if_pos (h hp)]
    · rw [if_neg hp]; split_ifs <;> norm_num
  obtain ⟨c1, c2, -, -, -, -, -, c8, c9, c10, -, -⟩ := hf.2.2 u
  refine ⟨c1, c2, hK, hm, hg, hN, by omega, h5, fun j => ⟨fun X _ => ?_, ?_⟩, fun X => ?_,
    fun j hj X => ?_, fun c j hj hj' => ?_⟩
  · dsimp only; split_ifs <;> norm_num
  · intro X hX x hx y hy hxy
    refine hle _ _ fun h => (reclip_test f M₁ M' L' u _ _).mpr
      (((reclip_test f M₁ M' L' u _ _).mp h).imp id fun h => ⟨h.1, ?_⟩)
    have h6 := (c9 j).2 X hX x hx y hy hxy
    dsimp only at h6
    rw [if_pos h.2] at h6
    by_contra h7
    rw [if_neg h7] at h6
    norm_num at h6
  · exact if_pos ((reclip_test f M₁ M' L' u _ _).mpr (Or.inl (by omega)))
  · refine if_neg fun h => ?_
    rcases (reclip_test f M₁ M' L' u _ _).mp h with h | h <;> omega
  · refine hle _ _ fun h => (reclip_test f M₁ M' L' u _ _).mpr ?_
    rcases (reclip_test f M₁ M' L' u _ _).mp h with h | h
    · exact Or.inl (by omega)
    · by_cases h7 : j ≤ -(M₁ : ℤ)
      · exact Or.inl h7
      · exact Or.inr ⟨by omega, valid_nested hf u (c.inside, c.outside) j (by omega) (by omega) h.2⟩

end WindowLong
