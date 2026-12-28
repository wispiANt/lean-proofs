module

public import Joined.Tree.LastPassing

@[expose] public section

open Finset

namespace WindowTree

/-- Imposing a cap in the test is equivalent to capping the cutoff,
including at the artificial bottom. -/
theorem capped_rank_test_cutoff (lo hi cap : ℤ) (hl : lo ≤ hi) (hc : lo ≤ cap)
    (P : ℤ → Prop) (hn : ∀ i j, lo < i → i ≤ j → j ≤ hi → P j → P i) :
    lastPassing lo hi (fun i => i ≤ cap ∧ P i) = min (lastPassing lo hi P) cap := by
  let x := lastPassing lo hi P
  let z := min x cap
  have hx := lastPassing_bounds hl P
  have hz : lo ≤ z := le_min hx.1 hc
  have hh : z ≤ hi := (min_le_left ..).trans hx.2
  unfold lastPassing
  change _ = z
  apply (max'_eq_iff _ _ _).mpr
  constructor
  · by_cases hb : z = lo
    · exact mem_insert.mpr (Or.inl hb)
    · have h := mem_Ioc.mpr ⟨lt_of_le_of_ne hz (Ne.symm hb),hh⟩
      exact mem_insert_of_mem ((@mem_filter ℤ (fun i => i ≤ cap ∧ P i)
        (fun i => Classical.propDecidable _) _ z).mpr
        ⟨h,min_le_right ..,(lastPassing_survival P h hn).mp (min_le_left ..)⟩)
  · intro i hi'
    rcases mem_insert.mp hi' with he | he
    · subst i
      exact hz
    · obtain ⟨h,hc',hp⟩ := (@mem_filter ℤ (fun i => i ≤ cap ∧ P i)
        (fun i => Classical.propDecidable _) _ i).mp he
      exact le_min ((lastPassing_survival P h hn).mpr hp) hc'

/-- Enlarge the top of a cutoff if all newly included ranks fail.
This puts asymmetric clips in the symmetric merger input format. -/
theorem extend_cutoff_above_false (lo hi H : ℤ) (h : hi ≤ H) (P : ℤ → Prop)
    (hp : ∀ i, hi < i → i ≤ H → ¬P i) :
    lastPassing lo H P = lastPassing lo hi P := by
  have he : @Finset.filter ℤ P (fun i => Classical.propDecidable _) (Ioc lo H) =
      @Finset.filter ℤ P (fun i => Classical.propDecidable _) (Ioc lo hi) := by
    ext i
    simp only [mem_filter,mem_Ioc]
    constructor
    · rintro ⟨⟨hl,hu⟩,hP⟩
      exact ⟨⟨hl,le_of_not_gt fun hv => hp i hv hu hP⟩,hP⟩
    · rintro ⟨⟨hl,hu⟩,hP⟩
      exact ⟨⟨hl,hu.trans h⟩,hP⟩
  simp only [lastPassing,he]

end WindowTree

namespace WindowTree

/-- A cutoff only depends on the tests inside its active rank interval. -/
theorem lastPassing_congr_active (lo hi : ℤ) (P Q : ℤ → Prop)
    (h : ∀ i ∈ Ioc lo hi, P i ↔ Q i) : lastPassing lo hi P = lastPassing lo hi Q := by
  have he : @Finset.filter ℤ P (fun i => Classical.propDecidable _) (Ioc lo hi) =
      @Finset.filter ℤ Q (fun i => Classical.propDecidable _) (Ioc lo hi) := by
    ext i
    simp only [mem_filter]
    exact and_congr_right (h i)
  simp only [lastPassing,he]

end WindowTree
