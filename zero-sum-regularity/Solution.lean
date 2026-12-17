module

public import ZeroSum.Main
public import ZeroSum.Witness

public section
open Combinatorics
namespace ZeroSum

theorem classification (k : ℕ) (hk : 3 ≤ k) :
    homogZeroSumRegularFamily k = homogRegularFamily k 2 := by
  exact Set.Subset.antisymm (homogZeroSumRegularFamily_subset_homogRegularFamily_two
    (by omega)) (forward hk)

theorem finite_iff (k : ℕ) (hk : 3 ≤ k) (c : Fin k → ℤ) (hc : ∀ i, c i ≠ 0) :
    zeroSumRadoNumber (linearEqSolSet c 0) k ≠ ⊤ ↔
      radoNumber (linearEqSolSet c 0) 2 ≠ ⊤ := by
  have h := Set.ext_iff.mp (classification k hk) c
  rw [mem_homogZeroSumRegularFamily_iff,mem_homogRegularFamily_iff] at h
  exact ⟨fun hz => (h.mp ⟨hc,hz⟩).2,fun hr => (h.mpr ⟨hc,hr⟩).2⟩

theorem problemOne : ¬ ZeroSumThreeStrictSubfamilyConjecture := by
  rw [zeroSumThreeStrictSubfamilyConjecture_iff,classification 3 (by decide)]
  exact fun h => h.2 h.1

theorem problemTwo : ZeroSumStrictSuperfamilyConjecture := by
  rw [zeroSumStrictSuperfamilyConjecture_iff]
  intro k hk
  refine ⟨homogRegularFamily_subset_homogZeroSumRegularFamily,fun h => separation k hk ?_⟩
  exact (forward hk).trans (h.trans (homogRegularFamily_anti (by decide) hk))

theorem reverseStrict (k : ℕ) (hk : 4 ≤ k) :
    homogRegularFamily k (k - 1) ⊂ homogZeroSumRegularFamily k := by
  rw [classification k (by omega)]
  refine ⟨homogRegularFamily_anti (by decide) (by omega),fun h => separation k (by omega) ?_⟩
  exact h.trans (homogRegularFamily_anti (by decide) (by omega))

theorem weak_iff (k : ℕ) (hk : 3 ≤ k) :
    homogZeroSumRegularFamily k ⊆ homogRegularFamily k (k - 1) ↔ k = 3 := by
  constructor
  · intro h
    by_contra hn
    exact (reverseStrict k (by omega)).2 h
  · rintro rfl
    rw [classification 3 (by decide)]

theorem preprintThree : ¬ ZeroSumSubfamilyPredColorConjecture := by
  rw [zeroSumSubfamilyPredColorConjecture_iff]
  exact fun h => (reverseStrict 4 (by decide)).2 (h 4 (by decide))

theorem journalThree (k : ℕ) (hk : 3 ≤ k) :
    ¬ (homogZeroSumRegularFamily k ⊂ homogRegularFamily k (k - 1)) := by
  intro h
  obtain rfl := (weak_iff k hk).mp h.1
  apply h.2
  rw [classification 3 (by decide)]

end ZeroSum
