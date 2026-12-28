module

public import Joined.TestSort

@[expose] public section

/-! Sorting preserves the normalization in the diffuse-close interface. -/

open Window Filter Finset
open scoped Topology NNReal

noncomputable section

namespace Diffuse

private theorem maxAbs_permutation {n : ℕ} (c : Fin n → ℝ) (e : Equiv.Perm (Fin n)) :
    maxAbs (c ∘ e) = maxAbs c := by
  apply congrArg ((↑) : ℝ≥0 → ℝ)
  change univ.sup (fun x => Real.toNNReal |c (e x)|) = univ.sup (fun x => Real.toNNReal |c x|)
  apply le_antisymm <;> rw [Finset.sup_le_iff]
  · intro j _
    exact Finset.le_sup (f := fun x => Real.toNNReal |c x|) (mem_univ (e j))
  · intro j _
    simpa using Finset.le_sup (f := fun x => Real.toNNReal |c (e x)|) (mem_univ (e.symm j))

/-- Once the pullback provides normalized coefficients, sorting completes
the exact diffuse-close interface. -/
theorem diffuseClose_of_unsorted (s : Sequence) (f : (i : ℕ) → Test (s.params i).n)
    (hf : ∀ i, ShiftedTest (d := (s.params i).d) (f i))
    (c : (i : ℕ) → Fin (s.params i).n → ℝ)
    (hcenter : ∀ᶠ i in atTop, (∑ x, c i x) = 0 ∧
      (s.params i).p * (∑ x, (c i x)^2) = 1)
    (hmax : Tendsto (fun i => maxAbs (c i)) atTop (𝓝 0))
    (herror : Tendsto (fun i => expectation (slice (s.params i).n (s.params i).d)
      fun X => |f i X - (if 0 ≤ score (c i) X then 1 else 0)|) atTop (𝓝 0)) :
    DiffuseClose s f := by
  choose e hemon heloss using fun i => sliceThresholdLoss_sort (f i) (hf i) (c i)
  refine ⟨hf, fun i => c i ∘ e i, ?_, ?_, ?_⟩
  · filter_upwards [hcenter] with i hi
    refine ⟨hemon i, ?_, ?_⟩
    · exact (Equiv.sum_comp (e i) (c i)).trans hi.1
    · change (s.params i).p * (∑ x, (c i (e i x)) ^ 2) = 1
      rw [Equiv.sum_comp (e i) (fun x => (c i x) ^ 2)]
      exact hi.2
  · simpa only [maxAbs_permutation] using hmax
  · apply squeeze_zero (fun i => ?_) (fun i => ?_) herror
    · exact div_nonneg (Finset.sum_nonneg fun _ _ => abs_nonneg _) (Nat.cast_nonneg _)
    · exact div_le_div_of_nonneg_right (heloss i) (Nat.cast_nonneg _)

end Diffuse
