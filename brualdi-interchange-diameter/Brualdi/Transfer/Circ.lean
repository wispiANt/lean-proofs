module

public import Brualdi.Margins

@[expose] public section

namespace BipartiteFeedback

/-- The first d columns starting at the diagonal in each cyclic row. -/
def circA (n d : ℕ) : Board n n := fun i x =>
  decide ((if i.val ≤ x.val then x.val - i.val else n + x.val - i.val) < d)

/-- The last d columns strictly preceding the diagonal in each cyclic row. -/
def circB (n d : ℕ) : Board n n := fun i x =>
  decide ((if x.val < i.val then i.val - 1 - x.val else n + i.val - 1 - x.val) < d)

/-- Any injective list of n offsets in [0,n) visits [0,d) exactly d times. -/
private theorem count_offsets {n d : ℕ} (hd : d ≤ n) (f : Fin n → ℕ)
    (hf : ∀ i, f i < n) (hi : Function.Injective f) :
    (∑ i, (decide (f i < d)).toNat) = d := by
  let g (i : Fin n) : Fin n := ⟨f i, hf i⟩
  have hg : Function.Bijective g :=
    Finite.injective_iff_bijective.mp (fun _ _ h => hi (congrArg Fin.val h))
  calc
    _ = ∑ i : Fin n, if i.val < d then 1 else 0 := by
      refine Fintype.sum_bijective g hg _ _ fun i => ?_
      by_cases h : f i < d <;> simp [g, h]
    _ = ∑ i ∈ Finset.range n, if i < d then 1 else 0 := by
      rw [Fin.sum_univ_eq_sum_range (fun i => if i < d then 1 else 0)]
    _ = d := by
      simpa using (Finset.card_eq_sum_ite (Finset.range_mono hd)).symm

/-- Every row and every column of both boards has exactly d ones. -/
theorem circ_margins {n d : ℕ} (hd : 2*d ≤ n) :
    (∀ i, (∑ x, (circA n d i x).toNat) = d ∧ (∑ x, (circB n d i x).toNat) = d) ∧
    (∀ x, (∑ i, (circA n d i x).toNat) = d ∧ (∑ i, (circB n d i x).toNat) = d) := by
  have hdn : d ≤ n := by omega
  unfold circA circB
  constructor <;> intro k <;> constructor <;> apply count_offsets hdn
  all_goals
    first
    | intro i j h
      dsimp only at h
      apply Fin.ext
      split_ifs at h <;> omega
    | intro i
      split_ifs <;> omega

end BipartiteFeedback
