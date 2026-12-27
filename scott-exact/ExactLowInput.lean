module

public import ExactBipartition

@[expose] public section

open TwoColours
namespace ExactSplit

/-- The common-law specialization of TwoColours.exact_input, with
the weighted proof supplied separately to accommodate ranks 4 and 5. -/
theorem trace_of_weighted {r : ℕ} (h : Weighted r) : EqualTrace r := by
  intro V _ _ T w ht hw mass
  obtain ⟨x,p,hx,hp,ha,hb⟩ := saving_of_weighted h V T w w ht hw hw mass mass
  have hn : 0 ≤ gamma T w w := by
    exact Finset.sum_nonneg fun S hs => Finset.sum_nonneg fun U hu =>
      mul_nonneg (mul_nonneg (hw S hs) (hw U hu)) (by split <;> norm_num)
  have le : 1 - gamma T w w / 256 ≤ 1 - gamma T w w / 2560 := by linarith
  exact ⟨x,p,hx,hp,(le_div_iff₀' (by positivity)).mpr (ha.trans le),
    (le_div_iff₀' (by positivity)).mpr (hb.trans le)⟩

theorem exact_of_weighted {r : ℕ} (hr : 4 ≤ r) (h : Weighted r) : AtRank r :=
  exact_rank hr (trace_of_weighted h)

end ExactSplit
