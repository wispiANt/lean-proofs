module

public import Joined.Recover.StarMarkedChoice
public import Joined.Recover.StarMirror

@[expose] public section

open Finset LastStretch

namespace Window.Recover

/-- The benchmark star is the slice on the first n-t reversed labels. -/
theorem star_block_zero (a : Parameters) :
    block a 0 = (starMirror a.n (range (a.n-a.t))).powersetCard a.d := by
  classical
  ext X
  have hseg : starMirror a.n (range (a.n-a.t)) = univ \ initialSegment a.n a.t := by
    ext x
    simp only [mem_starMirror, mem_range, mem_sdiff, mem_univ, true_and,
      initialSegment, mem_filter, Fin.val_rev]
    have hx := x.isLt
    omega
  rw [hseg]
  simp only [block,width,Nat.mul_zero,Nat.add_zero,mem_filter,slice,mem_powersetCard,
    subset_univ,true_and,Nat.le_zero,prefixCount,card_eq_zero,disjoint_iff_inter_eq_empty.symm]
  exact ⟨fun ⟨hc,hD⟩ => ⟨subset_sdiff.mpr ⟨subset_univ _,hD⟩,hc⟩,
    fun ⟨hS,hc⟩ => ⟨hc,(subset_sdiff.mp hS).2⟩⟩

theorem star_block_card (a : Parameters) :
    (block a 0).card = (a.n-a.t).choose a.d := by
  rw [star_block_zero, card_powersetCard, starMirror_card (range_mono (Nat.sub_le _ _)), card_range]

/-- Missing mass in the benchmark star written as a natural-slice mean. -/
theorem star_initial_mean (a : Parameters) (D : Family a.n) :
    avg (range (a.n-a.t)) a.d (ms (fun _ : Unit => fun X => starMirror a.n X ∈ D) ()) =
      density (block a 0) (· ∉ D) := by
  classical
  have he : ms (fun _ : Unit => fun X => starMirror a.n X ∈ D) () =
      fun X => missingRow D (starMirror a.n X) := by
    ext X
    by_cases h : starMirror a.n X ∈ D <;> simp [ms,missingRow,h]
  rw [he]
  rw [avg_starMirror (range_mono (Nat.sub_le _ _)), ← star_block_zero]
  unfold expectation density
  congr 1
  calc
    _ = ∑ X ∈ (block a 0).filter (· ∉ D), (1 : ℝ) := by
      rw [sum_filter]
      exact sum_congr rfl (fun X _ => by by_cases h : X ∈ D <;> simp [missingRow,h])
    _ = _ := by simp

/-- Every uniform row of the input family is counted exactly once in the
whole natural slice. -/
theorem star_total_count (a : Parameters) (D : Family a.n)
    (hD : ∀ X ∈ D, X.card = a.d) :
    (∑ X ∈ (range a.n).powersetCard a.d, passRow (fun X => starMirror a.n X ∈ D) X) = (D.card : ℝ) := by
  classical
  let f (X : Row a.n) : ℝ := if X ∈ D then 1 else 0
  have hh := avg_starMirror (k := a.d) (show range a.n ⊆ range a.n from Subset.rfl) f
  have hU : starMirror a.n (range a.n) = univ := by
    ext x
    simp only [mem_starMirror,mem_range,mem_univ,iff_true]
    exact x.rev.isLt
  rw [hU, expectation, card_powersetCard, card_univ, Fintype.card_fin] at hh
  have hd : a.d ≤ a.n ∨ D = ∅ := by
    by_cases h : D = ∅
    · exact Or.inr h
    · obtain ⟨X,hX⟩ := nonempty_iff_ne_empty.mpr h
      exact Or.inl (hD X hX ▸ (card_le_univ X).trans (by simp))
  rcases hd with hd | rfl
  · have he : (fun A => f (starMirror a.n A)) = passRow (fun X => starMirror a.n X ∈ D) := by
      ext X
      by_cases h : starMirror a.n X ∈ D <;> simp [f,passRow,h]
    rw [he] at hh
    rw [avg,card_range] at hh
    rw [div_left_inj₀ (by exact_mod_cast (Nat.choose_pos hd).ne')] at hh
    rw [hh]
    change ∑ X ∈ (univ : Row a.n).powersetCard a.d, (if X ∈ D then (1 : ℝ) else 0) = _
    rw [← sum_filter]
    have hfilter : ((univ : Row a.n).powersetCard a.d).filter (· ∈ D) = D := by
      ext X
      exact ⟨fun h => (mem_filter.mp h).2, fun h =>
        mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _,hD _ h⟩,h⟩⟩
    rw [hfilter]
    simp
  · simp [passRow]

end Window.Recover
