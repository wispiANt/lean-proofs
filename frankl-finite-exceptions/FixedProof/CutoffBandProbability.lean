module

public import FixedProof.Band
public import FixedProof.Greedy.Point
public import FixedProof.Lemma62Statements
public import FixedProof.Scores.Tail

@[expose] public section

open Finset
open scoped BigOperators Classical

namespace Last

/-- The cutoff residual outside its prescribed band is controlled by
the central score tail and the sum of the layer increment tails. -/
theorem score_clip_band_probability {r n m t u d K L : ℕ} {h η D : ℝ}
    {F : Finset (Finset (Fin n))} (cut : Cut r n t u d m K h η F)
    (frame : Frame r n t u d m K L) (hD : 2 ≤ D)
    {c : Fin n → ℝ} (cross : ∀ i j : Fin n, i.val < m → m ≤ j.val → c i - c j ≤ 1) :
    let J := Ioc (-(((r - 1) * L : ℕ) : ℤ)) (L : ℤ)
    let f := Test.scoreClip r m d K L D c F cut.shifted cross
    let Z := fun σ => lin c (chain m d σ K)
    avg n m (fun σ => ii (3 * ((r : ℝ) - 1) * D < |(f.cut σ : ℝ) - Z σ|)) ≤
      avg n m (fun σ => ii ((L : ℝ) < |Z σ|)) +
        ∑ j ∈ J, avg n m (fun σ => ii (D / 4 < |lin c (chain m d σ (rank K j)) - Z σ|)) := by
  intro J f Z
  let B := (r - 1) * L
  have lb : L ≤ B := by
    have hr := frame.hr
    simpa [B] using Nat.mul_le_mul_right L (show 1 ≤ r - 1 by omega)
  rw [← avg_sum, ← avg_add]
  apply avg_mono
  intro σ hσ
  let tail (j : ℤ) := ii (D / 4 < |lin c (chain m d σ (rank K j)) - Z σ|)
  let event := 3 * ((r : ℝ) - 1) * D < |(f.cut σ : ℝ) - Z σ|
  change ii event ≤ ii ((L : ℝ) < |Z σ|) + ∑ j ∈ J, tail j
  by_cases z : (L : ℝ) < |Z σ|
  · rw [ii_true z]
    exact (ii_le event).trans (le_add_of_nonneg_right (sum_nonneg fun _ _ => ii_nonneg _))
  by_cases j : ∃ j ∈ J, D / 4 < |lin c (chain m d σ (rank K j)) - Z σ|
  · obtain ⟨j, hj, hj'⟩ := j
    have one := single_le_sum (f := tail) (s := J) (fun _ _ => ii_nonneg _) hj
    change ii _ ≤ _ at one
    rw [ii_true hj'] at one
    rw [ii_false z, zero_add]
    exact (ii_le event).trans one
  have v (j₀ : ℤ) (jl : -(B : ℤ) < j₀) (jh : j₀ ≤ L) :
      |lin c (chain m d σ (rank K j₀)) - Z σ| ≤ D / 4 :=
    le_of_not_gt (fun h => j ⟨j₀, mem_Ioc.mpr ⟨jl, jh⟩, h⟩)
  have z' := abs_le.mp (le_of_not_gt z)
  have castL : (L : ℝ) ≤ B := by exact_mod_cast lb
  have low : (-(B : ℤ) : ℝ) ≤ Z σ := by push_cast; linarith only [castL, z'.1]
  have high : Z σ ≤ ((L : ℤ) : ℝ) := by exact_mod_cast z'.2
  have b : 2 ≤ (r : ℝ) - 1 := by linarith only [cut.r3]
  have lo : -(B : ℤ) ≤ f.cut σ := Last.cut_ge _ _ _
  have hi : f.cut σ ≤ (L : ℤ) := Last.cut_le _ (by omega)
  have band := Curved.cutoff_band b hD lo hi (by rw [Int.cast_neg]; exact low) high v
    (fun _ jl jh => f.le_cut frame hσ jl jh)
  rw [ii_false (show ¬ event from not_lt_of_ge band)]
  exact add_nonneg (ii_nonneg _) (sum_nonneg fun _ _ => ii_nonneg _)

end Last
