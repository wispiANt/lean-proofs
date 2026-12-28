module

public import Joined.Location.BenchmarkDelta
public import Joined.Location.BenchmarkSummation
public import Joined.Window.Ranks

@[expose] public section

namespace Window.Location

open Finset

/-- The scaled atom in the benchmark expansion. -/
noncomputable def benchmarkRankWeight (a : Parameters) (m k : ℕ) : ℝ :=
  Real.sqrt (2 * Real.pi) * ((m.choose k : ℝ) * (a.n - m).choose (a.d - k) / a.n.choose a.d)

/-- The mass of any consecutive band below the block cutoff is paid by
dominance of the block. The discarded probability needs no tail estimate. -/
theorem benchmark_rank_band_le_family (a : Parameters) (K l N : ℕ)
    (hBand : l + N ≤ K + 1) (hK : K ≤ a.d) (hm : width a K ≤ a.n)
    (D : Family a.n) (hA : Admissible a D) (hD : DominatesBlocks a D) :
    (∑ i ∈ range N, benchmarkRankWeight a (width a K) (l + i)) ≤
      Real.sqrt (2 * Real.pi) * expectation (slice a.n a.d) (familyTest D) := by
  classical
  let S := slice a.n a.d
  let m := width a K
  let T := (range N).image (fun i => l + i)
  let C := Real.sqrt (2 * Real.pi)
  have hC : 0 ≤ C := Real.sqrt_nonneg _
  have hT (j : ℕ) (hj : j ∈ T) : j ≤ K := by
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hj
    have hin := mem_range.mp hi
    omega
  have hcount (k : ℕ) (hk : k ≤ a.d) :
      (S.filter fun X => prefixCount m X = k).card =
        m.choose k * (a.n - m).choose (a.d - k) := by
    let b := Split.pure a K
    have heq : S.filter (fun X => prefixCount m X = k) = b.rank ((k : ℤ) - b.K) := by
      ext X
      change X ∈ S.filter (fun X => prefixCount m X = k) ↔
        X ∈ S.filter (fun X => (prefixCount m X : ℤ) - K = (k : ℤ) - K)
      simp only [mem_filter, sub_left_inj, Nat.cast_inj]
    rw [heq]
    exact rank_card b hm k (a.d - k) (by omega)
  have hrank (k : ℕ) (hk : k ≤ a.d) :
      benchmarkRankWeight a m k = (C * ((S.filter fun X => prefixCount m X = k).card : ℝ)) / S.card := by
    rw [hcount k hk]
    simp only [S, slice, card_powersetCard, card_univ, Fintype.card_fin, Nat.cast_mul,
      benchmarkRankWeight, C, mul_div_assoc]
  calc
    _ = ∑ k ∈ T, benchmarkRankWeight a m k := by
      dsimp [T]
      rw [sum_image]
      exact fun i _ j _ e => Nat.add_left_cancel e
    _ = C * (((S.filter fun X => prefixCount m X ∈ T).card : ℝ) / S.card) := by
      calc
        _ = ∑ k ∈ T, C * ((S.filter fun X => prefixCount m X = k).card : ℝ) / S.card :=
          sum_congr rfl fun k hk => hrank k ((hT k hk).trans hK)
        _ = _ := by
          rw [← sum_div, ← mul_sum, mul_div_assoc, ← Nat.cast_sum,
            sum_card_fiberwise_eq_card_filter]
    _ ≤ C * expectation S (familyTest D) := by
      apply mul_le_mul_of_nonneg_left _ hC
      unfold expectation familyTest
      rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]
      have hd' : S.filter (fun X => X ∈ D) = D := by
        ext X
        simp only [S, mem_filter, mem_slice]
        exact ⟨And.right, fun h => ⟨hA.1 X h, h⟩⟩
      rw [hd']
      apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
      have hsub : S.filter (fun X => prefixCount m X ∈ T) ⊆ block a K := by
        intro X hX
        obtain ⟨hS, ht⟩ := mem_filter.mp hX
        exact mem_filter.mpr ⟨hS, hT _ ht⟩
      exact_mod_cast (card_le_card hsub).trans (hD _ hm)

end Window.Location
