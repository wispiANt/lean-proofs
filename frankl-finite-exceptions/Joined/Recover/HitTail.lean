module

public import Joined.Recover.HitCounts
public import Joined.SamplingTails
public import Joined.Window.Ranks

@[expose] public section

open Finset LastTools

namespace Window.Recover

/-- The closed expression counts the one-hit event in the uniform slice. -/
theorem oneHit_probability (N L r : ℕ) (hr : r ≤ N) (hL : 0 < L) :
    oneHit N L r =
      sprob (univ : Row N) L (fun X => (X ∩ initialSegment N r).card = 1) := by
  classical
  let a : Parameters := ⟨0, 0, N, L⟩
  let b : Split a := ⟨r, 1⟩
  have hcard := rank_card b hr 1 (L - 1) (by change 1 + (L - 1) = L; omega)
  have hrank : b.rank ((1 : ℤ) - b.K) =
      (slice N L).filter (fun X => (X ∩ initialSegment N r).card = 1) := by
    ext X
    rw [Split.rank, mem_filter, mem_filter]
    change (X ∈ slice N L ∧ ((X ∩ initialSegment N r).card : ℤ) - 1 = 1 - 1) ↔
      X ∈ slice N L ∧ (X ∩ initialSegment N r).card = 1
    apply and_congr_right'
    constructor
    · intro h
      exact_mod_cast (sub_eq_zero.mp (h.trans (sub_self (1 : ℤ))))
    · intro h
      norm_num [h]
  change (b.rank ((1 : ℤ) - b.K)).card = _ at hcard
  rw [hrank] at hcard
  change ((slice N L).filter (fun X => (X ∩ initialSegment N r).card = 1)).card =
    r.choose 1 * (N - r).choose (L - 1) at hcard
  rw [oneHit, ite_eq_right hL.ne', sprob, smean_eq]
  simp only [card_univ, Fintype.card_fin]
  have hsum : (∑ X ∈ (univ : Row N).powersetCard L,
        @ite ℝ ((X ∩ initialSegment N r).card = 1) (Classical.propDecidable _) 1 0) =
      (((slice N L).filter (fun X => (X ∩ initialSegment N r).card = 1)).card : ℝ) := by
    rw [← Finset.sum_boole (R := ℝ) (fun X => (X ∩ initialSegment N r).card = 1) (slice N L)]
    apply sum_congr rfl
    intro X _
    by_cases h : (X ∩ initialSegment N r).card = 1 <;> simp [h]
  congr 1
  calc
    _ = (((slice N L).filter (fun X => (X ∩ initialSegment N r).card = 1)).card : ℝ) := by
      rw [hcard, Nat.choose_one_right, Nat.cast_mul]
    _ = _ := hsum.symm

/-- The one-hit lower-tail estimate uses the checked hypergeometric Chernoff bound. -/
theorem avoidance_tail : Stmt_10_1_tail := by
  intro N L r hr hLN hμ
  have hL : 0 < L := by
    by_contra! h
    have : L = 0 := by omega
    norm_num [hitMean, this] at hμ
  have hs : (initialSegment N r).card = r := card_initialSegment hr
  have hcard : (univ : Row N).card = N := by simp
  have hbound :=
    (WindowSlices.hypergeom_chernoff (subset_univ (initialSegment N r))
      (show L ≤ (univ : Row N).card by rwa [hcard])
      (show 0 ≤ hitMean N L r - 1 by linarith)).2
  have hmean : (L : ℝ) * ((initialSegment N r).card : ℝ) / (univ : Row N).card =
      hitMean N L r := by rw [hs, hcard, hitMean, mul_comm]
  rw [hmean] at hbound
  calc
    _ = sprob (univ : Row N) L (fun X => (X ∩ initialSegment N r).card = 1) :=
      oneHit_probability N L r hr hL
    _ ≤ sprob (univ : Row N) L
        (fun X => ((X ∩ initialSegment N r).card : ℝ) ≤
          hitMean N L r - (hitMean N L r - 1)) := by
      apply sprob_mono
      intro X _ _ hX
      rw [hX]
      push_cast
      linarith
    _ ≤ _ := hbound

end Window.Recover
