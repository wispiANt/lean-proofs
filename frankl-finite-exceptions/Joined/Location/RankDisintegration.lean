module

public import Joined.Location.RankTailScale
public import Joined.Window.Ranks

@[expose] public section

namespace Window.Location

open Finset LastTools

/-- Disintegrate the uniform slice along its integer rank offsets. Any
finite rank set containing the support may be used. -/
theorem rank_weighted_sum {a : Parameters} (b : Split a) (S : Finset ℤ)
    (hS : ∀ X ∈ slice a.n a.d, b.offset X ∈ S) (v : ℤ → ℝ) :
    ∑ j ∈ S, b.W j*v j =
      expectation (slice a.n a.d) (fun X => v (b.offset X)) := by
  unfold Split.W expectation
  simp only [div_mul_eq_mul_div,← sum_div,Split.rank]
  congr 1
  simp_rw [← nsmul_eq_mul,← sum_const]
  calc
    _ = ∑ j ∈ S, ∑ X ∈ (slice a.n a.d).filter (fun X => b.offset X = j), v (b.offset X) := by
      apply sum_congr rfl
      intro j _
      apply sum_congr rfl
      intro X hX
      rw [(mem_filter.mp hX).2]
    _ = _ := sum_fiberwise_of_maps_to hS _

theorem rank_weight_sum {a : Parameters} (b : Split a) (S : Finset ℤ)
    (hS : ∀ X ∈ slice a.n a.d, b.offset X ∈ S) (hD : a.d ≤ a.n) :
    ∑ j ∈ S, b.W j = 1 := by
  have h := rank_weighted_sum b S hS (fun _ => 1)
  simp only [mul_one] at h
  rw [h]
  have hC : (slice a.n a.d).card ≠ 0 := by
    rw [slice,card_powersetCard,card_univ,Fintype.card_fin]
    exact (Nat.choose_pos hD).ne'
  unfold expectation
  simp only [sum_const,nsmul_eq_mul,mul_one]
  exact div_self (by exact_mod_cast hC)

theorem rank_weight_tail {a : Parameters} (b : Split a) (S : Finset ℤ)
    (hS : ∀ X ∈ slice a.n a.d, b.offset X ∈ S) (w : ℝ) :
    ∑ j ∈ S.filter (fun j : ℤ => w < |(j:ℝ)|), b.W j =
      sprob (univ : Row a.n) a.d (fun X => w < |(prefixCount b.m X:ℝ)-b.K|) := by
  classical
  have h := rank_weighted_sum b S hS (fun j => if w < |(j:ℝ)| then 1 else 0)
  simp only [mul_ite,mul_one,mul_zero,← sum_filter] at h
  rw [h,sprob,smean_eq]
  unfold expectation
  simp only [slice,card_powersetCard,card_univ,Fintype.card_fin]
  congr 1
  apply sum_congr rfl
  intro X _
  have hOffset : (b.offset X:ℝ) = (prefixCount b.m X:ℝ)-b.K := by
    simp only [Split.offset,Int.cast_sub,Int.cast_natCast]
  simp only [hOffset]

end Window.Location
