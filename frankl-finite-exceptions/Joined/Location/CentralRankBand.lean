module

public import Joined.Location.CentralRankMoments

@[expose] public section

namespace Window.Location

open Finset LastTools

def rankBand (J : ℕ) : Finset ℤ := Icc (-(J:ℤ)) (J:ℤ)

def rankSupport {a : Parameters} (b : Split a) : Finset ℤ := Icc (-(b.K:ℤ)) (a.d:ℤ)

theorem rank_offset_mem_support {a : Parameters} (b : Split a) (X : Row a.n)
    (hX : X ∈ slice a.n a.d) : b.offset X ∈ rankSupport b := by
  have hC : prefixCount b.m X ≤ a.d := by
    rw [← mem_slice.mp hX]
    exact card_le_card inter_subset_left
  unfold rankSupport Split.offset
  rw [mem_Icc]
  omega

theorem rank_cast_abs_floor {q : ℝ} (hq : 0 ≤ q) (j : ℤ) :
    j ∈ rankBand ⌊q⌋₊ ↔ |(j:ℝ)| ≤ q := by
  rw [rankBand,mem_Icc,← abs_le]
  have hh : |(j:ℝ)| = (j.natAbs:ℝ) := by rw [← Int.cast_abs,← Int.natCast_natAbs,Int.cast_natCast]
  have hInt : |j| = (j.natAbs:ℤ) := (Int.natCast_natAbs j).symm
  rw [hInt,Int.ofNat_le,hh,Nat.le_floor_iff hq]

theorem rank_band_mass_error {a : Parameters} (b : Split a) (hd : a.d ≤ a.n)
    {q : ℝ} (hq : 0 ≤ q) :
    |(∑ j ∈ rankBand ⌊q⌋₊, b.W j)-1| =
      sprob (univ : Row a.n) a.d (fun X => q < |(prefixCount b.m X:ℝ)-b.K|) := by
  classical
  let S := rankSupport b ∪ rankBand ⌊q⌋₊
  have hS : ∀ X ∈ slice a.n a.d, b.offset X ∈ S :=
    fun X hX => mem_union_left _ (rank_offset_mem_support b X hX)
  have hT : rankBand ⌊q⌋₊ ⊆ S := subset_union_right
  have hm := rank_weight_sum b S hS hd
  have hs := sum_sdiff hT (f := b.W)
  rw [hm] at hs
  have hf : (S \ rankBand ⌊q⌋₊) = S.filter (fun j : ℤ => q < |(j:ℝ)|) := by
    ext j
    simp only [mem_sdiff,mem_filter,rank_cast_abs_floor hq j,not_le]
  have hp (j : ℤ) : 0 ≤ b.W j := by unfold Split.W; positivity
  have h₀ : 0 ≤ ∑ j ∈ S \ rankBand ⌊q⌋₊, b.W j := sum_nonneg fun j _ => hp j
  have he : ((∑ j ∈ rankBand ⌊q⌋₊, b.W j)-1) =
      -(∑ j ∈ S \ rankBand ⌊q⌋₊, b.W j) := by linarith only [hs]
  rw [he,abs_neg,abs_of_nonneg h₀,hf,rank_weight_tail b S hS q]

end Window.Location
