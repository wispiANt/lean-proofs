module

public import Fusible.RankThreeWords
public import Fusible.PureCutoff
public import Fusible.FrontierCoarse

@[expose] public section

namespace FusibleNumber.TheoremC.HeightBridge.EB
open GapA2 Cell EnxLimit Freeze
open Theorem6 (bit)
noncomputable section


/-- The first reference has the same pure canonical chart throughout this
displacement range. Doubling an occupied offset preserves exact height. -/
theorem frontier_reference_occupied_doubling {u : ℚ}
    (pos : 0<u) (small : u<256*gapOf R) (f : IsFusible (R+u)) :
    IsFusible (R+2*u) ∧ hmax (R+2*u)=hmax (R+u) := by
  have er : cellR (2:ℚ) 1=R := by
    unfold cellR gapOf
    rw [Theorem6.LemmaT.hmax_two]
    norm_num [R]
  obtain ⟨d,M,l,walk⟩ := counted_itinerary (C := 2) (by decide)
    Band.two_limit'.1 (by norm_num) 1
  have precision := itinerary_precision walk
  rw [Theorem6.LemmaT.hmax_two] at precision
  have factor : (256:ℚ)≤(2:ℚ)^(M+1) := by
    calc
      (256:ℚ)=(2:ℚ)^8 := by norm_num
      _ ≤ _ := pow_le_pow_right₀ (by norm_num) (by omega)
  have width : u<(2:ℚ)^(M+1)*gapOf R :=
    small.trans_le (mul_le_mul_of_nonneg_right factor (gapOf_pos R).le)
  have low : 715≤hmax R := first_ref_height_lower
  have gap : gapOf R≤1/1048576 :=
    FusibleNumber.Theorem6.bit_le (by omega : 20≤hmax R+1)
  have top : R+2*u<P := by change (6145/2048:ℚ)+2*u<3073/1024; linarith
  have fc : IsFusible (cellR (2:ℚ) 1) := (Theorem6.edge_limit Band.two_limit'.1 (by norm_num) 1).1
  have move := pure_cell_occupied_doubling (P := P)
    (fun q fq lt => good_first_band ⟨q,fq⟩ lt) walk fc pos
    (by rw [er]; exact width) (by rw [er]; exact top) (by rw [er]; exact f)
  simpa only [er] using move

namespace CellTransport

/-- Every one of the original word rows bounds both operand heights at
an occupied split on the shifted diagonal. -/
theorem frontier_word_cell_height (m j : ℕ) (listed : WordCellVacantListed m j)
    {u : ℚ} (pos : 0<u) (small : u<256*gapOf R) (ih : IH (P+u)) :
    OpenBoxHeightBound ((j:ℚ)/2^m) (2*P-1+bit m-(j:ℚ)/2^m)
      (bit m) u (hmax (R+2*u)) := by
  apply word_cell_shifted_height_bound m j listed
  intro W lo hi grid occ
  exact (frontier_word_center_height pos small ih frontier_reference_occupied_doubling lo hi grid occ).trans
    (Nat.le_succ _)

end CellTransport

end
end FusibleNumber.TheoremC.HeightBridge.EB

#print axioms FusibleNumber.TheoremC.HeightBridge.EB.frontier_reference_occupied_doubling
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.CellTransport.frontier_word_cell_height
