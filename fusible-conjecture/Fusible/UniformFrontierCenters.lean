module

public import Fusible.RankThreeCenters

@[expose] public section

namespace FusibleNumber.TheoremC.HeightBridge.EB
open GapA2 Cell EnxLimit Freeze
open Theorem6 (bit bit_pos)
noncomputable section

private abbrev H : ℕ := hmax R

private theorem reference_gap_scaled : 512*gapOf R=bit (H-8) := by
  have lower : 715≤H := first_ref_height_lower
  unfold gapOf bit
  rw [show H+1=(H-8)+9 by omega,pow_add]
  field_simp
  ring

private theorem frontier_uniform_gap_vacant {W δ : ℚ} (nonneg : 0≤W)
    (grid : EnxLimit.Grid W 23) (pos : 0<δ) (range : δ<512*gapOf R)
    (budget : IsFusible W → hmax W+9≤H) : ¬IsFusible (W+δ) := by
  have lower : 715≤H := first_ref_height_lower
  have small : 512*gapOf R≤bit 23 := by rw [reference_gap_scaled]; exact Theorem6.bit_le (by omega)
  intro occ
  have f : IsFusible W := Shape.rounded occ grid nonneg
    (by change W-bit 23<W+δ; linarith [bit_pos 23])
    (by change W+δ<W+bit 23; linarith)
  have room : 512*gapOf R≤gapOf W := by
    rw [reference_gap_scaled]
    exact Theorem6.bit_le (by have := budget f; omega)
  exact (succ_eq f).2 _ occ ⟨by linarith,by change W+δ<W+gapOf W; linarith⟩

/-- The early 23-grid centers are vacant over the entire proposed range
of displacements. Rounding retrieves the undisplaced center if needed. -/
theorem frontier_uniform_early_vacant {W δ : ℚ}
    (lo : 2≤W) (hi : W≤D10) (grid : EnxLimit.Grid W 23)
    (pos : 0<δ) (range : δ<512*gapOf R) : ¬IsFusible (W+δ) := by
  apply frontier_uniform_gap_vacant (by linarith) grid pos range
  intro f
  have price : hmax W+156≤H := frontier_grid_price_23 f lo hi grid
  omega

theorem frontier_uniform_three_vacant {δ : ℚ} (pos : 0<δ) (range : δ<512*gapOf R) :
    ¬IsFusible (3+δ) := by
  apply frontier_uniform_gap_vacant (by norm_num) ⟨25165824,by norm_num⟩ pos range
  intro _
  have price : hmax (3:ℚ)+155≤H := frontier_price_three
  omega

theorem frontier_uniform_early_pair_vacant {X Y a b t : ℚ}
    (xl : 2≤X) (yl : 2≤Y) (xu : X≤D10) (yu : Y≤D10)
    (gx : EnxLimit.Grid X 23) (gy : EnxLimit.Grid Y 23)
    (tp : 0<t) (tu : t<256*gapOf R) (al : 0≤a) (bl : 0≤b) (sum : a+b=2*t)
    (fx : IsFusible (X+a)) (fy : IsFusible (Y+b)) : False := by
  by_cases aa : 0<a
  · exact frontier_uniform_early_vacant xl xu gx aa (by linarith) fx
  · exact frontier_uniform_early_vacant yl yu gy (by linarith) (by linarith) fy

/-- Both fixed canonical maps double the displacement. The early center
still absorbs that doubled displacement in its first gap. -/
theorem frontier_uniform_fixed_box_vacant {k : ℕ} {A B c e W t : ℚ}
    (left : FixedWindowMap A (bit k) c) (right : FixedWindowMap B (bit k) e)
    (leg₁ : (2*A-1-c)-(2*B-1-e)+2*bit k≤1)
    (leg₂ : (2*B-1-e)-(2*A-1-c)+2*bit k≤1)
    (val : W=((2*A-1-c)+(2*B-1-e)-2*bit k+1)/2)
    (lo : 2≤W) (hi : W≤D10) (gw : EnxLimit.Grid W 23)
    (pos : 0<t) (range : t<256*gapOf R) :
    OpenBoxVacant A B (bit k) t :=
  .descend left right (.center val leg₁ leg₂ (frontier_uniform_early_vacant lo hi gw
    (by linarith) (by linarith)))

/-- Reflect the variable bit near 17/8 to the early vacant center 95/32. -/
theorem frontier_uniform_key_pair_vacant {F G t : ℚ}
    (tp : 0<t) (tu : t<256*gapOf R) (fF : IsFusible F) (fG : IsFusible G)
    (sum : F+G=2*(P+t)-1) (lo : 17/8-1/4096≤F) (hi : F<17/8) : False := by
  have lower : 715≤H := first_ref_height_lower
  have thin : 512*gapOf R≤bit 23 := by rw [reference_gap_scaled]; exact Theorem6.bit_le (by omega)
  have td : 2*t<1/4096 := by norm_num [bit] at thin; linarith
  have occ := frontier_key_reflected_occupied tp td fF fG sum lo hi
  exact frontier_uniform_early_vacant (by norm_num) (by norm_num [D10])
    (show EnxLimit.Grid (95/32:ℚ) 23 from ⟨24903680,by norm_num⟩) tp
    (by linarith [gapOf_pos R]) occ

theorem frontier_uniform_key_box_vacant {k : ℕ} {B t : ℚ} (fine : 12≤k)
    (sum : (17/8:ℚ)+B-bit k=2*P-1) (tp : 0<t) (tu : t<256*gapOf R) :
    OpenBoxVacant (17/8) B (bit k) t := by
  intro x y xl xh _ _ bal fx fy
  have w : bit k≤(1/4096:ℚ) := Theorem6.bit_le fine
  have total : x+y=2*(P+t)-1 := calc
    _ = 17/8+B-bit k+2*t := bal
    _ = (2*P-1)+2*t := by rw [sum]
    _ = _ := by ring
  exact frontier_uniform_key_pair_vacant tp tu fx fy total (by linarith) xh

end
end FusibleNumber.TheoremC.HeightBridge.EB

#print axioms FusibleNumber.TheoremC.HeightBridge.EB.frontier_uniform_early_vacant
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.frontier_uniform_key_box_vacant
