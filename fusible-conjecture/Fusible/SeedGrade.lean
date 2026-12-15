module

public import Fusible.PureSeparation
public import Fusible.GradeLanding

@[expose] public section

namespace FusibleNumber.TheoremC.HeightBridge.EB
open GapA2 Cell EnxLimit Freeze LeftGerm
open FusibleNumber.Theorem6 (bit)
noncomputable section

/-- On a resolved grid a lower height bound forces the actual pure grade. -/
theorem pure_grade_of_height {P V : ℚ} (ih : IH P) {C t d j : ℕ} (c3 : 3 ≤ C)
    (cv : IsFusible V) (above : (C:ℚ) ≤ P) (below : V < P)
    (grid : EnxLimit.Grid V (t+4)) (tall : hmax (Dp C (t+2)) ≤ hmax V)
    (path : DropC C V d (Dp C j)) : t+2 ≤ j := by
  by_contra! bad
  let N := C-1
  have cn : N+1 = C := by dsimp [N]; omega
  have hp : Dp (N+1) (t+2) < P := by
    rw [cn]; unfold Dp; linarith [Theorem6.bit_pos (t+2)]
  have sep := pure_quadratic_separation ih (N := N) (by dsimp [N]; omega) t hp
  rw [cn] at sep
  have ck := pure_drop_duration (by omega) path grid
  have h1 : (1:ℚ) ≤ C := by exact_mod_cast (show 1 ≤ C by omega)
  have price := (priceC h1 path ih cv below).2
  have le : j ≤ t+1 := by omega
  have land : hmax (Dp C j) ≤ hmax (Dp C (t+1)) := by
    rcases le.eq_or_lt with eq | lt
    · rw [eq]
    · exact (hmax_dp_strict (by omega) lt).le
  have ceiling := Nat.mul_le_mul le (Nat.succ_le_succ le)
  nlinarith

/-- At a strictly smaller seed in the upper band, a tall operand forces
a lower bound on its actual pure grade. Only its grid at column n+2 is
needed. The seed need not satisfy any raised-row admission test. -/
theorem smaller_seed_grade {P V x y : ℚ} (ih : IH P) {C t d j : ℕ} (c3 : 3 ≤ C)
    (split : Split V x y) (above : (C:ℚ) ≤ V) (below : V < P)
    (grid : EnxLimit.Grid V (t+4)) (tall : hmax (Dp C (t+2)) ≤ hmax x)
    (path : DropC C V d (Dp C j)) : t+2 ≤ j := by
  have cv : IsFusible V := split.value ▸ IsFusible.fuse _ _ split.left split.right split.valid
  have operand := (Splits.fuse_lb split.left split.right split.valid split.value.symm).2.1
  exact pure_grade_of_height ih c3 cv (above.trans below.le) below grid (by omega) path

/-- A legal fusion of a fixed anchor with a cell above the integer gate
has a pure landing. The auxiliary seed can be priced strictly below P
without imposing the GRRow fields on it. -/
theorem cell_fusion_pure_drop {C : ℕ} (hC : 3 ≤ C) {P L y : ℚ} (ih : IH P)
    (fy : IsFusible y) (fL : IsFusible L) (gy : (C:ℚ)-1 ≤ y) (yc : y ≤ (C:ℚ)-1/2)
    (n : ℕ) (leg : |cellR y n-L| < 1) :
    let V := (L+cellR y n+1)/2
    (C:ℚ) ≤ V → V ≤ P → ∃ d j, DropC C V d (Dp C j) := by
  intro V cv vp
  have cc : (3:ℚ) ≤ C := by exact_mod_cast hC
  have fc : IsFusible (cellR y n) := (Theorem6.edge_limit fy (by linarith) n).1
  have fV : IsFusible V := by
    have f := IsFusible.fuse _ _ fc fL leg
    convert f using 1; unfold V; ring
  have iv : InIv y (S y) (cellR y n) n := by
    apply iv_of fy n le_rfl
    have pos := div_pos (gapOf_pos y) (by positivity : (0:ℚ)<2^n)
    rw [show gapOf y/2^(n+1) = gapOf y/2^n/2 by ring]; linarith
  have edge : cellR y n = TheoremC.edge y (S y) n := by unfold cellR TheoremC.edge S; ring
  obtain ⟨lam,pos,chart⟩ := germ_cell_back iv edge
  have back := germ_back fL leg
  change Germ (cellR y n) V (1/2) at back
  obtain ⟨d,z,path⟩ := drop_exists_below_parent (show (1:ℚ) ≤ C by linarith) ih V fV vp
  obtain ⟨_,_,_,j,_,_,_,_,e⟩ := grade_from_germ hC ih fy gy yc path fV vp (by linarith)
    _ (mul_pos (by norm_num : (0:ℚ)<1/2) pos) (germ_comp pos chart back)
  exact ⟨d,j,e ▸ path⟩

end
end FusibleNumber.TheoremC.HeightBridge.EB
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.smaller_seed_grade
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.cell_fusion_pure_drop

#print axioms FusibleNumber.TheoremC.HeightBridge.EB.pure_grade_of_height
