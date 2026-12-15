module

public import Fusible.AnchorProof

@[expose] public section

/-! Integer-cut grades from the precision of any visited pure cell. -/

namespace FusibleNumber.TheoremC.HeightBridge.EB
open GapA2 Cell EnxLimit Freeze
noncomputable section

/-- Lowering a grid point by its next fine unit gives a point whose height,
when it is fusible, is at least the exponent of that unit. -/
theorem sub_grid_unit_height {y : ℚ} (hy : IsFusible y) (n : ℕ)
    (hf : IsFusible (y - 1 / 2^(hmax y + n + 1))) :
    hmax y + n + 1 ≤ hmax (y - 1 / 2^(hmax y + n + 1)) := by
  by_contra! bad
  have g := gSub (Splits.gridF hy (show hmax y ≤ hmax y + n by omega))
    (Splits.gridF hf (show hmax (y - 1 / 2^(hmax y+n+1)) ≤ hmax y+n by omega))
  rw [sub_sub_cancel] at g
  exact Splits.not_grid_half _ g

/-- Starting at any cell above the integer gate, the first drop is pure
and its grade is at least the initial cell precision. -/
theorem cell_drop_grade {C : ℕ} (hC : 1 ≤ C) {y : ℚ} (hy : IsFusible y)
    (hGy : (C : ℚ)-1 ≤ y) (n : ℕ) :
    ∃ d j, DropC C (cellR y n) d (Dp C j) ∧ hmax y+n+1 ≤ j := by
  let G := (C : ℚ)-1
  have hf : IsFusible G := predC_fusible hC
  have gG (k : ℕ) : EnxLimit.Grid G k := by
    apply gUp (n := 0) _ (Nat.zero_le k)
    exact ⟨(C : ℤ)-1, by dsimp [G]; push_cast; ring⟩
  suffices allCells : ∀ s : {y : ℚ // IsFusible y}, G ≤ s.val → ∀ n,
      ∃ d j, DropC C (cellR s.val n) d (Dp C j) ∧ hmax s.val+n+1 ≤ j from
    allCells ⟨y, hy⟩ hGy n
  intro s
  induction s using wellFounded_lt.induction with
  | h s rec =>
    intro hlo n
    have fy := s.property
    have gp := gapOf_pos s.val
    have hcell : (C : ℚ) ≤ cellR s.val n := by
      have hdiv : gapOf s.val / 2^n ≤ gapOf s.val := div_le_self gp.le (one_le_pow₀ (by norm_num))
      unfold cellR
      dsimp [G] at hlo
      linarith
    rcases hlo.eq_or_lt with he | ht
    · obtain ⟨d, hd⟩ : ∃ d, DropC C (cellR G n) d (Dp C (hmax G+1+n)) :=
        ⟨1, run_drop (G := G) rfl hf 0 n⟩
      rw [← he]
      exact ⟨d, _, hd, by omega⟩
    · have C1 : (1 : ℚ) ≤ C := by exact_mod_cast hC
      have y0 : 0 < s.val := by dsimp [G] at ht; linarith
      by_cases hs : IsSucc s.val
      · obtain ⟨b, fb, hb⟩ := hs
        have blo : G ≤ b := by
          by_contra! bad
          exact (succ_eq fb).2 _ hf ⟨bad, by change G < b + gapOf b; rwa [← hb]⟩
        have bh : hmax s.val = hmax b + 1 := hb ▸ hmax_succ fb
        have step : T (cellR s.val n) = cellR b (n+1) := by
          rw [T_cellR fy, SE1.gap_half bh, hb]
          unfold cellR
          ring
        have blt : b < s.val := by linarith [gapOf_pos b]
        obtain ⟨d, j, path, score⟩ := rec ⟨b, fb⟩ blt blo (n+1)
        change hmax b+(n+1)+1 ≤ j at score
        exact ⟨d+1, j, .step hcell (step.symm ▸ path), by omega⟩
      · let k := hmax s.val+n+1
        let b := s.val-1/2^k
        have gy : EnxLimit.Grid s.val k := Splits.gridF fy (by dsimp [k]; omega)
        have fb : IsFusible b := limit_sub_grid fy y0 hs gy
        have blt : b < s.val := sub_lt_self _ (by positivity)
        have blo : G ≤ b := by
          have := gStep (gG k) gy ht
          dsimp [b]; linarith
        have step : T (cellR s.val n) = cellR b 0 := by
          rw [T_cellR fy]
          unfold cellR b k gapOf
          ring
        obtain ⟨d, j, path, score⟩ := rec ⟨b, fb⟩ blt blo 0
        have hk : k ≤ hmax b := sub_grid_unit_height fy n fb
        change hmax b+0+1 ≤ j at score
        exact ⟨d+1, j, .step hcell (step.symm ▸ path), by change k ≤ j; omega⟩

/-- A parent which is a cell of sufficient precision meets the exact
operand grade table on either family, for every anchor and index. -/
theorem graded_of_parent_cell {C : ℕ} {P v F g L : ℚ} {n K : ℕ} {run : Bool}
    (row : GRRow C P v F g n L K run) {i : ℕ} (hc : P = cellR (base P) i)
    (hp : opIdx C L K run ≤ hmax (base P)+i+1) : Graded C P L K run := by
  have hC := row.C3
  have C1 : 1 ≤ C := by omega
  have C1' : (1 : ℚ) ≤ C := by exact_mod_cast C1
  have bp := base_spec (C1'.trans row.P_ge)
  have floor := bp.2.2 _ (predC_fusible C1) (by linarith [row.P_ge])
  obtain ⟨d,j,path,hj⟩ := cell_drop_grade C1 bp.1 floor i
  exact ⟨j,d,hp.trans hj,hc.symm ▸ path⟩

end
end FusibleNumber.TheoremC.HeightBridge.EB

#print axioms FusibleNumber.TheoremC.HeightBridge.EB.cell_drop_grade
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.graded_of_parent_cell
