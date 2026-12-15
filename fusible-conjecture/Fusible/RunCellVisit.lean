module

public import Fusible.ClockRunIdxProof
public import Fusible.LeftGerm

@[expose] public section

/-! The run cell forced by the shifted operand on a RUN row. -/

namespace FusibleNumber.TheoremC.HeightBridge.EB
open GapA2 Cell EnxLimit Freeze LeftGerm
noncomputable section

private def Visit (C G x : ℚ) (d : ℕ) (z : ℚ) : Prop :=
  ∃ a e k, d = a + e ∧ T^[a] x = runPt G k + 1 ∧ DropC C (runPt G k + 1) e z

private theorem visit_step {C G x z : ℚ} {d : ℕ} (h : Visit C G (T x) d z) :
    Visit C G x (d + 1) z := by
  obtain ⟨a, e, k, hd, ht, he⟩ := h
  exact ⟨a+1, e, k, by omega, (Function.iterate_succ_apply T a x).trans ht, he⟩

private theorem cell_iv {y : ℚ} (hy : IsFusible y) (n : ℕ) :
    InIv y (S y) (cellR y n) n := by
  apply iv_of hy n le_rfl
  have hp : 0 < gapOf y / 2 ^ n := div_pos (gapOf_pos y) (by positivity)
  rw [show gapOf y / 2 ^ (n+1) = gapOf y / 2 ^ n / 2 by ring]
  linarith

private theorem cell_edge (y : ℚ) (n : ℕ) :
    cellR y n = TheoremC.edge y (S y) n := by unfold cellR TheoremC.edge S; ring

private theorem base_one_le_cell (y : ℚ) (n : ℕ) : y + 1 ≤ cellR y n := by
  have := div_le_self (gapOf_pos y).le (one_le_pow₀ (by norm_num : (1 : ℚ) ≤ 2) (n := n))
  unfold cellR
  linarith

/-- Every nonzero cell base has a cell as its next state. At a limit base the
new index is zero; at a successor base the index increases by one. -/
private theorem next_cell {y : ℚ} (hy : IsFusible y) (hy0 : 0 < y) (n : ℕ) :
    ∃ b m, IsFusible b ∧ T (cellR y n) = cellR b m := by
  rw [T_cellR hy n]
  by_cases hs : IsSucc y
  · obtain ⟨b, hb, rfl⟩ := hs
    rw [SE1.gap_half (y := b) (z := b + gapOf b) (hmax_succ hb)]
    exact ⟨b, n+1, hb, by unfold cellR; ring⟩
  · let q := hmax y + 1 + n
    have hf := limit_sub_grid hy hy0 hs ((fusH_hmax hy).dyadic q (by dsimp [q]; omega))
    exact ⟨_, 0, hf, by unfold cellR gapOf; dsimp [q]; ring⟩

private theorem Z_fus {G : ℚ} (hf : IsFusible G) : IsFusible (Z G) := by
  simpa only [Z, Splits.two_gap] using runlim hf

private theorem step_from_Z {G : ℚ} {C : ℕ} (hC : 3 ≤ C) (hG : G = (C : ℚ)-1)
    (hf : IsFusible G) (n : ℕ) : T (cellR (Z G) n) = runPt G (n+2) + 1 := by
  rw [T_cellR (Z_fus hf), (runPt_facts hf (n+2)).2.2,
    SE1.gap_half (y := G) (z := Z G) (hZ_run hC hG)]
  unfold Z
  ring

/-- Once a cell with base at least Z(G) is reached, the grid barrier keeps
all subsequent cell bases above or at Z(G) until the run is reached. -/
private theorem visit_from_cell {G : ℚ} {C : ℕ} (hC : 3 ≤ C) (hG : G = (C : ℚ)-1)
    (hf : IsFusible G) {x z : ℚ} {d : ℕ} (hd : DropC C x d z) :
    ∀ y n, IsFusible y → Z G ≤ y → x = cellR y n → Visit C G x d z := by
  have hC' : (3 : ℚ) ≤ C := by exact_mod_cast hC
  have gp := gapOf_pos G
  induction hd with
  | @here x hx =>
    intro y n _ hy he
    have := base_one_le_cell y n
    dsimp [Z] at hy
    exfalso; linarith
  | @step x j z hx tail ih =>
    intro y n hy hzy he
    subst x
    rcases hzy.eq_or_lt with rfl | hlt
    · have ht := step_from_Z hC hG hf n
      exact ⟨1, j, n+2, by omega, ht, ht ▸ tail⟩
    · have hbase := (Barrier.spec (cell_iv hy n)).1
      have hT := T_ge_ZG (N := (C : ℤ)-1) (by rw [hG]; push_cast; ring) hf (by linarith)
        (le_trans (by linarith : Z G + 1 ≤ y + 1) (base_one_le_cell y n))
        (by rw [hbase]; exact ne_of_gt hlt)
      have hzl : 0 < Z G := by unfold Z; linarith
      obtain ⟨b, m, hb, hm⟩ := next_cell hy (by linarith) n
      apply visit_step
      apply ih b m hb _ hm
      have ht1 : 1 ≤ T (cellR y n) := by change Z G + 1 ≤ _ at hT; linarith
      have bnd := (base_spec ht1).2.2 _ (Z_fus hf) (by change Z G + 1 ≤ _ at hT; linarith)
      rwa [hm, (Barrier.spec (cell_iv hb m)).1] at bnd

/-- A germ from Z(G)+1 prevents an interior path from dropping below C before
meeting a cell whose base is at least Z(G). -/
private theorem visit_from_germ {G P : ℚ} {C : ℕ} (hC : 3 ≤ C) (hG : G = (C : ℚ)-1)
    (hf : IsFusible G) (hP : IH P) {x z : ℚ} {d : ℕ} (hd : DropC C x d z) :
    IsFusible x → x ≤ P → Z G - 1 < x →
    ∀ lam, 0 < lam → Germ (Z G + 1) x lam → Visit C G x d z := by
  have hC' : (3 : ℚ) ≤ C := by exact_mod_cast hC
  have gp := gapOf_pos G
  have gq := gap_le_quarter hf (by linarith : 0 < G)
  have hzf := Z_fus hf
  induction hd with
  | @here x hlt =>
    intro hx _ hlo lam hl germ
    exact (germ_absurd hzf hx hl (by unfold Z; linarith) hlo germ).elim
  | @step x j z hx tail ih =>
    intro hxf hle hlo lam hl germ
    have h1 : 1 ≤ x := by linarith
    have iv := strip_spec h1
    by_cases he : x = TheoremC.edge (base x) (S (base x)) (idx x)
    · obtain ⟨mu, hm, chart⟩ := germ_cell_fwd hP hle iv he
      have hb := base_spec h1
      have hgb := hb.2.2 G hf (by linarith)
      apply visit_from_cell hC hG hf (.step hx tail) (base x) (idx x) hb.1 _ (he.trans (cell_edge _ _).symm)
      by_contra! hbad
      exact germ_absurd hzf (add_one hb.1) (mul_pos hm hl) (by linarith)
        (by unfold Z; linarith) (germ_comp hl germ chart)
    · have hint : TheoremC.edge (base x) (S (base x)) (idx x) < x :=
        lt_of_le_of_ne iv.2.2.2.2.1 (Ne.symm he)
      have chart := germ_fwd hP hle iv hint
      apply visit_step
      apply ih (membership hxf iv (fun w hw hwx => hP w hw (hwx.trans_le hle)))
        ((T_lt h1).le.trans hle) _ (2*lam) (mul_pos two_pos hl) (germ_comp hl germ chart)
      rcases lt_or_ge (T x) (C : ℚ) with ht | ht
      · have hland := land_ge (by omega : 1 ≤ C) hx ht
        rw [← hG] at hland
        unfold Z; linarith
      · unfold Z; linarith

/-- Bounds on the shifted cell base used by both GATE and RUN. -/
theorem cbase_bounds {C : ℕ} (hC : 3 ≤ C) (run : Bool) :
    IsFusible (cbase C run) ∧ (C : ℚ)-1 ≤ cbase C run ∧
    cbase C run ≤ (C : ℚ)-1/2 ∧ cbase C run+gapOf (cbase C run) < C := by
  let G := (C : ℚ)-1
  have hf : IsFusible G := predC_fusible (by omega)
  have c3 : (3 : ℚ) ≤ C := by exact_mod_cast hC
  have gq := gap_le_quarter hf (by dsimp [G]; linarith : 0 < G)
  have gp := gapOf_pos G
  cases run with
  | false =>
    change IsFusible G ∧ G ≤ G ∧ G ≤ _ ∧ G+gapOf G < _
    exact ⟨hf, le_rfl, by dsimp [G]; linarith, by dsimp [G] at *; linarith⟩
  | true =>
    change IsFusible (Z G) ∧ G ≤ Z G ∧ Z G ≤ _ ∧ Z G+gapOf (Z G) < _
    have gz : gapOf (Z G) = gapOf G/2 := SE1.gap_half (hZ_run hC (G := G) rfl)
    rw [gz]
    exact ⟨Z_fus hf, by unfold Z; linarith, by dsimp [Z,G] at *; linarith,
      by dsimp [Z,G] at *; linarith⟩

/-- On either family, undo the shift between the operands. The resulting
legal fusion transports a left germ from the displayed cell to the parent. -/
theorem row_parent_germ {C : ℕ} {P v F g L : ℚ} {n K : ℕ} {run : Bool}
    (row : GRRow C P v F g n L K run) :
    ∃ mu > 0, Germ (cbase C run+1) P mu := by
  have cb := cbase_bounds row.C3 run
  have hzf := cb.1
  obtain ⟨m, hK⟩ : ∃ m, K = m+1 := ⟨K-1, by have := row.K1; omega⟩
  have eqcell : F + gapOf L = cellR (cbase C run) m := by
    have hc := row.cell
    rw [hK] at hc
    change F + gapOf L = S (cbase C run) + 1 - 1 / 2 ^ (hmax (cbase C run) + (m+1)) at hc
    rw [hc]
    unfold cellR S gapOf
    ring
  have hlg : g = L + gapOf L := row.gL
  have val := row.input.split.value
  have hp : (L + cellR (cbase C run) m + 1)/2 = P := by linarith
  have leg : |cellR (cbase C run) m - L| < 1 := by
    have hl := row.CL
    have hfg := (abs_lt.mp row.input.split.valid).1
    have gpos := gapOf_pos L
    have upper : cellR (cbase C run) m < C + 1 := by
      have tpos : 0 < gapOf (cbase C run) / 2^m := div_pos (gapOf_pos _) (by positivity)
      unfold cellR
      linarith [cb.2.2.2]
    exact abs_lt.mpr ⟨by linarith, by linarith⟩
  obtain ⟨mu, hmu, chart⟩ := germ_cell_back (cell_iv hzf m) (cell_edge _ _)
  have back := germ_back row.fusL leg
  rw [hp] at back
  exact ⟨_,mul_pos (by norm_num : (0 : ℚ) < 1/2) hmu, germ_comp hmu chart back⟩

theorem runCellEntry_holds : RunCellEntry := by
  intro C P v F g n L K row d z hd
  let G := (C : ℚ)-1
  have hC := row.C3
  have hC' : (3 : ℚ) ≤ C := by exact_mod_cast hC
  have hf : IsFusible G := predC_fusible (by omega)
  have gq := gap_le_quarter hf (by dsimp [G]; linarith : 0 < G)
  obtain ⟨mu, hmu, germ⟩ := row_parent_germ row
  have hP := P_gt_half row
  have ht : T P = ref P v n := T_eq row.input.iv
  have path : DropC C P (d+1) z := .step (by linarith) (ht.symm ▸ hd)
  obtain ⟨a, e, k, ha, he, tail⟩ := visit_from_germ hC (G := G) rfl hf row.ih path
    row.input.lim.1 le_rfl (by dsimp [Z, G] at gq ⊢; linarith) mu hmu germ
  cases a with
  | zero =>
    change P = runPt G k + 1 at he
    rw [(runPt_facts hf k).2.2] at he
    have : 0 < 2 * gapOf G / 2^k := div_pos (mul_pos two_pos (gapOf_pos _)) (by positivity)
    dsimp [G] at *
    exfalso; linarith
  | succ a =>
    rw [Function.iterate_succ_apply, ht] at he
    exact ⟨a, e, k, by omega, he, tail⟩

theorem clockRun_holds : ClockRun := clockRun_of_idx (clockRunIdx_of_entry runCellEntry_holds)

theorem item3_of_grades (r1 : GradeRun1) (mg : GradeMidGrid)
    (md : GradeMidDirect) (mc : GradeMidCross) (tl : GradeTail) : Item3 :=
  item3_of_steps_entry runCellEntry_holds r1 mg md mc tl

end
end FusibleNumber.TheoremC.HeightBridge.EB

#print axioms FusibleNumber.TheoremC.HeightBridge.EB.runCellEntry_holds
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.clockRun_holds
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.item3_of_grades
