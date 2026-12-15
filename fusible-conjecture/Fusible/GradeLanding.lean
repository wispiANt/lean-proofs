module

public import Fusible.CellGrade
public import Fusible.RunCellVisit

@[expose] public section

namespace FusibleNumber.TheoremC.HeightBridge.EB
open GapA2 Cell EnxLimit Freeze LeftGerm
noncomputable section

/-- Smaller Good suffices to construct a finite drop, even when the path
starts at the induction parent. At the parent only membership is needed. -/
theorem drop_exists_below_parent {C P : ℚ} (hC : 1 ≤ C) (ih : IH P)
    (x : ℚ) (fx : IsFusible x) (hle : x ≤ P) : ∃ d z, DropC C x d z := by
  suffices aux : ∀ s : {u : ℚ // IsFusible u}, s.val ≤ P → ∃ d z, DropC C s.val d z from
    aux ⟨x,fx⟩ hle
  intro s
  induction s using wellFounded_lt.induction with
  | h s rec =>
    intro hs
    by_cases hcut : s.val < C
    · exact ⟨0, _, .here hcut⟩
    · have sc := le_of_not_gt hcut
      have h1 := hC.trans sc
      have ft : IsFusible (T s.val) := membership s.property (strip_spec h1)
        (fun y fy hy => ih y fy (hy.trans_le hs))
      have hl := T_lt h1
      obtain ⟨d, z, path⟩ := rec ⟨_, ft⟩ hl (hl.le.trans hs)
      exact ⟨d+1, z, .step sc path⟩

/-- A germ starting at the shifted base cannot descend through only
interiors to the first drop. At the first cell its precision supplies
a lower bound on the actual grade. -/
theorem grade_from_germ {C : ℕ} (c3 : 3 ≤ C) {P c x z : ℚ} {d : ℕ}
    (ih : IH P) (fc : IsFusible c) (clo : (C : ℚ)-1 ≤ c) (chi : c ≤ (C : ℚ)-1/2)
    (path : DropC C x d z) : IsFusible x → x ≤ P → c-1 < x →
    ∀ mu, 0 < mu → Germ (c+1) x mu →
    ∃ t y i j, T^[t] x = cellR y i ∧ IsFusible y ∧ c ≤ y ∧
      hmax y+i+1 ≤ j ∧ z = Dp C j := by
  have c3' : (3 : ℚ) ≤ C := by exact_mod_cast c3
  have C1 : 1 ≤ C := by omega
  have fG := predC_fusible C1
  have gb := gap_le_quarter fG (by linarith)
  induction path with
  | @here x hxc =>
    intro fx _ hlo mu hm germ
    exact (germ_absurd fc fx hm (by linarith) hlo germ).elim
  | @step x d z hxc tail rec =>
    intro fx hle hlo mu hm germ
    have x1 : 1 ≤ x := by linarith
    have iv := strip_spec x1
    have bx := base_spec x1
    have gbx := bx.2.2 _ fG (by linarith)
    by_cases edgeEq : x = TheoremC.edge (base x) (S (base x)) (idx x)
    · have cellEq : x = cellR (base x) (idx x) := by
        apply edgeEq.trans
        unfold TheoremC.edge S cellR
        ring
      obtain ⟨lam, hl, chart⟩ := germ_cell_fwd ih hle iv edgeEq
      have cbaseLe : c ≤ base x := by
        by_contra! bad
        exact germ_absurd fc (add_one bx.1) (mul_pos hl hm) (by linarith)
          (by linarith) (germ_comp hm germ chart)
      obtain ⟨e,j,drop,score⟩ := cell_drop_grade C1 bx.1 gbx (idx x)
      have p : DropC C x e (Dp C j) := cellEq.symm ▸ drop
      exact ⟨0, _, _, j, cellEq, bx.1, cbaseLe, score, (dropC_unique (.step hxc tail) p).2⟩
    · have interior : TheoremC.edge (base x) (S (base x)) (idx x) < x :=
        lt_of_le_of_ne iv.2.2.2.2.1 (Ne.symm edgeEq)
      have chart := germ_fwd ih hle iv interior
      have ft : IsFusible (T x) := membership fx iv (fun y fy hy => ih y fy (hy.trans_le hle))
      have hl : c-1 < T x := by
        rcases lt_or_ge (T x) (C : ℚ) with ht | ht
        · have := land_ge C1 hxc ht
          linarith
        · linarith
      obtain ⟨t,y,i,j,eqt,fy,cy,score,hz⟩ := rec ft ((T_lt x1).le.trans hle) hl _
        (mul_pos two_pos hm) (germ_comp hm germ chart)
      exact ⟨t+1, y, i, j, (Function.iterate_succ_apply T t x).trans eqt, fy, cy, score, hz⟩

/-- Every admitted GATE or RUN row reaches a cell at or above its indicated
base and drops at a pure grade at least as large as that cell's precision. -/
theorem row_pure_landing {C : ℕ} {P v F g L : ℚ} {n K : ℕ} {run : Bool}
    (row : GRRow C P v F g n L K run) :
    ∃ d j t y i, DropC C P d (Dp C j) ∧ T^[t] P = cellR y i ∧
      IsFusible y ∧ cbase C run ≤ y ∧ hmax y+i+1 ≤ j := by
  have cb := cbase_bounds row.C3 run
  have c3 : (3 : ℚ) ≤ C := by exact_mod_cast row.C3
  obtain ⟨d,z,path⟩ := drop_exists_below_parent (by linarith : (1 : ℚ) ≤ C)
    row.ih P row.input.lim.1 le_rfl
  obtain ⟨mu, hm, germ⟩ := row_parent_germ row
  obtain ⟨t,y,i,j,eqt,fy,cy,hj,hz⟩ := grade_from_germ row.C3 row.ih cb.1 cb.2.1 cb.2.2.1
    path row.input.lim.1 le_rfl (by linarith [cb.2.2.1,row.P_ge]) mu hm germ
  exact ⟨d,j,t,y,i,hz ▸ path,eqt,fy,cy,hj⟩

end
end FusibleNumber.TheoremC.HeightBridge.EB

#print axioms FusibleNumber.TheoremC.HeightBridge.EB.row_pure_landing
