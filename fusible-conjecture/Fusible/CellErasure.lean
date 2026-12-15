module

public import Fusible.GridVisit

@[expose] public section

namespace FusibleNumber.TheoremC.HeightBridge.EB
open GapA2 Cell EnxLimit Freeze
open FusibleNumber.Theorem6 (bit)
noncomputable section

/-- A prefix of actual canonical steps staying at or above a given floor. -/
inductive CellTrace (floor : ℚ) : ℚ → ℕ → ℚ → Prop
  | nil (x : ℚ) : CellTrace floor x 0 x
  | step {x d z} : floor ≤ x → CellTrace floor (T x) d z → CellTrace floor x (d+1) z

theorem CellTrace.at_end {f x z : ℚ} {d : ℕ} (w : CellTrace f x d z) : T^[d] x = z := by
  induction w with
  | nil => rfl
  | step _ _ ih => rw [Function.iterate_succ_apply]; exact ih

theorem CellTrace.lower {f g x z : ℚ} {d : ℕ} (w : CellTrace f x d z) (gf : g ≤ f) :
    CellTrace g x d z := by
  induction w with
  | nil => exact .nil _
  | step h _ ih => exact .step (gf.trans h) ih

theorem CellTrace.append {f x y z : ℚ} {d e : ℕ} (w : CellTrace f x d y)
    (w' : CellTrace f y e z) : CellTrace f x (d+e) z := by
  induction w with
  | nil => simpa using w'
  | step _ _ ih => simpa [Nat.succ_add] using CellTrace.step ‹_› (ih w')

theorem CellTrace.drop {C x y z : ℚ} {d e : ℕ} (w : CellTrace C x d y) (h : DropC C y e z) :
    DropC C x (d+e) z := by
  induction w with
  | nil => simpa using h
  | step hC _ ih => simpa [Nat.succ_add] using DropC.step hC (ih h)

private theorem cell_ge_plus_one (y : ℚ) (n : ℕ) : y+1 ≤ cellR y n := by
  have := div_le_self (gapOf_pos y).le (one_le_pow₀ (by norm_num : (1:ℚ) ≤ 2) : 1 ≤ (2:ℚ)^n)
  unfold cellR
  linarith

private theorem exact_grid_succ {b : ℚ} (fb : IsFusible b) {k : ℕ}
    (grid : EnxLimit.Grid (S b) k) : hmax b+1 ≤ k := by
  by_contra! small
  have g := gSub (gUp grid (by omega : k ≤ hmax b)) (Splits.gridF fb le_rfl)
  rw [show S b - b = 1/2^(hmax b+1) by unfold S gapOf; ring] at g
  exact Splits.not_grid_half _ g

/-- A visit removing a binary unit from the base, counting both transitions
and the index at arrival. At a limit any column on the indicated grid can
be selected. At a successor the column must be the last digit. -/
theorem counted_cell_erasure {y : ℚ} (fy : IsFusible y) (y0 : 0 < y) (n k : ℕ)
    (grid : EnxLimit.Grid y k) (cap : k ≤ hmax y+n+1)
    (choice : IsSucc y → ∀ j < k, ¬ EnxLimit.Grid y j) :
    ∃ d m, IsFusible (y-bit k) ∧ CellTrace (y-bit k+1) (cellR y n) d (cellR (y-bit k) m) ∧
      0 < d ∧ hmax y+n+1-k ≤ m ∧ (¬ IsSucc y → hmax y+n+1-k+1 ≤ d) := by
  suffices aux : ∀ s : {x : ℚ // IsFusible x}, 0 < s.val → ∀ n k, EnxLimit.Grid s.val k →
      k ≤ hmax s.val+n+1 → (IsSucc s.val → ∀ j < k, ¬ EnxLimit.Grid s.val j) →
      ∃ d m, IsFusible (s.val-bit k) ∧ CellTrace (s.val-bit k+1) (cellR s.val n) d (cellR (s.val-bit k) m) ∧
        0 < d ∧ hmax s.val+n+1-k ≤ m ∧ (¬ IsSucc s.val → hmax s.val+n+1-k+1 ≤ d) from
    aux ⟨y,fy⟩ y0 n k grid cap choice
  intro s
  induction s using wellFounded_lt.induction with
  | h s previous =>
    intro pos n k grid cap choice
    have occ := s.property
    by_cases succ : IsSucc s.val
    · obtain ⟨b,fb,he⟩ := succ
      have yh : hmax s.val = hmax b+1 := he ▸ hmax_succ fb
      have hk : k = hmax b+1 := by
        apply le_antisymm
        · by_contra! bad
          exact choice ⟨b,fb,he⟩ _ bad (Splits.gridF occ yh.le)
        · exact exact_grid_succ fb (by change EnxLimit.Grid (b+gapOf b) k; rwa [← he])
      have target : s.val-bit k = b := by rw [he,hk]; unfold gapOf bit; ring
      refine ⟨1,n+1,target.symm ▸ fb,?_,by decide,by omega,fun h => (h ⟨b,fb,he⟩).elim⟩
      apply CellTrace.step (by linarith [cell_ge_plus_one s.val n,Theorem6.bit_pos k])
      rw [target,T_cellR occ,SE1.gap_half yh,he]
      have eq : cellR b (n+1) = b+gapOf b+1-gapOf b/2/2^n := by unfold cellR; ring
      rw [eq]
      exact .nil _
    · let M := hmax s.val+n+1
      change k ≤ M at cap
      have each : ∀ t ≤ M, EnxLimit.Grid s.val (M-t) →
          ∃ d m, IsFusible (s.val-bit (M-t)) ∧
            CellTrace (s.val-bit (M-t)+1) (cellR s.val n) d (cellR (s.val-bit (M-t)) m) ∧ t+1 ≤ d ∧ t ≤ m := by
        intro t
        induction t with
        | zero =>
          intro _ g
          simp only [Nat.sub_zero] at *
          have f := limit_sub_grid occ pos succ g
          refine ⟨1,0,f,?_,by decide,by decide⟩
          apply CellTrace.step (by linarith [cell_ge_plus_one s.val n,Theorem6.bit_pos M])
          rw [T_cellR occ]
          have cell : cellR (s.val-bit M) 0 = s.val+1-gapOf s.val/2^n := by
            unfold cellR bit M gapOf; ring
          rw [cell]
          exact .nil _
        | succ t rec =>
          intro tm g
          let u := M-(t+1)
          have eu : M-t = u+1 := by dsimp [u]; omega
          have gy : EnxLimit.Grid s.val u := g
          obtain ⟨d,m,fz,visit,dt,mt⟩ := rec (by omega) (gUp gy (by omega : u ≤ M-t))
          rw [eu] at fz visit
          let z := s.val-bit (u+1)
          have gz : EnxLimit.Grid z (u+1) := gSub (gUp gy (by omega)) (gPow _ _ le_rfl)
          have exactz : ∀ j < u+1, ¬ EnxLimit.Grid z j := by
            intro j hj gj
            have both := gSub gy (gUp gj (by omega : j ≤ u))
            rw [show s.val-z = bit (u+1) by dsimp [z]; ring] at both
            exact Splits.not_grid_half _ both
          have hz : u+1 ≤ hmax z := by
            by_contra! bad
            exact exactz _ bad (Splits.gridF fz le_rfl)
          have gzero : EnxLimit.Grid 0 u := ⟨0,by simp⟩
          have lower := gStep gzero gy pos
          have half : bit u = bit (u+1)+bit (u+1) := by unfold bit; ring
          have zp : 0 < z := by
            change 0+bit u ≤ s.val at lower
            dsimp only [z]
            linarith [Theorem6.bit_pos (u+1)]
          have dec := previous ⟨z,fz⟩ (sub_lt_self _ (Theorem6.bit_pos (u+1))) zp
            m (u+1) gz (by change u+1 ≤ hmax z+m+1; omega) (fun _ => exactz)
          obtain ⟨e,b,fb,step,ep,big,-⟩ := dec
          change CellTrace (z-bit (u+1)+1) (cellR z m) e (cellR (z-bit (u+1)) b) at step
          change hmax z+m+1-(u+1) ≤ b at big
          have target : z-bit (u+1) = s.val-bit u := by dsimp [z]; linarith
          rw [target] at step
          refine ⟨d+e,b,target ▸ fb,?_,by omega,by omega⟩
          exact (visit.lower (by change s.val-bit u+1 ≤ s.val-bit (u+1)+1
                                 linarith [Theorem6.bit_pos (u+1)])).append step
      obtain ⟨d,m,f,e,hd,hm⟩ := each (M-k) (by omega) (by simpa [Nat.sub_sub_self cap] using grid)
      rw [Nat.sub_sub_self cap] at f e
      exact ⟨d,m,f,e,by omega,hm,fun _ => hd⟩

/-- A grid base is visited without crossing below it. If the target lies
on a strictly coarser grid, a strict descent arrives at positive index. -/
theorem grid_visit_trace {a y : ℚ} (fa : IsFusible a) (fy : IsFusible y) (az : 0 ≤ a)
    (le : a ≤ y) (n k : ℕ) (ga : EnxLimit.Grid a k) (cap : k ≤ hmax y+n+1) :
    ∃ d m, CellTrace (a+1) (cellR y n) d (cellR a m) ∧ hmax y+n+1 ≤ hmax a+m+1 ∧
      (a < y → k < hmax y+n+1 → 0 < m) := by
  suffices aux : ∀ s : {z : ℚ // IsFusible z}, a ≤ s.val → ∀ n, k ≤ hmax s.val+n+1 →
      ∃ d m, CellTrace (a+1) (cellR s.val n) d (cellR a m) ∧ hmax s.val+n+1 ≤ hmax a+m+1 ∧
        (a < s.val → k < hmax s.val+n+1 → 0 < m) from aux ⟨y,fy⟩ le n cap
  intro s
  induction s using wellFounded_lt.induction with
  | h s rec =>
    intro le n cap
    rcases le.eq_or_lt with eq | lt
    · rw [← eq]
      exact ⟨0,n,.nil _,le_rfl,fun h => (lt_irrefl _ h).elim⟩
    have start : a+1 ≤ cellR s.val n := by linarith [cell_ge_plus_one s.val n]
    by_cases succ : IsSucc s.val
    · obtain ⟨b,fb,eq⟩ := succ
      have hb : hmax s.val = hmax b+1 := eq ▸ hmax_succ fb
      have ab : a ≤ b := by
        by_contra! bad
        exact (succ_eq fb).2 a fa ⟨bad,by change a < b+gapOf b; rwa [← eq]⟩
      have move : T (cellR s.val n) = cellR b (n+1) := by
        rw [T_cellR s.property,SE1.gap_half hb,eq]; unfold cellR; ring
      rcases ab.eq_or_lt with same | lower
      · exact ⟨1,n+1,.step start (by rw [move,same]; exact .nil _),by rw [same,hb]; omega,by omega⟩
      · obtain ⟨d,m,path,prec,positive⟩ := rec ⟨b,fb⟩ (by change b < s.val; rw [eq]; linarith [gapOf_pos b])
          lower.le (n+1) (by change k ≤ hmax b+(n+1)+1; omega)
        change hmax b+(n+1)+1 ≤ _ at prec
        exact ⟨d+1,m,.step start (move.symm ▸ path),by omega,fun _ fine => positive lower (by
          change k < hmax b+(n+1)+1; omega)⟩
    · let M := hmax s.val+n+1
      have gy : EnxLimit.Grid s.val M := Splits.gridF s.property (by dsimp [M]; omega)
      have fb := limit_sub_grid s.property (az.trans_lt lt) succ gy
      let b := s.val-bit M
      have ab : a ≤ b := by
        have room := gStep (gUp ga cap) gy lt
        change a+bit M ≤ s.val at room; dsimp [b]; linarith
      have move : T (cellR s.val n) = cellR b 0 := by
        rw [T_cellR s.property]; unfold cellR b M bit gapOf; ring
      have hm := sub_grid_unit_height s.property n fb
      change M ≤ hmax b at hm
      obtain ⟨d,m,path,prec,positive⟩ := rec ⟨b,fb⟩ (sub_lt_self _ (Theorem6.bit_pos M)) ab 0
        (by change k ≤ hmax b+0+1; change k ≤ M at cap; omega)
      change hmax b+0+1 ≤ _ at prec
      refine ⟨d+1,m,.step start (move.symm ▸ path),by change M ≤ _; omega,fun _ fine => ?_⟩
      have ne : a ≠ b := by
        intro same
        have diff := gSub (Splits.gridF s.property (show hmax s.val ≤ hmax s.val+n by omega))
          (gUp ga (show k ≤ hmax s.val+n by omega))
        rw [same,show s.val-b = bit M by dsimp [b]; ring] at diff
        exact Splits.not_grid_half _ diff
      exact positive (lt_of_le_of_ne ab ne) (by change k < hmax b+0+1; change k < M at fine; omega)

end
end FusibleNumber.TheoremC.HeightBridge.EB
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.counted_cell_erasure

#print axioms FusibleNumber.TheoremC.HeightBridge.EB.grid_visit_trace
