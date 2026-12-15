module

public import Fusible.GradeRace

@[expose] public section

namespace FusibleNumber.TheoremC.HeightBridge.EB
open GapA2 Cell EnxLimit Freeze
noncomputable section

/-- Both canonical paths reach a common base. The reference's index lead
buys one height unit at the landing and one time unit per limit departure,
per unit of index lead. This budget can pay a longer operand prefix. -/
def MatchedCells (C : ℕ) (r F : ℚ) : Prop :=
  ∃ a b y n e d j l, IsFusible y ∧
    CellTrace 1 r a (cellR y (n+e)) ∧ CellTrace 1 F b (cellR y n) ∧
    CellItinerary C y n d j l ∧ b ≤ a + e*l + e

theorem CellTrace.price_below {P x z : ℚ} {d : ℕ} (ih : IH P) (fx : IsFusible x)
    (xp : x < P) (path : CellTrace 1 x d z) : IsFusible z ∧ z < P ∧ hmax x = d+hmax z := by
  induction path with
  | nil => exact ⟨fx,xp,by simp⟩
  | @step x d z above rest rec =>
    have price := ih _ fx xp _ _ _ (strip_spec above)
    change IsFusible (T x) ∧ hmax x = hmax (T x)+1 at price
    obtain ⟨f,h,e⟩ := rec price.1 ((T_lt above).trans xp)
    exact ⟨f,h,by omega⟩

private theorem landing_credit {C : ℕ} (hC : 1 ≤ C) (j e : ℕ) :
    hmax (Dp C j)+e ≤ hmax (Dp C (j+e)) := by
  induction e with
  | zero => simp
  | succ e rec =>
    rw [Nat.add_succ j e]
    exact (Nat.succ_le_succ rec).trans (hmax_dp_succ hC (j+e))

/-- Compare the total heights across the two distinct prefixes. Both
comparisons use only smaller Good and the literal counted itinerary. -/
theorem scalar_of_matched_cells {C : ℕ} (hc : 1 ≤ C) {P r F : ℚ} (ih : IH P)
    (fr : IsFusible r) (rp : r < P) (fF : IsFusible F) (fp : F < P)
    (matched : MatchedCells C r F) : hmax F ≤ hmax r := by
  obtain ⟨a,b,y,n,e,d,j,l,_,left,right,walk,budget⟩ := matched
  obtain ⟨fu,up,hu⟩ := CellTrace.price_below ih fr rp left
  obtain ⟨fv,vp,hv⟩ := CellTrace.price_below ih fF fp right
  obtain ⟨D,J,path,clock,score⟩ := counted_cell_sync hc walk e
  have c1 : (1:ℚ) ≤ C := by exact_mod_cast hc
  have upper := (priceC c1 path ih fu up).2
  have lower := (priceC c1 (walk.to_drop hc) ih fv vp).2
  have gain := landing_credit hc j e
  have endPrice : hmax (Dp C (j+e)) ≤ hmax (Dp C J) := by
    rcases score.eq_or_lt with eq | lt
    · rw [eq]
    · exact (hmax_dp_strict hc lt).le
  omega

/-- Height paid by a lead of e pure indices. At ceilings at least three,
the first extra grade also earns the quadratic adjacent-grade separation. -/
def gradeAllowance (C j e : ℕ) : ℕ :=
  e + if 3 ≤ C ∧ 1 ≤ j ∧ 1 ≤ e then (j+1)^2+3*(j+1) else 0

theorem grade_allowance_price {P : ℚ} (ih : IH P) {C : ℕ} (hc : 1 ≤ C)
    (cp : (C:ℚ) ≤ P) (j e : ℕ) : hmax (Dp C j)+gradeAllowance C j e ≤ hmax (Dp C (j+e)) := by
  unfold gradeAllowance
  split_ifs with big
  · obtain ⟨c3,j1,e1⟩ := big
    let N := C-1
    let t := j-1
    have cn : N+1=C := by dsimp [N]; omega
    have n2 : 2 ≤ N := by dsimp [N]; omega
    have ej : t+1=j := by dsimp [t]; omega
    have hp : Dp (N+1) (t+2) < P := by rw [cn]; unfold Dp; linarith [Theorem6.bit_pos (t+2)]
    have first := pure_quadratic_separation ih n2 t hp
    rw [cn,show t+2=j+1 by omega,ej] at first
    have rest := landing_credit hc (j+1) (e-1)
    rw [show j+1+(e-1)=j+e by omega] at rest
    omega
  · simpa using landing_credit hc j e

private theorem CellItinerary.above_gate {C : ℕ} {y : ℚ} {m d j l : ℕ}
    (path : CellItinerary C y m d j l) : (C:ℚ)-1 ≤ y := by
  cases path with
  | gate => exact le_rfl
  | succ f lo _ => exact lo.trans (le_add_of_nonneg_right (gapOf_pos _).le)
  | lim f ns lo _ => exact lo.trans (sub_le_self _ (Theorem6.bit_pos _).le)

/-- A certificate at possibly different bases. The relative cell precisions
supply an index lead, and a strictly higher base supplies an extra time step. -/
def OrderedCells (C : ℕ) (r F : ℚ) : Prop :=
  ∃ (a b : ℕ) (x y : ℚ) (m n e d j l : ℕ), IsFusible x ∧ IsFusible y ∧
    0 < x ∧ x ≤ y ∧ hmax x+m+e ≤ hmax y+n ∧
    CellTrace 1 r a (cellR y n) ∧ CellTrace 1 F b (cellR x m) ∧ CellItinerary C x m d j l ∧
    b ≤ a + e*l + gradeAllowance C j e + (if x < y then 1 else 0)

theorem ordered_of_matched {C : ℕ} (hC : 2 ≤ C) {r F : ℚ}
    (cert : MatchedCells C r F) : OrderedCells C r F := by
  obtain ⟨a,b,y,m,e,d,j,l,fy,up,op,path,time⟩ := cert
  have gate := path.above_gate
  have c2 : (2:ℚ) ≤ C := by exact_mod_cast hC
  exact ⟨a,b,y,y,m,m+e,e,d,j,l,fy,fy,by linarith,le_rfl,by omega,up,op,path,by simp only [lt_self_iff_false,if_false,Nat.add_zero]; unfold gradeAllowance; omega⟩

/-- The grid visit constructs the common base. The caller only compares
the two observed bases, their precisions, and the lower itinerary. -/
theorem scalar_of_ordered_cells {C : ℕ} (hc : 1 ≤ C) {P r F : ℚ} (ih : IH P)
    (fr : IsFusible r) (rp : r < P) (ff : IsFusible F) (fp : F < P)
    (cert : OrderedCells C r F) : hmax F ≤ hmax r := by
  obtain ⟨a,b,x,y,m,n,e,d,j,l,fx,fy,xp,xy,res,upper,lower,walk,time⟩ := cert
  obtain ⟨fu,up,hr⟩ := CellTrace.price_below ih fr rp upper
  obtain ⟨fv,vp,hf⟩ := CellTrace.price_below ih ff fp lower
  have gx : EnxLimit.Grid x (hmax y+n+1) := Splits.gridF fx (by omega)
  obtain ⟨t,prec,tp,weak,strong⟩ := pure_grid_visit_price ih fx fy xp xy n gx up
  have clockLead : hmax (cellR x t) + (if x<y then 1 else 0) ≤ hmax (cellR y n) := by
    split_ifs with lt
    · exact strong lt
    · simpa using weak
  let gain := t-m
  have limit : e ≤ gain := by dsimp [gain]; omega
  obtain ⟨D,J,big,cost,score⟩ := counted_cell_sync hc walk gain
  rw [show m+gain=t by dsimp [gain]; omega] at big
  have c1 : (1:ℚ) ≤ C := by exact_mod_cast hc
  have ft : IsFusible (cellR x t) := (Theorem6.edge_limit fx xp t).1
  have topPrice := (priceC c1 big ih ft tp).2
  have lowPrice := (priceC c1 (walk.to_drop hc) ih fv vp).2
  have cellAbove : (C:ℚ) ≤ cellR x m := by
    have := walk.above_gate
    have dv := div_le_self (gapOf_pos x).le (one_le_pow₀ (by norm_num : (1:ℚ) ≤ 2) : 1 ≤ (2:ℚ)^m)
    unfold cellR
    linarith
  have unit := grade_allowance_price ih hc (cellAbove.trans vp.le) j e
  have endLe : j+e ≤ J := by omega
  have price : hmax (Dp C (j+e)) ≤ hmax (Dp C J) := by
    rcases endLe.eq_or_lt with eq | lt
    · rw [eq]
    · exact (hmax_dp_strict hc lt).le
  have := Nat.mul_le_mul_right l limit
  omega

/-- Two observed cells suffice when the reference has accumulated at least
as much time, base value and grid precision as the operand. The entire
remaining walk is supplied by the erasure and synchronization theorems. -/
theorem ordered_cells_of_visits {C : ℕ} (hC : 2 ≤ C) {r F x y : ℚ} {a b m n : ℕ}
    (fx : IsFusible x) (fy : IsFusible y) (gx : (C:ℚ)-1 ≤ x) (xy : x ≤ y)
    (ref : CellTrace 1 r a (cellR y n)) (op : CellTrace 1 F b (cellR x m))
    (time : b ≤ a) (prec : hmax x+m ≤ hmax y+n) : OrderedCells C r F := by
  have c2 : (2:ℚ) ≤ C := by exact_mod_cast hC
  obtain ⟨d,j,l,walk⟩ := counted_itinerary (by omega : 1 ≤ C) fx gx m
  exact ⟨a,b,x,y,m,n,0,d,j,l,fx,fy,by linarith,xy,by omega,ref,op,walk,by simp [gradeAllowance]; omega⟩

private theorem exact_cell_grid {x : ℚ} (fx : IsFusible x) {m k : ℕ} (mp : 0 < m)
    (grid : EnxLimit.Grid (cellR x m) k) : hmax x+m+1 ≤ k := by
  by_contra! bad
  let M := hmax x+m
  have gs : EnxLimit.Grid (S x+1) M := gAdd (gAdd (Splits.gridF fx (by dsimp [M]; omega))
    (gPow (hmax x+1) M (by dsimp [M]; omega))) (gOne M)
  have both := gSub gs (gUp grid (by dsimp [M]; omega : k ≤ M))
  rw [show S x+1-cellR x m = Theorem6.bit (M+1) by unfold S cellR M gapOf Theorem6.bit; ring] at both
  exact Splits.not_grid_half _ both

/-- The first-entry precision test (equation 4). A reference whose
precision covers the operand grid and its time deficit pays even for a
translated operand cell with height much larger than its grid exponent. -/
theorem ordered_cells_of_precision {C : ℕ} (hC : 3 ≤ C) {r F x y : ℚ} {a b m n k : ℕ}
    (fx : IsFusible x) (fy : IsFusible y) (gate : (C:ℚ)-1 ≤ x) (xy : x ≤ y)
    (ref : CellTrace 1 r a (cellR y n)) (op : CellTrace 1 F b (cellR x m))
    (grid : EnxLimit.Grid (cellR x m) k) (prec : k+(b-a) ≤ hmax y+n+1)
    (tie : a < b → x = y → m = 0 → 0 < n) : OrderedCells C r F := by
  have h1 : 1 ≤ C := by omega
  have c3 : (3:ℚ) ≤ C := by exact_mod_cast hC
  have xp : 0 < x := by linarith
  obtain ⟨d,j,l,walk⟩ := counted_itinerary h1 fx gate m
  by_cases m0 : m = 0
  · subst m
    have first : cellR x 0 = x+1 := by unfold cellR; ring
    have gx : EnxLimit.Grid x k := by
      rw [first] at grid
      simpa using gSub grid (gOne k)
    obtain ⟨D,t,reach,score,pos⟩ : ∃ D t, CellTrace (x+1) (cellR y n) D (cellR x t) ∧
        hmax y+n+1 ≤ hmax x+t+1 ∧ (a<b → 0<t) := by
      rcases xy.eq_or_lt with eq | lt
      · subst y
        exact ⟨0,n,.nil _,le_rfl,fun late => tie late rfl rfl⟩
      · obtain ⟨D,t,reach,score,pos⟩ := grid_visit_trace fx fy xp.le lt.le n k gx (by omega)
        exact ⟨D,t,reach,score,fun late => pos lt (by omega)⟩
    have full := ref.append (reach.lower (by linarith : (1:ℚ) ≤ x+1))
    refine ⟨a+D,b,x,x,0,t,t,d,j,l,fx,fx,xp,le_rfl,by omega,full,op,walk,?_⟩
    simp only [lt_self_iff_false,if_false,Nat.add_zero]
    rcases le_or_gt b a with early | late
    · omega
    · obtain ⟨d',j',drop,hj⟩ := cell_drop_grade h1 fx gate 0
      have eq := grade_unique (dropC_unique (walk.to_drop h1) drop).2
      have j1 : 1 ≤ j := by omega
      have t1 := pos late
      unfold gradeAllowance
      rw [if_pos ⟨hC,j1,t1⟩]
      omega
  · let e := b-a
    have hk := exact_cell_grid fx (Nat.pos_of_ne_zero m0) grid
    refine ⟨a,b,x,y,m,n,e,d,j,l,fx,fy,xp,xy,by dsimp [e]; omega,ref,op,walk,?_⟩
    unfold gradeAllowance
    dsimp only [e]
    omega

end
end FusibleNumber.TheoremC.HeightBridge.EB
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.scalar_of_matched_cells

#print axioms FusibleNumber.TheoremC.HeightBridge.EB.ordered_of_matched
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.scalar_of_ordered_cells

#print axioms FusibleNumber.TheoremC.HeightBridge.EB.ordered_cells_of_visits

#print axioms FusibleNumber.TheoremC.HeightBridge.EB.grade_allowance_price

#print axioms FusibleNumber.TheoremC.HeightBridge.EB.ordered_cells_of_precision
