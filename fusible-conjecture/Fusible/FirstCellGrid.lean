module

public import Fusible.WordCheckpoint

@[expose] public section

namespace FusibleNumber.TheoremC.HeightBridge.EB
open GapA2 Cell EnxLimit Freeze
open FusibleNumber.Theorem6 (bit)
noncomputable section

/-- Least dyadic grid exponent, stated without computing a denominator. -/
def LeastGrid (x : ℚ) (k : ℕ) : Prop :=
  EnxLimit.Grid x k ∧ ∀ j < k, ¬ EnxLimit.Grid x j

private theorem LeastGrid.unique {x : ℚ} {k m : ℕ} (a : LeastGrid x k) (b : LeastGrid x m) : k=m := by
  rcases lt_trichotomy k m with lt | eq | gt
  · exact (b.2 _ lt a.1).elim
  · exact eq
  · exact (a.2 _ gt b.1).elim

/-- At an interior point the canonical map removes exactly one denominator
column, including when the next point is a translated cell. -/
theorem interior_grid_step {x : ℚ} {k : ℕ} (hx : 2 ≤ x) (inside : ¬ Bottom x) (least : LeastGrid x k) :
    0 < k ∧ LeastGrid (T x) (k-1) := by
  obtain ⟨bound,_,grid,_⟩ := StrictProof.stripTick hx inside least.1
  let y := base x
  let n := idx x
  let M := hmax y+n+1
  have mk : M+1 < k := by dsimp [M,y,n]; omega
  have fy := (base_spec (show 1 ≤ x by linarith)).1
  have gy : EnxLimit.Grid y M := Splits.gridF fy (by dsimp [M,y]; omega)
  let c := Splits.sj y (n+1)
  have gc : EnxLimit.Grid c M := by
    rw [show c = y+bit (hmax y)-bit M by dsimp [c,M]; rw [Splits.sj_c,Splits.two_gap]; unfold bit; ring]
    exact gSub (gAdd gy (gPow _ _ (by dsimp [M]; omega))) (gPow M M le_rfl)
  have iv : InIv y (S y) x n := strip_spec (by linarith : 1 ≤ x)
  have pair := Theorem6.window_fusion (v := y) (q := x) (n := n)
    (by simpa [Theorem6.edge,S,sub_self,add_sub_cancel_left] using iv.2.2.2.2.1)
    (by simpa [Theorem6.edge,S,sub_self,add_sub_cancel_left] using iv.2.2.2.2.2)
  have restore : (c+T x+1)/2 = x := by rw [T_eq iv]; exact pair.2
  refine ⟨by omega,grid,fun j lt gj => ?_⟩
  have lift := gFuse (gUp gc (show M ≤ k-2 by omega)) (gUp gj (show j ≤ k-2 by omega))
  exact least.2 (k-2+1) (by omega) (restore ▸ lift)

inductive InteriorPrefix : ℚ → ℕ → ℚ → Prop
  | nil (x : ℚ) : InteriorPrefix x 0 x
  | step {x d z} : 2 ≤ x → ¬ Bottom x → InteriorPrefix (T x) d z → InteriorPrefix x (d+1) z

theorem InteriorPrefix.to_trace {x z : ℚ} {d : ℕ} (p : InteriorPrefix x d z) : CellTrace 1 x d z := by
  induction p with
  | nil => exact .nil _
  | step h _ _ ih => exact .step (by linarith) ih

theorem InteriorPrefix.grid {x z : ℚ} {d k : ℕ} (p : InteriorPrefix x d z) (g : LeastGrid x k) :
    d ≤ k ∧ LeastGrid z (k-d) := by
  induction p generalizing k with
  | nil => simpa using g
  | @step x d z above inside tail rec =>
    obtain ⟨kp,g'⟩ := interior_grid_step above inside g
    obtain ⟨bound,zgrid⟩ := rec g'
    exact ⟨by omega,by simpa [show k-(d+1) = k-1-d by omega] using zgrid⟩

private theorem cell_grid {y : ℚ} (fy : IsFusible y) (n : ℕ) : EnxLimit.Grid (cellR y n) (hmax y+n+1) := by
  let k := hmax y+n+1
  have head := gAdd (gAdd (Splits.gridF fy (show hmax y ≤ k by dsimp [k]; omega))
    (gPow (hmax y+1) k (by dsimp [k]; omega))) (gOne k)
  have val : cellR y n = y+bit (hmax y+1)+1-bit k := by unfold cellR gapOf bit k; ring
  rw [val]
  exact gSub head (gPow k k le_rfl)

/-- The exponent test at first entries (equation 5). The reference
and operand may first reach genuinely different bases and different indices. -/
theorem ordered_cells_of_start_exponents {C : ℕ} (c3 : 3 ≤ C) {r F x y : ℚ} {a b m n kr kf : ℕ}
    (fx : IsFusible x) (fy : IsFusible y) (gate : (C:ℚ)-1 ≤ x) (xy : x ≤ y)
    (ref : InteriorPrefix r a (cellR y n)) (op : InteriorPrefix F b (cellR x m))
    (rg : LeastGrid r kr) (fg : LeastGrid F kf) (guard : kf+(a-b) ≤ kr) : OrderedCells C r F := by
  obtain ⟨ar,rgrid⟩ := ref.grid rg
  obtain ⟨bf,fgrid⟩ := op.grid fg
  have pm : kr-a ≤ hmax y+n+1 := by
    by_contra! h
    exact rgrid.2 _ h (cell_grid fy n)
  apply ordered_cells_of_precision c3 fx fy gate xy ref.to_trace op.to_trace fgrid.1 (by omega)
  intro late same mz
  by_contra! nz
  have nz' : n=0 := by omega
  subst y; subst m; subst n
  have := rgrid.unique fgrid
  omega

private theorem CellTrace.descends {x z : ℚ} {d : ℕ} (trace : CellTrace 1 x d z) : z ≤ x := by
  induction trace with
  | nil => exact le_rfl
  | step lo _ rec => exact rec.trans (T_lt lo).le

private theorem image_below_base {x : ℚ} (one : 1 ≤ x) : T x < base x+1 := by
  have upper := (strip_spec one).2.2.2.2.2
  change x < (base x+gapOf (base x))+1-((base x+gapOf (base x))-base x)/2^(idx x+1) at upper
  rw [add_sub_cancel_left,pow_succ,← div_div] at upper
  unfold T partner
  rw [add_sub_cancel_left]
  ring_nf at upper ⊢
  linarith

private theorem cell_index_mono (y : ℚ) {m n : ℕ} (mn : m ≤ n) : cellR y m ≤ cellR y n := by
  unfold cellR
  apply sub_le_sub_left
  exact div_le_div_of_nonneg_left (gapOf_pos y).le (by positivity) (pow_le_pow_right₀ (by norm_num) mn)

/-- If the reference starts at a cell and the operand eventually reaches
that same base, it is already a cell of strictly lower index. This includes
the common-first-base branch at every strip-bottom parent. -/
theorem same_base_initial_price {C : ℕ} {P v F g y : ℚ} {n j f m : ℕ}
    (row : InputN C P v F g n) (ih : IH P) (fy : IsFusible y)
    (refCell : ref P v n = cellR y j) (op : InteriorPrefix F f (cellR y m)) :
    f=0 ∧ m<j ∧ WeakRace C (ref P v n) F := by
  have lt := (reference_bracket row ih).1
  rw [refCell] at lt
  have below : F < S y+1 := by
    have pos := div_pos (gapOf_pos y) (by positivity : (0:ℚ)<2^j)
    unfold cellR at lt; unfold S; linarith
  have one : 1 ≤ F := by have high := row.high.1; unfold Z at high; linarith [row.band,gapOf_pos v]
  have byle : base F ≤ y := by
    by_contra! bad
    have spec := base_spec one
    exact (succ_eq fy).2 _ spec.1 ⟨bad,by change base F < S y; linarith [spec.2.1]⟩
  have height : y+1 ≤ cellR y m := by
    have := div_le_self (gapOf_pos y).le (one_le_pow₀ (by norm_num : (1:ℚ) ≤ 2) : 1 ≤ (2:ℚ)^m)
    unfold cellR; linarith
  have zero : f = 0 := by
    cases op with
    | nil => rfl
    | step _ _ tail =>
      have ht := tail.to_trace.descends
      linarith [image_below_base one]
  have fe := op.to_trace.at_end
  rw [zero,Function.iterate_zero_apply] at fe
  have mj : m<j := by
    by_contra! jm
    have := cell_index_mono y jm
    rw [fe] at lt
    linarith
  have grid : EnxLimit.Grid F (hmax y+j+1) := fe.symm ▸ gUp (cell_grid fy m) (by omega)
  exact ⟨zero,mj,weakRace_of_ref_grid row ih fy refCell grid⟩

end
end FusibleNumber.TheoremC.HeightBridge.EB
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.interior_grid_step
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.ordered_cells_of_start_exponents

#print axioms FusibleNumber.TheoremC.HeightBridge.EB.same_base_initial_price
