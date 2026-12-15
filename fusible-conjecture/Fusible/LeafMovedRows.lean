-- `LeafMovedRows`: `Leaf_movedwalk.MovedRows` (moved rows).
module

public import Fusible.LeafMovedWalk

@[expose] public section

/-! **The moved rows: reach, bounds, and what the walk gives for free.**

`MovedRows` (`LeafMovedWalk`) asks, for a first-column frame whose projection Y is not
v, a visit from the head cell over v to the cell over Y, at level e, with HeadWalk's τ rows.

* **Exact split** (`movedRows_iff_parts`). A walk visits a base at most once (`CWSingle.visit_det`),
  so the level and τ are fixed by the frame. MovedRows is `MovedReach` (some visit exists)
   together with `MovedBounds` (the level and rows hold for every visit).
* **Reach by grid visit** ("On entry at or below v use grid visit from v"). If `Y ≤ v` and Y
  lies on a grid at most M, the walk from the head cell reaches the cell over Y, and every visit has
  precision `K ≥ M` (`reach_grid`, `prec_floor`). The τ rows then reduce to time:
  `τ_v ≥ d + M − k − j_A − j_B` (`tau_floor`).
* **v's own successor column**. If `v = S^t Y` the visit exists at `d = t`, `K = M`
  (`column_reach`), and with no runs every τ row of the table holds (`column_rows`), including the
  carry-one row that MovedWalk's gain conjunct could not reach.

`LeafRunWalk` represents intermediate projections with `VFrame` and derives `MovedRows` from `RunRows`. -/
namespace FusibleNumber.TheoremC.HeightBridge.EB.Leaf_movedrows
open GapA2 Cell EnxLimit Freeze MinimalFailure PositiveCommon StrictCharts
open Theorem6 (bit bit_pos)
open ColumnWalkCore CWStart Leaf_initialwalk Leaf_headwalk Leaf_movedwalk
noncomputable section

/-! ## The split: reach and bounds -/

/-- **Reach.** For a first-column frame with integral carry e and projection
`Y ≠ v`, the walk from the head cell over v reaches the cell over Y. -/
def MovedReach : Prop :=
  ∀ {P v X V r : ℚ} {n D l H : ℕ}, Integration.Local P v X V r n D l H →
  ∀ {k : ℕ}, k = k0 v n D → ∀ (fr : Frame P v X V H k) (e : ℤ),
    (e : ℚ) = carry v X V r n H k → fr.Y ≠ v →
  ∃ (K d : ℕ), Visit v (cellR v n) fr.Y K (d : ℤ)

/-- **Bounds.** Every visit from the head cell to `Y ≠ v` is at level e and meets
the table in head time. These are MovedRows' conjuncts, for any visit. -/
def MovedBounds : Prop :=
  ∀ {P v X V r : ℚ} {n D l H : ℕ}, Integration.Local P v X V r n D l H →
  ∀ {k : ℕ}, k = k0 v n D → ∀ (fr : Frame P v X V H k) (e : ℤ),
    (e : ℚ) = carry v X V r n H k → fr.Y ≠ v →
  ∀ (K d : ℕ) (w : Visit v (cellR v n) fr.Y K (d : ℤ)),
    (fr.toState w).Level e ∧
    (D ≤ hmax v + n → 1 ≤ (fr.toState w).τ) ∧
    (hmax v + n < D → (e = 0 → 0 ≤ (fr.toState w).τ) ∧ (e = 1 → 2 ≤ (fr.toState w).τ))

/-- MovedRows from its two parts. -/
theorem movedRows_of_parts (re : MovedReach) (mb : MovedBounds) : MovedRows := by
  intro P v X V r n D l H data k hk fr e he hY
  obtain ⟨K, d, w⟩ := re data hk fr e he hY
  exact ⟨K, d, w, mb data hk fr e he hY K d w⟩

/-- **The split is exact.** A second visit to Y has the same K and d (`CWSingle.visit_det`), so its
state has the same level and τ. -/
theorem parts_of_movedRows (mr : MovedRows) : MovedReach ∧ MovedBounds := by
  constructor
  · intro P v X V r n D l H data k hk fr e he hY
    obtain ⟨K, d, w, -⟩ := mr data hk fr e he hY
    exact ⟨K, d, w⟩
  · intro P v X V r n D l H data k hk fr e he hY K d w
    obtain ⟨K', d', w', lv, t1, t2⟩ := mr data hk fr e he hY
    obtain ⟨hK, hd⟩ := CWSingle.visit_det (fusY fr) w w' (by positivity) (by positivity)
    have hd' : d = d' := by exact_mod_cast hd
    subst hK hd'
    exact ⟨lv, t1, t2⟩

theorem movedRows_iff_parts : MovedRows ↔ MovedReach ∧ MovedBounds :=
  ⟨parts_of_movedRows, fun h => movedRows_of_parts h.1 h.2⟩

/-! ## Reach by grid visit -/

section Grid
variable {P v X V : ℚ} {H k : ℕ}

/-- The projection lies above 1: `Y = (a+N)/2` with `1 ≤ a < N`. -/
theorem Y_gt_one (fr : Frame P v X V H k) : 1 < fr.Y := by
  have a1 := WalkAdapter.core_one fr.cA
  have aN : fr.cA.core < fr.N := fr.proj.2.1.1
  unfold Frame.Y; linarith

/-- **Grid visit from the head cell**. If `Y ≤ v` lies on a grid g at most M, the walk from
the head cell over v reaches the cell over Y, at precision at least M. -/
theorem reach_grid (fv : IsFusible v) (fr : Frame P v X V H k) (n : ℕ) (Yv : fr.Y ≤ v)
    {g : ℕ} (gY : EnxLimit.Grid fr.Y g) (gM : g ≤ M v n) :
    ∃ K d : ℕ, Visit v (cellR v n) fr.Y K (d : ℤ) ∧ M v n ≤ K := by
  have Y1 := Y_gt_one fr
  obtain ⟨d, m, tr, hp, -⟩ :=
    grid_visit_trace (fusY fr) fv (by linarith) Yv n g gY (by unfold M at gM; omega)
  refine ⟨hmax fr.Y + 1 + m, d,
    ⟨cellR v n, 0, d, 0, m, .nil _, tr.lower (by linarith), rfl, by simp, Or.inl rfl⟩, ?_⟩
  unfold M; omega

/-- **Precision floor.** Under the grid condition every visit from the head cell to Y has
`K ≥ M` (it is the grid visit, by `CWSingle.visit_det`). -/
theorem prec_floor (fv : IsFusible v) (fr : Frame P v X V H k) {n : ℕ} (Yv : fr.Y ≤ v)
    {g : ℕ} (gY : EnxLimit.Grid fr.Y g) (gM : g ≤ M v n) {K d : ℕ}
    (w : Visit v (cellR v n) fr.Y K (d : ℤ)) : M v n ≤ K := by
  obtain ⟨K', d', w', hK'⟩ := reach_grid fv fr n Yv gY gM
  obtain ⟨e, -⟩ := CWSingle.visit_det (fusY fr) w w' (by positivity) (by positivity)
  omega

/-- **τ from time alone.** At precision at least M, `τ_v ≥ d + M − k − j_A − j_B`; with
`k ≤ M − 1` (`k0_lt_M`) the rows are time bounds on the run lengths. -/
theorem tau_floor (fr : Frame P v X V H k) {n K d : ℕ} (w : Visit v (cellR v n) fr.Y K (d : ℤ))
    (KM : M v n ≤ K) :
    (d : ℤ) + M v n - k - fr.cA.j - fr.cB.j ≤ (fr.toState w).τ := by
  rw [tau_toState]; omega

/-- MovedReach for every frame on a grid at most M below v. -/
theorem reach_of_grid {P v X V r : ℚ} {n D l H : ℕ} (data : Integration.Local P v X V r n D l H)
    {k : ℕ} (fr : Frame P v X V H k) (Yv : fr.Y ≤ v) {g : ℕ} (gY : EnxLimit.Grid fr.Y g)
    (gM : g ≤ M v n) : ∃ (K d : ℕ), Visit v (cellR v n) fr.Y K (d : ℤ) := by
  obtain ⟨K, d, w, -⟩ := reach_grid data.fv fr n Yv gY gM
  exact ⟨K, d, w⟩

end Grid

/-! ## v's own successor column -/

theorem S_ge (x : ℚ) : x ≤ S x := by
  have : S x = x + gapOf x := rfl
  rw [this]; linarith [gapOf_pos x]

theorem iter_ge (y : ℚ) : ∀ t : ℕ, y ≤ S^[t] y := by
  intro t
  induction t with
  | zero => simp
  | succ t ih => rw [Function.iterate_succ_apply']; exact ih.trans (S_ge _)

/-- **The column trace**. From the cell over `S^t y` at index n, t column moves reach
the cell over y at index `n + t`, staying above 2. -/
theorem column_trace {y : ℚ} (fy : IsFusible y) (y1 : 1 ≤ y) :
    ∀ t n : ℕ, CellTrace 2 (cellR (S^[t] y) n) t (cellR y (n + t)) := by
  intro t
  induction t with
  | zero =>
    intro n
    simp only [Function.iterate_zero, id_eq, Nat.add_zero]
    exact .nil _
  | succ t ih =>
    intro n
    have fb := (iter_succ fy t).1
    rw [Function.iterate_succ_apply']
    have h2 : (2 : ℚ) ≤ cellR (S (S^[t] y)) n := by
      have c := CWStart.cell_ge (S (S^[t] y)) n
      have g1 := iter_ge y t
      have g2 := S_ge (S^[t] y)
      linarith
    refine .step h2 ?_
    rw [column_step fb n]
    have := ih (n + 1)
    rwa [show n + 1 + t = n + (t + 1) by omega] at this

section Column
variable {P v X V : ℚ} {H k : ℕ}

/-- **Reach on v's successor column.** If `v = S^t Y`, the head cell reaches the cell over Y in t
column moves, at precision `K = M`. -/
theorem column_reach (fr : Frame P v X V H k) (n : ℕ) {t : ℕ} (hv : v = S^[t] fr.Y) :
    Visit v (cellR v n) fr.Y (M v n) (t : ℤ) := by
  have Y1 := Y_gt_one fr
  have tr := column_trace (fusY fr) Y1.le t n
  rw [← hv] at tr
  have hh := (iter_succ (fusY fr) t).2
  rw [← hv] at hh
  refine ⟨cellR v n, 0, t, 0, n + t, .nil _, tr, ?_, by simp, Or.inl rfl⟩
  unfold M; omega

/-- **All τ rows on v's successor column with no runs**. If `v = S^t Y` with
`Y ≠ v` and `j_A = j_B = 0`, every visit from the head cell has `τ_v = t + M − k ≥ 2`: the bottom,
edge, carry-zero and carry-one rows all hold. The carry-one row comes from the walk's length
(`t ≥ 1`), not from gained precision. -/
theorem column_rows {n D : ℕ} (hk : k = k0 v n D) (fr : Frame P v X V H k) (hY : fr.Y ≠ v)
    {t : ℕ} (hv : v = S^[t] fr.Y) (jA : fr.cA.j = 0) (jB : fr.cB.j = 0) (e : ℤ) {K d : ℕ}
    (w : Visit v (cellR v n) fr.Y K (d : ℤ)) :
    2 ≤ (fr.toState w).τ ∧
    (D ≤ hmax v + n → 1 ≤ (fr.toState w).τ) ∧
    (hmax v + n < D → (e = 0 → 0 ≤ (fr.toState w).τ) ∧ (e = 1 → 2 ≤ (fr.toState w).τ)) := by
  obtain ⟨d1, KM⟩ := column_visit fr hv w
  have t1 : 1 ≤ t := by
    rcases Nat.eq_zero_or_pos t with rfl | h
    · exfalso; apply hY; simpa using hv.symm
    · exact h
  have kM : k < M v n := by rw [hk]; exact k0_lt_M v n D
  have τe : (fr.toState w).τ = (t : ℤ) + M v n - k := by
    rw [tau_toState, d1, KM, jA, jB]; push_cast; ring
  have two : 2 ≤ (fr.toState w).τ := by rw [τe]; omega
  exact ⟨two, fun _ => by omega, fun _ => ⟨fun _ => by omega, fun _ => two⟩⟩

/-- MovedReach for every frame on v's successor column. -/
theorem reach_of_column (fr : Frame P v X V H k) (n : ℕ) {t : ℕ} (hv : v = S^[t] fr.Y) :
    ∃ (K d : ℕ), Visit v (cellR v n) fr.Y K (d : ℤ) :=
  ⟨M v n, t, column_reach fr n hv⟩

end Column

/-! ## Plug-ins -/

/-- **HeadWalk from HeadRow, reach and bounds**. -/
theorem headWalk_split (hr : HeadRow) (re : MovedReach) (mb : MovedBounds) : HeadWalk :=
  headWalk_of_rows hr (movedRows_of_parts re mb)

/-- **Plug-in:** `ColumnWalk2`'s walk with the moved rows split. -/
theorem walk_split (hr : HeadRow) (re : MovedReach) (mb : MovedBounds) (succ : CWSingle.SuccStage)
    (lim : CWSingle.LimitMove) (one : CWDouble.OneMove) (joint : CWDouble.JointMove)
    (hl : ColumnWalk2.HeadLimit) (hd : CWCarryTop.HeadDouble) (atL : ColumnWalk2.HeadAtL) :
    Integration.Walk :=
  walk_rows hr (movedRows_of_parts re mb) succ lim one joint hl hd atL

end

#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaf_movedrows.movedRows_of_parts
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaf_movedrows.parts_of_movedRows
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaf_movedrows.movedRows_iff_parts
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaf_movedrows.Y_gt_one
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaf_movedrows.reach_grid
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaf_movedrows.prec_floor
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaf_movedrows.tau_floor
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaf_movedrows.reach_of_grid
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaf_movedrows.column_trace
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaf_movedrows.column_reach
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaf_movedrows.column_rows
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaf_movedrows.reach_of_column
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaf_movedrows.headWalk_split
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaf_movedrows.walk_split

end FusibleNumber.TheoremC.HeightBridge.EB.Leaf_movedrows
