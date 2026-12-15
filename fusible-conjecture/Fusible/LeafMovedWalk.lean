-- `LeafMovedWalk`: `Leaf_headwalk.MovedWalk` (moved rows).
module

public import Fusible.LeafHeadWalk

@[expose] public section

/-! **MovedWalk is stronger than the argument; the corrected type is `MovedRows`.**

`Leaf_headwalk.MovedWalk` asks, at carry with `e = 1`, the gain bound `K ≥ k + h₀ + 2`, so
`K ≥ M + 1`. The third bullet ("With no runs at e=1, k=M−1 … Otherwise
`Y_* = Y = y` … `τ = h(v) − h(y)`") treats a frame whose projection is the core y of v, with
`v = y + r_y − 2m`. That point is `S^t y` with `t = h(v) − h(y)`
(`S^t y = y + r_y(1 − 2^{-t})` and `2m = r_y 2^{-t}`). From the cell over `S^t y` the walk is t
column moves (`run_visit`), so every visit to Y has `d = t` and `K = M` (`column_visit`).
The gain conjunct then fails (`movedWalk_column_false`): MovedWalk would rule out a frame the argument
handles. The argument closes that row from the spare time instead: `τ_v = t + 1 − j_A − j_B`
(`column_tau`), which is `t + 1 ≥ 2` with no runs.

The corrected type `MovedRows` asks exactly HeadWalk's rows for `Y ≠ v` (`τ_v ≥ 1` in bottom and
edge, `≥ 0` at carry zero, `≥ 2` at carry one). It is implied by MovedWalk
(`movedRows_of_movedWalk`) and by HeadWalk (`movedRows_of_headWalk`), and together with HeadRow it
gives HeadWalk (`headWalk_of_rows`), hence `CWStart.InitialWalk` and `Integration.Walk`.

Nothing of ColumnWalkCore, CWStart, Leaf_initialwalk or Leaf_headwalk is restated. -/
namespace FusibleNumber.TheoremC.HeightBridge.EB.Leaf_movedwalk
open GapA2 Cell EnxLimit Freeze MinimalFailure PositiveCommon StrictCharts
open Theorem6 (bit bit_pos)
open ColumnWalkCore CWStart Leaf_initialwalk Leaf_headwalk
noncomputable section

/-! ## A successor column is walked by column moves -/

/-- The two shapes of a trace: empty, or one step then the rest. -/
theorem trace_cases {f x z : ℚ} {d : ℕ} (tr : CellTrace f x d z) :
    (d = 0 ∧ x = z) ∨ ∃ d', d = d' + 1 ∧ f ≤ x ∧ CellTrace f (T x) d' z := by
  cases tr with
  | nil => exact Or.inl ⟨rfl, rfl⟩
  | step h t => exact Or.inr ⟨_, rfl, h, t⟩

/-- `S^t y` is occupied, with height `h(y) + t`. -/
theorem iter_succ {y : ℚ} (fy : IsFusible y) :
    ∀ t : ℕ, IsFusible (S^[t] y) ∧ hmax (S^[t] y) = hmax y + t := by
  intro t
  induction t with
  | zero => exact ⟨fy, by simp⟩
  | succ t ih =>
    rw [Function.iterate_succ_apply']
    obtain ⟨f, h⟩ := ih
    have fS : IsFusible (S (S^[t] y)) := (succ_eq f).1
    have hS : hmax (S (S^[t] y)) = hmax (S^[t] y) + 1 := hmax_succ f
    exact ⟨fS, by omega⟩

/-- A column move: one step from the cell over `S b` at index i is the cell over b at index
`i+1` (`Leaf_walkapi.column_move`, restated here because its import closure has a
different `Integration` module). -/
theorem column_step {b : ℚ} (fb : IsFusible b) (i : ℕ) : T (cellR (S b) i) = cellR b (i + 1) := by
  have fS : IsFusible (S b) := (succ_eq fb).1
  rw [T_cellR fS i, gap_succ fb]
  have hS : S b = b + gapOf b := rfl
  rw [hS]; unfold cellR; rw [pow_succ]; ring

/-- **The walk down a successor column** (with `v = S^t y`). Every trace from the
cell over `S^t y` at index n to a cell over y takes exactly t steps and lands at index `n + t`:
t column moves, no limit departure, so no precision is gained. -/
theorem run_visit {y : ℚ} (fy : IsFusible y) :
    ∀ (t n d kk : ℕ), CellTrace 2 (cellR (S^[t] y) n) d (cellR y kk) → d = t ∧ kk = n + t := by
  intro t
  induction t with
  | zero =>
    intro n d kk tr
    simp only [Function.iterate_zero, id_eq] at tr
    rcases trace_cases tr with ⟨d0, e⟩ | ⟨d', -, -, tr'⟩
    · exact ⟨d0, by have := (CWCarryTop.cell_inj fy fy e).2; omega⟩
    · exfalso
      have h1 := trace_le2 tr'
      have h2 := CWCarryTop.T_head fy n
      have h3 := CWCarryTop.cell_ge (v := y) kk
      linarith [bit_pos (hmax y + n + 1)]
  | succ t ih =>
    intro n d kk tr
    obtain ⟨fb, hb⟩ := iter_succ fy t
    have fS : IsFusible (S (S^[t] y)) := (succ_eq fb).1
    rw [Function.iterate_succ_apply'] at tr
    rcases trace_cases tr with ⟨-, e⟩ | ⟨d', dd, -, tr'⟩
    · exfalso
      obtain ⟨e', -⟩ := CWCarryTop.cell_inj fS fy e
      have hS : hmax (S (S^[t] y)) = hmax (S^[t] y) + 1 := hmax_succ fb
      rw [e'] at hS; omega
    · rw [column_step fb n] at tr'
      obtain ⟨d1, k1⟩ := ih (n + 1) d' kk tr'
      exact ⟨by omega, by omega⟩

section Frame
variable {P v X V : ℚ} {H k : ℕ}

/-- **On v's own successor column the visit is forced**. If `v = S^t Y`, every
visit from the head cell over v to Y has `d = t` and `K = M`. -/
theorem column_visit (fr : Frame P v X V H k) {t n K d : ℕ} (hv : v = S^[t] fr.Y)
    (w : Visit v (cellR v n) fr.Y K (d : ℤ)) : d = t ∧ K = M v n := by
  obtain ⟨d', kk, tr, hK, hd⟩ := Visit.real w (by positivity)
  have dd : d' = d := by exact_mod_cast hd.symm
  subst dd
  have tr' : CellTrace 2 (cellR (S^[t] fr.Y) n) d' (cellR fr.Y kk) := by rw [← hv]; exact tr
  obtain ⟨d1, k1⟩ := run_visit (fusY fr) t n d' kk tr'
  have hh := (iter_succ (fusY fr) t).2
  rw [← hv] at hh
  refine ⟨d1, ?_⟩
  rw [hK, k1]; unfold M; omega

/-- **τ on v's successor column** ("τ = h(v) − h(y)" in the time `d₀ = d − 1`):
`τ_v = t + 1 − j_A − j_B` at the first column of carry and edge (`k = M − 1`). -/
theorem column_tau (fr : Frame P v X V H k) {t n K d : ℕ} (hv : v = S^[t] fr.Y)
    (kM : k + 1 = M v n) (w : Visit v (cellR v n) fr.Y K (d : ℤ)) :
    (fr.toState w).τ = (t : ℤ) + 1 - fr.cA.j - fr.cB.j := by
  obtain ⟨d1, KM⟩ := column_visit fr hv w
  rw [tau_toState, d1, KM, ← kM]; push_cast; ring

end Frame

/-! ## The mismatch -/

/-- **MISMATCH.** At the first column of carry (`h(v)+n < D`, so `k₀ = M − 1`) with
`e = 1`, a frame whose projection Y has `v = S^t Y` admits no witness of MovedWalk's conclusion:
the visit has `K = M` (`column_visit`), but MovedWalk asks `K ≥ k + h₀ + 2 = M + 1 + h₀`. The
argument's third bullet treats exactly this frame (no runs, `Y = y`,
`v = y + r_y − 2m = S^{h(v)−h(y)} y`) and closes its row from `τ = h(v) − h(y)`, not from a gain. -/
theorem movedWalk_column_false {P v X V : ℚ} {n D H : ℕ} {k : ℕ} (hk : k = k0 v n D)
    (fr : Frame P v X V H k) (cy : hmax v + n < D) {t : ℕ} (hv : v = S^[t] fr.Y) :
    ¬ ∃ (K d h0 : ℕ) (w : Visit v (cellR v n) fr.Y K (d : ℤ)),
      (fr.toState w).Level 1 ∧ fr.cA.j + fr.cB.j ≤ d + h0 ∧
      (D ≤ hmax v + n → k + h0 + 1 ≤ K) ∧
      (hmax v + n < D → ((1 : ℤ) = 0 → k + h0 ≤ K) ∧ ((1 : ℤ) = 1 → k + h0 + 2 ≤ K)) := by
  rintro ⟨K, d, h0, w, -, -, -, g⟩
  obtain ⟨-, KM⟩ := column_visit fr hv w
  have g2 := (g cy).2 rfl
  have kk : k = hmax v + n := by rw [hk]; unfold k0; omega
  rw [KM, kk] at g2; unfold M at g2; omega

/-- **MovedWalk rules out the third-bullet frame.** Under MovedWalk no frame at the first
column of carry with `e = 1` projects strictly below v on v's own successor column. -/
theorem movedWalk_excludes (mw : MovedWalk) {P v X V r : ℚ} {n D l H : ℕ}
    (data : Integration.Local P v X V r n D l H) {k : ℕ} (hk : k = k0 v n D)
    (fr : Frame P v X V H k) (he : ((1 : ℤ) : ℚ) = carry v X V r n H k)
    (cy : hmax v + n < D) (hY : fr.Y ≠ v) {t : ℕ} (hv : v = S^[t] fr.Y) : False :=
  movedWalk_column_false hk fr cy hv (mw data hk fr 1 he hY)

/-! ## The corrected type and its consumer -/

/-- **The moved rows, corrected.** If the frame at `k₀` does not project to v, the
walk from the head cell reaches the cell over Y after d steps at precision K, at level e, with the
table in head time (`τ_v = τ + 1`): `τ_v ≥ 1` in bottom and edge, `τ_v ≥ 0` at carry
zero and `τ_v ≥ 2` at carry one. These are HeadWalk's rows for `Y ≠ v`, word for word; the time
may come from the walk's length as well as from gained precision. -/
def MovedRows : Prop :=
  ∀ {P v X V r : ℚ} {n D l H : ℕ}, Integration.Local P v X V r n D l H →
  ∀ {k : ℕ}, k = k0 v n D → ∀ (fr : Frame P v X V H k) (e : ℤ),
    (e : ℚ) = carry v X V r n H k → fr.Y ≠ v →
  ∃ (K d : ℕ) (w : Visit v (cellR v n) fr.Y K (d : ℤ)),
    (fr.toState w).Level e ∧
    (D ≤ hmax v + n → 1 ≤ (fr.toState w).τ) ∧
    (hmax v + n < D → (e = 0 → 0 ≤ (fr.toState w).τ) ∧ (e = 1 → 2 ≤ (fr.toState w).τ))

/-- The old split still suffices: MovedWalk gives MovedRows (`τ_v = d + K − k − j_A − j_B`). -/
theorem movedRows_of_movedWalk (mw : MovedWalk) : MovedRows := by
  intro P v X V r n D l H data k hk fr e he hY
  obtain ⟨K, d, h0, w, lv, tm, g1, g2⟩ := mw data hk fr e he hY
  have τe : (fr.toState w).τ = (d : ℤ) + K - k - fr.cA.j - fr.cB.j := tau_toState fr w
  refine ⟨K, d, w, lv, fun hD => ?_, fun hD => ?_⟩
  · have := g1 hD; omega
  · obtain ⟨a, b⟩ := g2 hD
    exact ⟨fun h => by have := a h; omega, fun h => by have := b h; omega⟩

/-- **MovedRows asks no more than HeadWalk.** For `Y ≠ v` the visit takes a step (`moved_pos`), so
HeadWalk's `d ≥ 1` row applies. -/
theorem movedRows_of_headWalk (hw : HeadWalk) : MovedRows := by
  intro P v X V r n D l H data k hk fr e he hY
  obtain ⟨K, d, w, lv, t1, t2⟩ := hw data hk fr e he
  have d1 := moved_pos data.fv fr hY w
  refine ⟨K, d, w, lv, t1, fun hD => ?_⟩
  obtain ⟨a, b, -⟩ := t2 hD
  exact ⟨a, fun h => b h d1⟩

/-- **HeadWalk from HeadRow and the corrected moved rows**. -/
theorem headWalk_of_rows (hr : HeadRow) (mr : MovedRows) : HeadWalk := by
  intro P v X V r n D l H data k hk fr e he
  by_cases hY : fr.Y = v
  · have w := head_visit fr hY n
    obtain ⟨lv, t1, t2⟩ := hr data hk fr e he hY w
    refine ⟨M v n, 0, w, lv, t1, fun hD => ?_⟩
    obtain ⟨a, c⟩ := t2 hD
    exact ⟨a, fun _ h => absurd h (by norm_num), fun h _ => c h⟩
  · obtain ⟨K, d, w, lv, t1, t2⟩ := mr data hk fr e he hY
    refine ⟨K, d, w, lv, t1, fun hD => ?_⟩
    obtain ⟨a, b⟩ := t2 hD
    exact ⟨a, fun h _ => b h, fun h _ => by have := b h; omega⟩

/-- **HeadWalk splits exactly into HeadRow and MovedRows.** -/
theorem headWalk_iff_rows : HeadWalk ↔ HeadRow ∧ MovedRows :=
  ⟨fun hw => ⟨headRow_of_headWalk hw, movedRows_of_headWalk hw⟩,
    fun h => headWalk_of_rows h.1 h.2⟩

/-- **Plug-in:** `CWStart.InitialWalk` from HeadRow and MovedRows. -/
theorem initialWalk_of_rows (hr : HeadRow) (mr : MovedRows) : InitialWalk :=
  initialWalk (headWalk_of_rows hr mr)

/-- **Plug-in:** `ColumnWalk2`'s walk with the head walk replaced by HeadRow
and MovedRows. -/
theorem walk_rows (hr : HeadRow) (mr : MovedRows) (succ : CWSingle.SuccStage)
    (lim : CWSingle.LimitMove) (one : CWDouble.OneMove) (joint : CWDouble.JointMove)
    (hl : ColumnWalk2.HeadLimit) (hd : CWCarryTop.HeadDouble) (atL : ColumnWalk2.HeadAtL) :
    Integration.Walk :=
  walk_headWalk (headWalk_of_rows hr mr) succ lim one joint hl hd atL

end

#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaf_movedwalk.trace_cases
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaf_movedwalk.iter_succ
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaf_movedwalk.column_step
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaf_movedwalk.run_visit
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaf_movedwalk.column_visit
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaf_movedwalk.column_tau
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaf_movedwalk.movedWalk_column_false
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaf_movedwalk.movedWalk_excludes
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaf_movedwalk.movedRows_of_movedWalk
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaf_movedwalk.movedRows_of_headWalk
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaf_movedwalk.headWalk_of_rows
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaf_movedwalk.headWalk_iff_rows
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaf_movedwalk.initialWalk_of_rows
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaf_movedwalk.walk_rows

end FusibleNumber.TheoremC.HeightBridge.EB.Leaf_movedwalk
