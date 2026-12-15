module

public import Fusible.StrictChartRanks
public import Fusible.PullBack
public import Fusible.RunWords

@[expose] public section

/-!
# the crossing on strict charts (partial)

Built only on shared
strict-chart module (`StrictRankEdge`, `InteriorPrefix`, `of_interior`,
`closed_fusion`, `prefix_le`) and on the arithmetic of `PullBack`.
No chart, lag or walk object is defined here.

* Chart facts: the departure formula of a strict chart and
  the reverse window `z < output-1 < S z`.
* The finite successor run of a base below an occupied limit stays below it.
* The crossing: reading the second input's strict charts
  backwards from its stop `a+1+ρ`, the values minus one stay below the limit
  `Z` and keep at least half the distance while chart bases are below `Z`;
  since the input is at least `Z+1`, a chart with base `z' ≥ Z` occurs, at a
  forward step `t' ≥ 1`, with `a+ρ ≤ w' < Z` and the retained distance.
  This discharges the walk arguments `zZ`, `chart`, `retain` of
  `PullBack.crossing_chain`.
* The lower-equality step: the grid floor that is the
  `floor` argument of `PullBack.lower_equality_shift`, the conclusion
  `M' > j*`, and `z' = Z` by grid separation. The statement that the crossing
  step is a lower equality within the removed suffix stays an argument
  (`lowerEq`).
-/

namespace FusibleNumber.TheoremC.HeightBridge.EB.Walk6
open GapA2 Cell EnxLimit Freeze StrictCharts
open FusibleNumber.Theorem6 (bit bit_pos bit_le bit_succ)
noncomputable section

/-! ## Chart facts -/

/-- **Departure formula.** For a strict chart on `z = e.base` with
index `i`, scale `m' = h(z)+1+i` and image `1+x` (here `r = x+1`):
`0 < z - x < b_{m'}`, `h(z) < m'`, and the departure is
`𝒞(z,i) + ½(b_{m'} - (z-x))`. -/
theorem departure_formula {r q : ℚ} (e : StrictRankEdge r q) :
    0 < e.base - (r-1) ∧ e.base - (r-1) < bit e.scale ∧ hmax e.base < e.scale ∧
      q = cellR e.base e.idx + (bit e.scale - (e.base - (r-1)))/2 := by
  obtain ⟨pos, lt, eq⟩ := e.deficit_bounds
  simp only [StrictRankEdge.deficit, StrictRankEdge.scale] at pos lt eq ⊢
  refine ⟨by linarith, by linarith, by omega, ?_⟩
  rw [ReferenceBit.cell_value]
  change e.base + gapOf e.base + 1 - q = _ at eq
  linarith

/-- **Reverse window.** For reverse input `1+x` (image `r`) on base `z`
of scale `m'`: `0 < z-x < b_{m'}`, `h(z) < m'` and `z < output-1 < S z`. -/
theorem reverse_window {r q : ℚ} (e : StrictRankEdge r q) :
    0 < e.base - (r-1) ∧ e.base - (r-1) < bit e.scale ∧ hmax e.base < e.scale ∧
      e.base < q - 1 ∧ q - 1 < S e.base := by
  obtain ⟨pos, lt, sc, -⟩ := departure_formula e
  have lo := (ReferenceBit.cell_bounds e.base e.idx).1
  have hi := (ReferenceBit.cell_bounds e.base (e.idx+1)).2
  have el := e.lower
  have eu := e.upper
  change cellR e.base e.idx < q at el
  change q < cellR e.base (e.idx+1) at eu
  exact ⟨pos, lt, sc, by linarith, by linarith⟩

/-! ## Finite successors below a limit -/

/-- The finite successor run `sj z j = S^j z` of an occupied `z` stays strictly
below every occupied nonsuccessor `Z > z`. -/
theorem run_below_limit {z Z : ℚ} (fz : IsFusible z) (fZ : IsFusible Z)
    (lim : ¬ IsSucc Z) (lt : z < Z) (j : ℕ) : Splits.sj z j < Z := by
  induction j with
  | zero => rwa [RunWords.sj_zero]
  | succ j ih =>
    rw [RunWords.sj_succ fz]
    have fj := (Splits.sj_fus fz j).1
    have le : Splits.sj z j + gapOf (Splits.sj z j) ≤ Z := by
      by_contra! bad
      exact (succ_eq fj).2 Z fZ ⟨ih, by unfold gapOf at bad; exact bad⟩
    rcases le.lt_or_eq with h | h
    · exact h
    · exact (lim ⟨_, fj, h.symm⟩).elim

/-! ## The crossing -/

/-- **One reversed chart.** If the chart base lies below the occupied
limit `Z` and the image minus one lies below `Z`, the departure minus one is the
average of the image minus one with a finite successor of the base, so it stays
below `Z` and keeps more than half of the distance to `Z`. -/
theorem reverse_step {r q Z : ℚ} (e : StrictRankEdge r q) (fZ : IsFusible Z)
    (lim : ¬ IsSucc Z) (zb : e.base < Z) (rZ : r - 1 < Z) :
    q - 1 < Z ∧ Z - (r-1) < 2 * (Z - (q-1)) := by
  have fus := (closed_fusion e.lower.le e.upper.le).2
  rw [e.reference] at fus
  have m := run_below_limit e.occupied fZ lim zb (e.idx+1)
  constructor <;> linarith

private theorem half_bit (n : ℕ) (A : ℚ) : bit (n+1) * A = bit n * A / 2 := by
  rw [bit_succ]; ring

/-- Reverse reading of a strict prefix from its end `y` (with `y-1 < Z`): either
every chart base is below `Z`, and then the start minus one is below `Z` with the
distance retained, or there is a last forward chart (first in reverse) at step
`t+1` with base at least `Z`, its image minus one in `[y-1, Z)` and the distance
retained up to it. -/
theorem reverse_read {x y Z : ℚ} {n : ℕ} (w : InteriorPrefix x n y) (fZ : IsFusible Z)
    (lim : ¬ IsSucc Z) (yZ : y - 1 < Z) :
    (x - 1 < Z ∧ bit n * (Z - (y-1)) ≤ Z - (x-1)) ∨
    ∃ t, ∃ e : StrictRankEdge (T^[t+1] x) (T^[t] x), t + 1 ≤ n ∧ Z ≤ e.base ∧
      y ≤ T^[t+1] x ∧ T^[t+1] x - 1 < Z ∧
      bit n * (Z - (y-1)) ≤ bit (t+1) * (Z - (T^[t+1] x - 1)) := by
  have b0 : bit 0 = 1 := by simp [bit]
  revert yZ
  induction w with
  | nil x => exact fun yZ => .inl ⟨yZ, by rw [b0, one_mul]⟩
  | @step x d z above inside tail ih =>
    intro yZ
    rcases ih yZ with ⟨tZ, ret⟩ | ⟨t, e, tn, zb, zy, cZ, ret⟩
    · have e := of_interior above inside
      by_cases zb : Z ≤ e.base
      · refine .inr ⟨0, e, by omega, zb, prefix_le tail, tZ, ?_⟩
        show bit (d+1) * (Z - (z-1)) ≤ bit (0+1) * (Z - (T x - 1))
        rw [half_bit d, half_bit 0, b0]
        linarith
      · obtain ⟨xZ, half⟩ := reverse_step e fZ lim (lt_of_not_ge zb) tZ
        refine .inl ⟨xZ, ?_⟩
        rw [half_bit]
        linarith
    · refine .inr ⟨t+1, e, by omega, zb, zy, cZ, ?_⟩
      show bit (d+1) * (Z - (z-1)) ≤ bit (t+1+1) * (Z - (T^[t+1] (T x) - 1))
      rw [half_bit d, half_bit (t+1)]
      linarith

/-- **The crossing.** The second input `x` reaches its first pure
cell `a+1+ρ` after `q` strict steps, `Z` is an occupied limit with `a+ρ < Z`, and
`x ≥ Z+1`. Then `q ≥ 1` and some forward step `t' = t+1 ≤ q` uses a strict chart
on a base `z' ≥ Z` of scale `M'` with image `w'+1`, where `a+ρ ≤ w' < Z`,
`z' - w' < b_{M'}`, and `2^{-t'}(Z-w') ≥ 2^{-q}(Z-a-ρ)`. -/
theorem crossing {x Z a ρ : ℚ} {q : ℕ} (w : InteriorPrefix x q (a+1+ρ))
    (fZ : IsFusible Z) (lim : ¬ IsSucc Z) (below : a + ρ < Z) (top : Z + 1 ≤ x) :
    1 ≤ q ∧ ∃ t, ∃ e : StrictRankEdge (T^[t+1] x) (T^[t] x), t + 1 ≤ q ∧ Z ≤ e.base ∧
      a + ρ ≤ T^[t+1] x - 1 ∧ T^[t+1] x - 1 < Z ∧
      e.base - (T^[t+1] x - 1) < bit e.scale ∧
      bit q * (Z - a - ρ) ≤ bit (t+1) * (Z - (T^[t+1] x - 1)) := by
  rcases reverse_read w fZ lim (by linarith) with ⟨xZ, -⟩ | ⟨t, e, tq, zb, yle, cZ, ret⟩
  · exfalso; linarith
  · have eq : Z - (a+1+ρ-1) = Z - a - ρ := by ring
    rw [eq] at ret
    exact ⟨by omega, t, e, tq, zb, by linarith, cZ, (departure_formula e).2.1, ret⟩

/-- **The crossing chain from the walk.** `PullBack.crossing_chain`
with its walk arguments (`zZ`, `chart`, `retain`) discharged by `crossing`:
`b_{t'+M'} > 2^{-t'}(z'-w') ≥ 2^{-q*}(Z-a-ρ) > 2^{-p*}(Z-a)` and `1 ≤ t' ≤ q* < p*`. -/
theorem crossing_chain_walk {x Z a ρ : ℚ} {q p : ℕ} (w : InteriorPrefix x q (a+1+ρ))
    (fZ : IsFusible Z) (lim : ¬ IsSucc Z) (wide : 2 * ρ < Z - a) (ρpos : 0 < ρ)
    (top : Z + 1 ≤ x) (qp : q < p) :
    1 ≤ q ∧ ∃ t, ∃ e : StrictRankEdge (T^[t+1] x) (T^[t] x), t + 1 ≤ q ∧ Z ≤ e.base ∧
      a + ρ ≤ T^[t+1] x - 1 ∧ T^[t+1] x - 1 < Z ∧
      bit (t+1) * (e.base - (T^[t+1] x - 1)) < bit (t+1 + e.scale) ∧
      bit q * (Z - a - ρ) ≤ bit (t+1) * (e.base - (T^[t+1] x - 1)) ∧
      bit p * (Z - a) < bit q * (Z - a - ρ) := by
  obtain ⟨q1, t, e, tq, zb, lo, cZ, chart, ret⟩ :=
    crossing w fZ lim (by linarith) top
  obtain ⟨c1, c2, c3⟩ := PullBack.crossing_chain (z := e.base) wide ρpos zb chart ret qp
  exact ⟨q1, t, e, tq, zb, lo, cZ, c1, c2, c3⟩

/-! ## The lower equality -/

/-- **Floor of the crossing chart.** If `M' ≤ j*` and `Z` is on grid
`j*`, then `z' - b_{M'}` is on grid `j*` below `w' < Z`, hence at most `Z - b_{j*}`.
This is the `floor` argument of `PullBack.lower_equality_shift`. -/
theorem crossing_floor {r q Z : ℚ} {j : ℕ} (e : StrictRankEdge r q) (rZ : r - 1 < Z)
    (gZ : EnxLimit.Grid Z j) (mj : e.scale ≤ j) :
    e.base - bit e.scale ≤ Z - bit j := by
  obtain ⟨-, lt, sc, -⟩ := departure_formula e
  have gb : EnxLimit.Grid (e.base - bit e.scale) j :=
    gSub (Splits.gridF e.occupied (by omega)) (gPow _ _ mj)
  have := PullBack.bit_le_of_grid_lt gb gZ (by linarith)
  linarith

/-- **Lower equality forces `M' > j*` and `z' = Z`.** Take the crossing
chart of `crossing` (step `t' = t+1 < p*`, image `w'+1` with `a+ρ ≤ w' < Z`, base
`z' ≥ Z`), `Z` on grid `j*` with `Z - a < b_{j*}` and `ρ > 0`. Suppose the input
shift required for a lower equality at that chart,
`2^{-t'}(w' - (z' - b_{M'}))`, is at most the removed suffix
`δ = 2^{-p*}(b_{j*} - (Z-a))` (`lowerEq`: the crossing step is a lower
equality). Then `M' > j*` and `z' = Z`, so the second floor visits `Z` at
precision `M'` after `t'-1` steps. -/
theorem crossing_visits_Z {r q Z a ρ : ℚ} {t p j : ℕ} (e : StrictRankEdge r q)
    (zb : Z ≤ e.base) (lo : a + ρ ≤ r - 1) (rZ : r - 1 < Z) (ρpos : 0 < ρ)
    (tp : t + 1 < p) (gZ : EnxLimit.Grid Z j) (short : Z - a < bit j)
    (lowerEq : bit (t+1) * ((r-1) - (e.base - bit e.scale)) ≤ bit p * (bit j - (Z - a))) :
    j < e.scale ∧ e.base = Z := by
  obtain ⟨-, lt, sc, -⟩ := departure_formula e
  have mj : j < e.scale := by
    by_contra! mj
    have floor := crossing_floor e rZ gZ mj
    have := PullBack.lower_equality_shift floor lo ρpos tp short
    linarith
  refine ⟨mj, le_antisymm ?_ zb⟩
  by_contra! gt
  have gb : EnxLimit.Grid e.base e.scale := Splits.gridF e.occupied sc.le
  have := PullBack.bit_le_of_grid_lt (gUp gZ mj.le) gb gt
  linarith

end
end FusibleNumber.TheoremC.HeightBridge.EB.Walk6

#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Walk6.departure_formula
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Walk6.reverse_window
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Walk6.run_below_limit
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Walk6.reverse_step
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Walk6.reverse_read
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Walk6.crossing
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Walk6.crossing_chain_walk
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Walk6.crossing_floor
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Walk6.crossing_visits_Z
