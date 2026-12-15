module

public import Fusible.StrictChartRanks
public import Fusible.PriceLaws
public import Fusible.PositiveCommon
public import Fusible.StoppedSync
public import Fusible.PullBack

@[expose] public section

/-! Consumers of the shared chart API. The strict path stays alongside the
positive-tail data, including through specialization to the failed row. -/
namespace FusibleNumber.TheoremC.HeightBridge.EB.StrictCharts
open GapA2 Cell EnxLimit Freeze PositiveCommon
open Theorem6 (bit bit_pos)
noncomputable section

variable {x z a y P v F g θ X V : ℚ} {C p i n N K : ℕ}

theorem descends_iff : PriceLaws.Descends p z x ↔ InteriorPrefix x p z := by
  constructor
  · intro w
    induction w with
    | refl => exact .nil _
    | step e _ ih =>
      obtain ⟨above, inside⟩ := edge_interior e
      apply InteriorPrefix.step above inside
      rwa [edge_T e]
  · intro w
    induction w with
    | nil => exact .refl _
    | step above inside _ ih => exact .step (of_interior above inside) ih

theorem lag_visit {d j : ℕ} (u : StrictLag x p a i) (w : CellTrace 1 x d (cellR a j)) :
    p = d ∧ i = j :=
  PullBack.visit_unique u.1 u.2.2.to_trace w

theorem replacement {s k B : ℕ}
    (row : InputN C P v F g n) (ih : IH P) (depth : LeastGrid F N)
    (op : StrictLag F p a i) (fy : IsFusible y)
    (visit : CellTrace 2 (ref P v n) s (cellR y k))
    (atVisit : (a < y ∧ B = hmax y+1+k) ∨ (a = y ∧ LeastGrid (cellR y k) B))
    (enough : N-p ≤ B) (time : N ≤ s+B) :
    hmax F ≤ hmax (ref P v n) :=
  StoppedSync.replacement_row row ih depth op.1 op.2.1 fy op.2.2 visit atVisit enough time

/-- Construct the actual record, retaining strictness on precisely its
own lag. This also works at P because it does not use the price formula. -/
theorem descent (ih : IH P) (xp : x ≤ P) (lo : 15/8 ≤ x) (g : LeastGrid x (K+1)) :
    ∃ d : Descent x K, InteriorPrefix x d.p d.e := by
  obtain ⟨p, z, w, stop, pos⟩ := stop_of_grid lo g
  have lt := pos (Nat.succ_pos _)
  obtain ⟨_, gz⟩ := w.grid g
  let j := K+1-p
  have jp : 1 ≤ j := by unfold j; omega
  refine ⟨⟨p, z, j, trace_two w, by unfold j; omega, jp, gz.1,
    gz.2 (j-1) (by change j-1 < j; omega), stop, pure_iff w ih xp stop,
    (shift w g).lower (by norm_num)⟩, w⟩

/-- The pure arm of a *strict* descent is a first visit. -/
theorem descent_lag (d : Descent x K) (w : InteriorPrefix x d.p d.e)
    (inf : InfiniteLeftRank x) :
    ∃ a i, d.e = cellR a i ∧ StrictLag x d.p a i := by
  obtain ⟨a, i, fa, one, eq⟩ := d.pure_iff.mpr inf
  exact ⟨a, i, eq, fa, one, eq ▸ w⟩

theorem tail_lower (h : Tail C P v F g n θ X V K) : 2 < F := by
  have high := h.failed.row.high.1
  unfold Z at high
  linarith [h.failed.row.band, gapOf_pos v]

/-- Strict descent on the normalized pair. The two traces and both prices
use the same p and q as the strict prefixes. Tail.last handles θ = ε. -/
theorem paired (h : Tail C P v F g n θ X V K) :
    ∃ (dF : Descent F K) (dr : Descent (ref P v n) K),
      InteriorPrefix F dF.p dF.e ∧ InteriorPrefix (ref P v n) dr.p dr.e ∧
      PriceLaws.SourceComparison F (ref P v n) (K+1) ∧
      (hmax F = dF.p + hmax dF.e ∧ hmax (F - bit (K+1)) = dF.p + hmax (dF.e - bit dF.j)) ∧
      (hmax (ref P v n) = dr.p + hmax dr.e ∧
        hmax (ref P v n - bit (K+1)) = dr.p + hmax (dr.e - bit dr.j)) := by
  have ih := h.failed.ih
  have fp := h.F_lt_ref.trans h.ref_lt
  obtain ⟨dF, wf⟩ := descent ih fp.le (by linarith [tail_lower h]) (least_of_exact h.Fgrid h.Fexact)
  obtain ⟨dr, wr⟩ := descent ih h.ref_lt.le (by linarith [tail_lower h, h.F_lt_ref])
    (least_of_exact h.rgrid h.rexact)
  obtain ⟨fl, rl, _⟩ := h.last
  exact ⟨dF, dr, wf, wr, ⟨h.thirteen.1, h.thirteen.2.1, h.failed.loss⟩,
    dF.price ih h.failed.row.split.left fp fl, dr.price ih h.ref_fusible h.ref_lt rl⟩

/-- Align the finite-source price theorem with any supplied strict
descent by uniqueness of the low stop. -/
theorem finite_end (h : Tail C P v F g n θ X V K) (d : Descent F K)
    (w : InteriorPrefix F d.p d.e) (inf : InfiniteLeftRank (F + bit (K+1))) :
    FiniteEnd d := by
  classical
  intro fin
  have low := d.stop.resolve_left (mt d.pure_iff.mp fin)
  have ex : ∃ i, ¬ HasLeftRank i F := not_forall.mp fin
  have hp : 0 < Nat.find ex := by
    by_contra! bad
    have no := Nat.find_spec ex
    rw [show Nat.find ex = 0 by omega] at no
    exact no h.failed.row.split.left
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hp.ne'
  have rank := not_not.mp (Nat.find_min ex (show m < Nat.find ex by omega))
  have no := Nat.find_spec ex
  rw [hm] at no
  have room := h.upper_occupied.2.trans h.ref_lt.le
  obtain ⟨j, p, eq, _, sum, path, _⟩ := PriceLaws.finite_source_price h.failed.ih
    (by linarith [tail_lower h] : 15/8 ≤ F) h.Fgrid h.Fexact rank no room inf
  obtain ⟨same, terminal⟩ := stop_unique w (descends_iff.mp path)
    (.inl low.2) (.inl (sub_lt_self _ (bit_pos j)))
  have depth := d.depth
  have je : d.j = j := by omega
  rw [je]
  rw [eq] at rank no
  exact ⟨terminal, rank, no⟩

end
end FusibleNumber.TheoremC.HeightBridge.EB.StrictCharts

#print axioms FusibleNumber.TheoremC.HeightBridge.EB.StrictCharts.descends_iff
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.StrictCharts.lag_visit
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.StrictCharts.replacement
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.StrictCharts.descent
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.StrictCharts.descent_lag
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.StrictCharts.tail_lower
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.StrictCharts.paired
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.StrictCharts.finite_end
