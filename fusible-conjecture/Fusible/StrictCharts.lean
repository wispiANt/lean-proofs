module

public import Fusible.RankExceptionBudget
public import Fusible.FirstCellGrid
public import Fusible.ReferenceBit

@[expose] public section

/-! Strict steps, truncated paths and first visits. No height or occupancy
assumption on the starting point is needed for the conversions. -/
namespace FusibleNumber.TheoremC.HeightBridge.EB.StrictCharts
open GapA2 Cell EnxLimit Freeze
open Theorem6 (bit)
noncomputable section

def StrictLag (x : ℚ) (p : ℕ) (a : ℚ) (i : ℕ) : Prop :=
  IsFusible a ∧ 1 ≤ a ∧ InteriorPrefix x p (cellR a i)

variable {x y z q r a b : ℚ} {i j k p d : ℕ}

/-- Reconcile the ambient InIv definition used by InteriorPrefix with the
two-label definition used by strict_canonical_edges. -/
theorem bottom_iff : Bottom q ↔ Theorem6.Bottom q := by
  constructor
  · rintro ⟨v, w, n, iv, eq⟩
    have hw := succ_unique iv.1 iv.2.1 iv.2.2.1 iv.2.2.2.1
    refine ⟨v, n, iv.1, ?_⟩
    rw [eq, hw, edge, add_sub_cancel_left]
    rfl
  · rintro ⟨v, n, fv, rfl⟩
    refine ⟨v, S v, n, Theorem6.iv_of_edges fv le_rfl
      (Theorem6.edge_strict v (Nat.lt_succ_self n)), ?_⟩
    rw [edge, S, add_sub_cancel_left]
    rfl

theorem cell_bottom (fa : IsFusible a) (i : ℕ) : Bottom (cellR a i) :=
  bottom_iff.mpr ⟨a, i, fa, rfl⟩

theorem window_labels (fa : IsFusible a) (lo : Theorem6.edge a i ≤ q)
    (hi : q < Theorem6.edge a (i+1)) : base q = a ∧ idx q = i := by
  have ba := Theorem6.base_edges fa lo hi
  have one : 1 ≤ q := by
    have := ba.2.1
    linarith [nonneg fa]
  have eq := Theorem6.base_unique (base_spec one) ba
  have iv := strip_spec one
  rw [eq] at iv
  have seg : Theorem6.edge a (idx q) ≤ q ∧ q < Theorem6.edge a (idx q+1) := by
    simpa [Theorem6.edge, Theorem6.S] using And.intro iv.2.2.2.2.1 iv.2.2.2.2.2
  refine ⟨eq, ?_⟩
  rcases lt_trichotomy (idx q) i with lt | same | gt
  · exact ((Theorem6.edge_strict a).monotone lt |>.trans lo |>.not_gt seg.2).elim
  · exact same
  · exact ((Theorem6.edge_strict a).monotone gt |>.trans seg.1 |>.not_gt hi).elim

theorem edge_T (e : StrictRankEdge r q) : T q = r :=
  (T_eq (Theorem6.iv_of_edges e.occupied e.lower.le e.upper)).trans e.reference

theorem edge_interior (e : StrictRankEdge r q) : 2 ≤ q ∧ ¬ Bottom q := by
  have bound : e.base + 1 ≤ q := (ReferenceBit.cell_bounds e.base e.idx).1.trans e.lower.le
  refine ⟨by linarith [e.one], ?_⟩
  intro bot
  obtain ⟨v, n, fv, eq⟩ := bottom_iff.mp bot
  have h := window_labels e.occupied e.lower.le e.upper
  have h' := window_labels fv eq.ge (eq.trans_lt (Theorem6.edge_strict v (Nat.lt_succ_self n)))
  rw [← h'.1, ← h'.2, h.1, h.2] at eq
  exact e.lower.ne eq.symm

def of_interior (h : 2 ≤ q) (inside : ¬ Bottom q) : StrictRankEdge (T q) q where
  base := base q
  idx := idx q
  occupied := (base_spec (by linarith : 1 ≤ q)).1
  one := (base_spec (by linarith : 1 ≤ q)).2.2 1 R2.one_fus (by linarith)
  lower := by
    have iv := strip_spec (by linarith : 1 ≤ q)
    apply lt_of_le_of_ne
    · simpa [Theorem6.edge, Theorem6.S] using iv.2.2.2.2.1
    · exact fun eq => inside (bottom_iff.mpr ⟨_, _, iv.1, eq.symm⟩)
  upper := by
    simpa [Theorem6.edge, Theorem6.S] using (strip_spec (by linarith : 1 ≤ q)).2.2.2.2.2
  reference := rfl

theorem edge_iff : Nonempty (StrictRankEdge r q) ↔ 2 ≤ q ∧ ¬ Bottom q ∧ T q = r := by
  constructor
  · rintro ⟨e⟩
    exact ⟨(edge_interior e).1, (edge_interior e).2, edge_T e⟩
  · rintro ⟨above, inside, rfl⟩
    exact ⟨of_interior above inside⟩

theorem edge_prefix (e : StrictRankEdge r q) : InteriorPrefix q 1 r := by
  obtain ⟨above, inside⟩ := edge_interior e
  rw [← edge_T e]
  exact .step above inside (.nil _)

theorem trace_two (w : InteriorPrefix x p z) : CellTrace 2 x p z := by
  induction w with
  | nil => exact .nil _
  | step above _ _ tail => exact .step above tail

theorem append (u : InteriorPrefix x p y) (v : InteriorPrefix y d z) :
    InteriorPrefix x (p+d) z := by
  induction u with
  | nil => simpa using v
  | step above inside _ ih => simpa only [Nat.succ_add] using InteriorPrefix.step above inside (ih v)

theorem split (w : InteriorPrefix x (p+d) z) :
    InteriorPrefix x p (T^[p] x) ∧ InteriorPrefix (T^[p] x) d z := by
  induction p generalizing x with
  | zero => exact ⟨.nil _, by simpa using w⟩
  | succ p ih =>
    rw [Nat.succ_add] at w
    cases w with
    | step above inside tail =>
      obtain ⟨head, rest⟩ := ih tail
      rw [Function.iterate_succ_apply]
      exact ⟨.step above inside head, rest⟩

theorem first (w : InteriorPrefix x p z) (lt : d < p) :
    2 ≤ T^[d] x ∧ ¬ Bottom (T^[d] x) := by
  obtain ⟨m, eq⟩ := Nat.exists_eq_add_of_le (show d+1 ≤ p from lt)
  rw [show p = d+(m+1) by omega] at w
  have tail := (split (p := d) w).2
  cases tail with
  | step above inside _ => exact ⟨above, inside⟩

/-- The extra condition needed to turn a floor-two trace into strict
evidence is exactly the absence of earlier bottoms. -/
theorem prefix_iff : InteriorPrefix x p z ↔
    CellTrace 2 x p z ∧ ∀ d < p, ¬ Bottom (T^[d] x) := by
  constructor
  · exact fun w => ⟨trace_two w, fun _ lt => (first w lt).2⟩
  · rintro ⟨trace, clean⟩
    induction trace with
    | nil => exact .nil _
    | @step y d z above _ ih =>
      refine .step above (clean 0 (Nat.succ_pos _)) (ih ?_)
      intro m lt
      have h := clean (m+1) (Nat.succ_lt_succ lt)
      rwa [Function.iterate_succ_apply] at h

theorem stop_unique (u : InteriorPrefix x p y) (v : InteriorPrefix x d z)
    (hy : y < 2 ∨ Bottom y) (hz : z < 2 ∨ Bottom z) : p = d ∧ y = z := by
  rcases lt_trichotomy p d with lt | eq | gt
  · have h := first v lt
    rw [u.to_trace.at_end] at h
    exact (hy.elim h.1.not_gt h.2).elim
  · subst d
    exact ⟨rfl, u.to_trace.at_end.symm.trans v.to_trace.at_end⟩
  · have h := first u gt
    rw [v.to_trace.at_end] at h
    exact (hz.elim h.1.not_gt h.2).elim

theorem lag_unique (u : StrictLag x p a i) (v : StrictLag x d b j) :
    p = d ∧ a = b ∧ i = j := by
  obtain ⟨eq, same⟩ := stop_unique u.2.2 v.2.2 (.inr (cell_bottom u.1 i)) (.inr (cell_bottom v.1 j))
  exact ⟨eq, ReferenceBit.cell_unique u.1 v.1 same⟩

theorem lag_grid (u : StrictLag x p a i) (g : LeastGrid x k) :
    p ≤ k ∧ LeastGrid (cellR a i) (k-p) := u.2.2.grid g

theorem lag_zero (fa : IsFusible a) (one : 1 ≤ a) (i : ℕ) :
    StrictLag (cellR a i) 0 a i := ⟨fa, one, .nil _⟩

theorem lag_translate (fa : IsFusible a) (one : 1 ≤ a) : StrictLag (a+1) 0 a 0 := by
  rw [← Theorem6.edge_zero]
  exact lag_zero fa one 0

theorem lag_two : StrictLag 2 0 1 0 := by
  simpa only [one_add_one_eq_two] using lag_translate R2.one_fus le_rfl

/-- All shifted departures still lie at or above 2. The shifted prefix
can hit a bottom early, so this returns an ordinary trace. -/
theorem shift (w : InteriorPrefix x p z) (g : LeastGrid x k) :
    CellTrace 2 (x - bit k) p (z - bit (k-p)) := by
  induction w generalizing k with
  | nil => exact .nil _
  | @step q d z above inside _ ih =>
    obtain ⟨_, lo, _, eq⟩ := StrictProof.stripTick above inside g.1
    apply CellTrace.step lo
    rw [eq, show k-(d+1) = k-1-d by omega]
    exact ih (interior_grid_step above inside g).2

end
end FusibleNumber.TheoremC.HeightBridge.EB.StrictCharts

#print axioms FusibleNumber.TheoremC.HeightBridge.EB.StrictCharts.bottom_iff
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.StrictCharts.cell_bottom
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.StrictCharts.window_labels
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.StrictCharts.edge_T
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.StrictCharts.edge_interior
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.StrictCharts.edge_iff
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.StrictCharts.edge_prefix
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.StrictCharts.trace_two
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.StrictCharts.append
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.StrictCharts.split
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.StrictCharts.first
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.StrictCharts.prefix_iff
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.StrictCharts.stop_unique
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.StrictCharts.lag_unique
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.StrictCharts.lag_grid
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.StrictCharts.lag_zero
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.StrictCharts.lag_translate
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.StrictCharts.lag_two
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.StrictCharts.shift
