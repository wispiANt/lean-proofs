module

public import Fusible.StrictCharts

@[expose] public section

/-! Closed perturbations of strict charts. Only the half-open part uses
the old canonical formula. -/
namespace FusibleNumber.TheoremC.HeightBridge.EB.StrictCharts
open GapA2 Cell EnxLimit Freeze
open Theorem6 (bit bit_pos bit_le bit_succ)
noncomputable section

variable {q r a b x z δ : ℚ} {i j p k : ℕ}

/-- Reduced depth at index zero is the depth of the base. -/
theorem translate_depth : LeastGrid (cellR a 0) k ↔ LeastGrid a k := by
  have eq : cellR a 0 = a+1 := Theorem6.edge_zero a
  rw [eq]
  have back {m : ℕ} (g : EnxLimit.Grid (a+1) m) : EnxLimit.Grid a m := by
    simpa using gSub g (gOne m)
  exact ⟨fun h => ⟨back h.1, fun j lt g => h.2 j lt (gAdd g (gOne j))⟩,
    fun h => ⟨gAdd h.1 (gOne k), fun j lt g => h.2 j lt (back g)⟩⟩

/-- A positive-index cell lies half a coarser tick above its predecessor. -/
theorem positive_depth (fa : IsFusible a) (i : ℕ) :
    LeastGrid (cellR a (i+1)) (hmax a+1+(i+1)) := by
  refine ⟨ReferenceBit.cell_grid fa _, ?_⟩
  intro j lt g
  have prev := ReferenceBit.cell_grid fa i
  have diff := gSub (gUp g (by omega : j ≤ hmax a+1+i)) prev
  rw [ReferenceBit.cell_width, add_sub_cancel_left] at diff
  exact Splits.not_grid_half _ diff

theorem lag_reduced_depth (w : StrictLag x p a i) (g : LeastGrid x k) :
    (i = 0 ∧ LeastGrid a (k-p)) ∨ (0 < i ∧ k-p = hmax a+1+i) := by
  have h := (lag_grid w g).2
  cases i with
  | zero => exact .inl ⟨rfl, translate_depth.mp h⟩
  | succ i =>
    have depth := positive_depth w.1 i
    refine .inr ⟨Nat.succ_pos _, le_antisymm ?_ ?_⟩
    · exact le_of_not_gt (fun lt => h.2 _ lt depth.1)
    · exact le_of_not_gt (fun lt => depth.2 _ lt h.1)

theorem tick_scale (pk : p ≤ k) : 2^p * bit k = bit (k-p) := by
  have eq : (2:ℚ)^k = 2^p * 2^(k-p) := by rw [← pow_add, Nat.add_sub_of_le pk]
  unfold bit
  rw [eq]
  field_simp

/-- A resolving grid already suffices. Both ends are on a coarser grid. -/
theorem chart_room (e : StrictRankEdge r q) (g : EnxLimit.Grid q k) :
    e.scale + 1 < k ∧ Theorem6.edge e.base e.idx + bit k ≤ q ∧
      q + bit k ≤ Theorem6.edge e.base (e.idx+1) := by
  obtain ⟨above, inside⟩ := edge_interior e
  have scale := (StrictProof.stripTick above inside g).1
  obtain ⟨ha, hi⟩ := window_labels e.occupied e.lower.le e.upper
  rw [ha, hi] at scale
  have left := ReferenceBit.cell_grid e.occupied e.idx
  have right := ReferenceBit.cell_grid e.occupied (e.idx+1)
  exact ⟨scale, gStep (gUp left (by omega : hmax e.base+1+e.idx ≤ k)) g e.lower,
    gStep g (gUp right (by omega : hmax e.base+1+(e.idx+1) ≤ k)) e.upper⟩

theorem affine (a q δ : ℚ) (i : ℕ) :
    ref (q+δ) a i = ref q a i + 2*δ := by
  unfold ref partner
  ring

theorem closed_chart (e : StrictRankEdge r q) (g : LeastGrid q k) (bound : |δ| ≤ bit k) :
    Theorem6.edge e.base e.idx ≤ q+δ ∧ q+δ ≤ Theorem6.edge e.base (e.idx+1) ∧
      ref (q+δ) e.base e.idx = r+2*δ := by
  obtain ⟨_, left, right⟩ := chart_room e g.1
  obtain ⟨l, u⟩ := abs_le.mp bound
  exact ⟨by linarith, by linarith, by rw [affine, e.reference]⟩

theorem half_open (fa : IsFusible a) (lo : Theorem6.edge a i ≤ x)
    (hi : x < Theorem6.edge a (i+1)) : T x = ref x a i :=
  T_eq (Theorem6.iv_of_edges fa lo hi)

theorem lower_endpoint (fa : IsFusible a) (i : ℕ) :
    T (Theorem6.edge a i) = ref (Theorem6.edge a i) a i ∧
    Bottom (Theorem6.edge a i) :=
  ⟨half_open fa le_rfl (Theorem6.edge_strict a (Nat.lt_succ_self i)), cell_bottom fa i⟩

theorem affine_top (a : ℚ) (i : ℕ) : ref (Theorem6.edge a (i+1)) a i = a+1 := by
  unfold ref partner Theorem6.edge Theorem6.S S
  rw [pow_succ]
  ring

theorem upper_endpoint (fa : IsFusible a) (i : ℕ) :
    ref (Theorem6.edge a (i+1)) a i = a+1 ∧
    T (Theorem6.edge a (i+1)) = ref (Theorem6.edge a (i+1)) a (i+1) ∧
    T (Theorem6.edge a (i+1)) < a+1 ∧ Bottom (Theorem6.edge a (i+1)) := by
  have h := lower_endpoint fa (i+1)
  refine ⟨affine_top a i, h.1, ?_, h.2⟩
  change T (cellR a (i+1)) < a+1
  rw [T_cellR fa]
  exact sub_lt_self _ (div_pos (gapOf_pos a) (by positivity))

/-- The old inverse is legal even at the closed top. -/
theorem closed_fusion (lo : Theorem6.edge a i ≤ x) (hi : x ≤ Theorem6.edge a (i+1)) :
    |Splits.sj a (i+1) - ref x a i| < 1 ∧
    (Splits.sj a (i+1) + ref x a i + 1)/2 = x := by
  rcases hi.eq_or_lt with eq | lt
  · subst x
    rw [affine_top, Splits.sj_c, show hmax a+(i+1) = hmax a+1+i by omega]
    change |a + 2 * gapOf a - bit (hmax a+1+i) - (a+1)| < 1 ∧
      (a + 2 * gapOf a - bit (hmax a+1+i) + (a+1) + 1)/2 = cellR a (i+1)
    have small : bit (hmax a+1+i) ≤ gapOf a := bit_le (by omega : hmax a+1 ≤ hmax a+1+i)
    have half : gapOf a ≤ 1/2 := bit_le (by omega : 1 ≤ hmax a+1)
    rw [abs_lt, ReferenceBit.cell_value, ← Nat.add_assoc, bit_succ]
    constructor
    · constructor <;> linarith [gapOf_pos a, bit_pos (hmax a+1+i)]
    · ring
  · exact Theorem6.window_fusion lo lt

theorem closed_inverse (fa : IsFusible a) (lo : Theorem6.edge a i ≤ x)
    (hi : x ≤ Theorem6.edge a (i+1)) (fr : IsFusible (ref x a i)) : IsFusible x := by
  obtain ⟨legal, eq⟩ := closed_fusion lo hi
  exact eq ▸ IsFusible.fuse _ _ (Splits.sj_fus fa _).1 fr legal

/-- The affine image at an upper equality misses every subsequent closed
window with strictly smaller occupied base. -/
theorem no_next_after_top (fa : IsFusible a) (fb : IsFusible b) (ba : b < a) (i j : ℕ) :
    Theorem6.edge b (j+1) < ref (Theorem6.edge a (i+1)) a i := by
  have adj : S b ≤ a := le_of_not_gt (fun lt => (succ_eq fb).2 a fa ⟨ba, lt⟩)
  rw [affine_top]
  exact (ReferenceBit.cell_bounds b (j+1)).2.trans_le (by linarith)

theorem consecutive_bases (e : StrictRankEdge r q) (f : StrictRankEdge z r) :
    f.base < e.base := by
  have up : 0 < e.base + 1 - r := e.deficit_bounds.1
  have lo : f.base + 1 ≤ Theorem6.edge f.base f.idx :=
    (ReferenceBit.cell_bounds f.base f.idx).1
  linarith [f.lower]

theorem top_last (e : StrictRankEdge r q) (f : StrictRankEdge z r) :
    Theorem6.edge f.base (f.idx+1) <
      ref (Theorem6.edge e.base (e.idx+1)) e.base e.idx :=
  no_next_after_top e.occupied f.occupied (consecutive_bases e f) e.idx f.idx

theorem shift_step (e : StrictRankEdge r q) (g : EnxLimit.Grid q k)
    (h : 0 ≤ δ) (le : δ ≤ bit k) :
    2 ≤ q-δ ∧ T (q-δ) = r-2*δ := by
  have left := (chart_room e g).2.1
  have lo : Theorem6.edge e.base e.idx ≤ q-δ := by linarith
  have hi := (sub_le_self q h).trans_lt e.upper
  have hbase : e.base + 1 ≤ Theorem6.edge e.base e.idx :=
    (ReferenceBit.cell_bounds e.base e.idx).1
  refine ⟨by linarith [e.one], ?_⟩
  rw [half_open e.occupied lo hi, sub_eq_add_neg, affine, e.reference]
  ring

theorem shift_scaled (w : InteriorPrefix x p z) (g : LeastGrid x k)
    (h : 0 ≤ δ) (le : δ ≤ bit k) :
    CellTrace 2 (x-δ) p (z-2^p*δ) := by
  induction w generalizing k δ with
  | nil y => simpa using CellTrace.nil (floor := 2) (y-δ)
  | @step q d z above inside _ ih =>
    obtain ⟨lo, eq⟩ := shift_step (of_interior above inside) g.1 h le
    obtain ⟨pos, grid⟩ := interior_grid_step above inside g
    have dbl : 2*δ ≤ bit (k-1) := by
      have hb := bit_succ (k-1)
      rw [Nat.sub_add_cancel pos] at hb
      linarith
    apply CellTrace.step lo
    rw [eq, pow_succ, mul_assoc]
    exact ih grid (by positivity) dbl

end
end FusibleNumber.TheoremC.HeightBridge.EB.StrictCharts

#print axioms FusibleNumber.TheoremC.HeightBridge.EB.StrictCharts.translate_depth
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.StrictCharts.positive_depth
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.StrictCharts.lag_reduced_depth
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.StrictCharts.tick_scale
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.StrictCharts.chart_room
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.StrictCharts.affine
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.StrictCharts.closed_chart
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.StrictCharts.half_open
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.StrictCharts.lower_endpoint
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.StrictCharts.affine_top
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.StrictCharts.upper_endpoint
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.StrictCharts.closed_fusion
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.StrictCharts.closed_inverse
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.StrictCharts.no_next_after_top
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.StrictCharts.consecutive_bases
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.StrictCharts.top_last
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.StrictCharts.shift_step
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.StrictCharts.shift_scaled
