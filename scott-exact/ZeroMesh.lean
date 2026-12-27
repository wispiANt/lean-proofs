module

public import ZeroSuffix

@[expose] public section

/-! A right-to-left walk checks tile adjacency, density and charge
enclosures, and the late budget for each conditional ceiling. The tile
source is a transfer cell before E and the analytic end clock from E on. -/
open Set
namespace TwoColours.Cells.ZeroPlan
open Reduced EndTest

variable {n : ℕ} (z : ZeroPlan) (t : Mesh) (a : Program n)

def data (w : Zero.Tile) :=
  let u := Fr.frac w.U a.Q
  let i := z.index w.a
  if t.w.E.le (left a.Q w) then
    tail a.Q w t && u.le a.budget.B
  else
    EndTest.inner a.Q w t i && (u.add (z.suffix i)).le a.budget.B

def walk : ℕ → List Zero.Tile → Bool
  | b, [] => decide (b = z.start)
  | b, w::ws =>
      decide (w.a + w.width = b) && decide (0 < w.a) && decide (b < a.Q) &&
      decide (a.ref ≤ w.U) && z.data t a w && walk w.a ws

def check := z.front t a && z.walk t a a.last a.tiles

variable {z t a} {r : ℕ} {q : ℕ → Quote} {limit : ℕ}

private lemma grid_ok
    (k : Knots r t.w.F.val t.w.E.val t.w.L.val t.w.c.val t.w.lam.val)
    (hr : 5 ≤ t.l) (hl : t.l ≤ r) (hu : r ≤ t.H)
    (valid : t.Valid k.clock t.R k.strip.dh k.strip.m t.shifts)
    (prop : Proposals t.shifts) (front : z.front t a = true)
    (hQ : 0 < a.Q) {b : ℕ} {ws : List Zero.Tile} (ok : z.walk t a b ws = true) :
    Zero.Grid k.clock t.R k.strip.dh k.strip.m (cuts k.clock t.shifts)
      a.budget.B.val (a.ref/a.Q) (z.start/a.Q) (b/a.Q)
      ((ws.map Zero.Tile.row).map (Zero.ZRow.val a.Q)) := by
  have hQ' : (0:ℝ) < a.Q := by exact_mod_cast hQ
  induction ws generalizing b with
  | nil =>
    simp only [walk,decide_eq_true_eq] at ok
    subst b
    exact Zero.Grid.nil
  | cons w ws ih =>
    simp only [walk,Bool.and_eq_true,decide_eq_true_eq] at ok
    obtain ⟨⟨⟨⟨⟨h,ha⟩,hb⟩,hu'⟩,hd⟩,next⟩ := ok
    subst b
    have pos : 0 < (left a.Q w).val := by
      simp only [left,Fr.frac,Fr.vdiv,Fr.vnat]
      positivity
    have ord : (left a.Q w).val ≤ (right a.Q w).val := by
      simp only [left,right,Fr.frac,Fr.vdiv,Fr.vnat]
      exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (by omega)) hQ'.le
    have top : (right a.Q w).val < 1 := by
      simp only [right,Fr.frac,Fr.vdiv,Fr.vnat]
      exact (div_lt_one hQ').mpr (Nat.cast_lt.mpr hb)
    have left' : (w.row.val a.Q).a = (w.a:ℝ)/a.Q := by
      simp [Zero.Tile.row,Zero.ZRow.val]
    have right' : (w.row.val a.Q).b = (↑(w.a+w.width:ℕ):ℝ)/a.Q := by
      simp [Zero.Tile.row,Zero.ZRow.val]
    have U : (w.row.val a.Q).U = (Fr.frac w.U a.Q).val := by
      simp [Zero.Tile.row,Zero.ZRow.val,Fr.frac]
    have H : Zero.Covers k.clock k.strip.dh k.strip.m (w.row.val a.Q) ∧
        ∀ p ∈ Ioo (0:ℝ) 1, (w.row.val a.Q).a ≤ p →
          (w.row.val a.Q).U + singleLate k.clock t.R (cuts k.clock t.shifts) 0 p ≤
            a.budget.B.val := by
      unfold data at hd
      dsimp only at hd
      split at hd
      next he =>
        simp only [Bool.and_eq_true,Fr.vle] at hd
        refine ⟨tail_ok (by omega) hl hu k ord top hd.1,?_⟩
        intro p _ hp
        rw [Fr.vle,left_val] at he
        rw [U,stopped k (he.trans hp),add_zero]
        exact hd.2
      next =>
        simp only [Bool.and_eq_true,Fr.vle,Fr.vadd] at hd
        refine ⟨inner_ok hr hl hu k valid pos ord top hd.1,?_⟩
        intro p hp hp'
        have idx := hd.1
        simp only [EndTest.inner,Bool.and_eq_true,Fr.vle,left_val] at idx
        have late := suffix_ok k hr hl hu valid prop front (z.index w.a) p hp
          (idx.1.1.1.1.1.2.trans hp')
        rw [U]
        exact (add_le_add le_rfl late).trans hd.2
    rw [← right',List.map_cons,List.map_cons]
    refine Zero.Grid.push H.1 ?_ H.2 ?_
    · rw [U,Fr.frac,Fr.vdiv,Fr.vnat,Fr.vnat]
      exact div_le_div_of_nonneg_right (Nat.cast_le.mpr hu') hQ'.le
    · rw [left']
      exact ih next

theorem sound (z : ZeroPlan) (h : t.Checked a q limit)
    (high : ∀ i < t.count, ∀ j, 2 < j → (t.cells i).band.shift j = Fr.nat 0)
    (hl : t.l ≤ r) (hu : r ≤ t.H)
    (k : Knots r t.w.F.val t.w.E.val t.w.L.val t.w.c.val t.w.lam.val)
    (initial : ∀ v ∈ Ioo (0:ℝ) (t.x 0).val, v < 1 →
      (a.bands 0).Covers k.clock t.R k.strip.dh k.strip.m t.shifts v)
    (ok : z.check t a = true) :
    Zero.Start k.clock t.R (cuts k.clock t.shifts) k.strip.m a.budget.B.val
      (a.ref/a.Q) (a.initial/a.Q) (z.start/a.Q) ∧
    Zero.Grid k.clock t.R k.strip.dh k.strip.m (cuts k.clock t.shifts)
      a.budget.B.val (a.ref/a.Q) (z.start/a.Q) (a.last/a.Q)
      ((a.tiles.map Zero.Tile.row).map (Zero.ZRow.val a.Q)) := by
  obtain ⟨_,valid⟩ := Mesh.realize hl hu h.mesh t.initialFee
  have prop := Mesh.proposals h.shifts high
  rw [check,Bool.and_eq_true] at ok
  exact ⟨start_ok k h.rank hl hu valid prop ok.1 initial,
    grid_ok k h.rank hl hu valid prop ok.1 h.costs.scale ok.2⟩

end TwoColours.Cells.ZeroPlan
