module

public import MeshProgram
public import ZeroSharp

@[expose] public section

/-! Numeric enclosure tests for zero-index tiles. Each tile can refine a
transfer cell, or use the analytic clock beyond E. -/
open Set
namespace TwoColours.Cells
open Reduced

namespace EndTest

variable (Q : ℕ) (w : Zero.Tile)

def left := Fr.frac w.a Q
def right := Fr.frac (w.a+w.width) Q
def den (r : ℕ) (x : Fr) :=
  ((Fr.nat 1).sub x).add ((Fr.nat r).mul (((Fr.nat 2).mul x).sub (Fr.nat 1)))

def base (x : Fr) := ((Fr.nat 4).mul x).mul ((Fr.nat 1).sub x)

lemma den_eq {x : Fr} (r : ℕ) (h : 1/2 ≤ x.val) (ht : x.val < 1) :
    (den r x).val = Knots.endDen r x.val := by
  simp only [den,Knots.endDen,Fr.vadd,Fr.vsub,Fr.vmul,Fr.vnat,Nat.cast_one,Nat.cast_ofNat,
    max_eq_right (sub_nonneg.mpr ht.le),max_eq_right (by linarith : 0 ≤ 2*x.val-1)]

lemma base_eq {x : Fr} (ht : x.val < 1) :
    (base x).val = 4*x.val*(1-x.val) := by
  simp only [base,Fr.vsub,Fr.vmul,Fr.vnat,Nat.cast_one,Nat.cast_ofNat,
    max_eq_right (sub_nonneg.mpr ht.le)]

def density (d x y power : Fr) :=
  (((d.div ((Fr.nat 1).sub x)).mul (power.div y)).div y)

def tail (t : Mesh) :=
  let a := left Q w
  let b := right Q w
  let lo := den t.l a
  let hi := den t.H b
  t.w.E.le a &&
  (Fr.frac w.d Q).le (density lo a b ((base b).powFloor t.H t.prec)) &&
  (density hi b a ((base a).upperPow t.l t.prec)).le (Fr.frac (w.d+w.extra) Q) &&
  ((Fr.nat 1).div lo).le (Fr.frac w.M Q) &&
  (Fr.frac w.T Q).le (((Fr.nat 1).div hi).div ((Fr.nat 1).sub a))

def inner (t : Mesh) (i : ℕ) :=
  let c := t.cells i
  decide (i < t.count) &&
  (t.x i).le (left Q w) && (right Q w).le (t.x (i+1)) &&
  (Fr.frac w.d Q).le c.dlo && c.dhi.le (Fr.frac (w.d+w.extra) Q) &&
  (c.band.box.diagZero (t.l-1) t.prec).le (Fr.frac w.M Q) &&
  (Fr.frac w.T Q).le (c.band.box.tZero (t.H-1) t.prec)

lemma left_val : (left Q w).val = (w.row.val Q).a := by
  simp [left,Zero.Tile.row,Zero.ZRow.val,Fr.frac]
lemma right_val : (right Q w).val = (w.row.val Q).b := by
  simp [right,Zero.Tile.row,Zero.ZRow.val,Fr.frac]

variable {Q w} {t : Mesh} {r i : ℕ}

lemma tail_ok (hr : 1 ≤ t.l) (hl : t.l ≤ r) (hu : r ≤ t.H)
    (k : Knots r t.w.F.val t.w.E.val t.w.L.val t.w.c.val t.w.lam.val)
    (ord : (left Q w).val ≤ (right Q w).val) (top : (right Q w).val < 1)
    (ok : tail Q w t = true) :
    Zero.Covers k.clock k.strip.dh k.strip.m (w.row.val Q) := by
  simp only [tail,Bool.and_eq_true,Fr.vle] at ok
  obtain ⟨⟨⟨⟨ha,hd⟩,hD⟩,hM⟩,hT⟩ := ok
  have h1 := k.e.1.le.trans ha
  have h2 := h1.trans ord
  have ht := ord.trans_lt top
  have hb : (base (left Q w)).val ≤ 1 := by
    rw [base_eq ht]
    nlinarith [sq_nonneg (2*(left Q w).val-1)]
  have hlo := Fr.powFloor_le (base (right Q w)) t.H t.prec
  have hhi := Fr.upperPow_ok hb t.l t.prec
  have d1 := Knots.endDen_pos t.l h1 ht
  have d2 := Knots.endDen_pos t.H h2 top
  simp only [density,Fr.vdiv,Fr.vmul,Fr.vsub,Fr.vnat,Nat.cast_one,
    max_eq_right (sub_nonneg.mpr ht.le),max_eq_right (sub_nonneg.mpr top.le),
    den_eq _ h1 ht,den_eq _ h2 top] at hd hD hM hT
  rw [base_eq top] at hlo
  rw [base_eq ht] at hhi
  have apos := (left Q w).nn
  have bpos := (right Q w).nn
  have d1' := div_nonneg d1.le (sub_nonneg.mpr ht.le)
  have d2' := div_nonneg d2.le (sub_nonneg.mpr top.le)
  refine k.end_row hr hl hu ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
    try simp only [← left_val,← right_val]
  · exact ha
  · exact ord
  · exact top
  · refine le_trans ?_ (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hlo bpos) d1') bpos)
    simpa [Fr.frac,Zero.ZRow.val,Zero.Tile.row] using hd
  · refine le_trans (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hhi apos) d2') apos) ?_
    simpa [Fr.frac,Zero.ZRow.val,Zero.Tile.row] using hD
  · simpa [Fr.frac,Zero.ZRow.val,Zero.Tile.row] using hM
  · simp only [Zero.ZRow.val,Zero.Tile.row,Int.cast_natCast]
    positivity
  · simpa [Fr.frac,Zero.ZRow.val,Zero.Tile.row] using hT

lemma inner_ok (hr : 5 ≤ t.l) (hl : t.l ≤ r) (hu : r ≤ t.H)
    (k : Knots r t.w.F.val t.w.E.val t.w.L.val t.w.c.val t.w.lam.val)
    (v : t.Valid k.clock t.R k.strip.dh k.strip.m t.shifts)
    (pos : 0 < (left Q w).val) (ord : (left Q w).val ≤ (right Q w).val)
    (top : (right Q w).val < 1) (ok : inner Q w t i = true) :
    Zero.Covers k.clock k.strip.dh k.strip.m (w.row.val Q) := by
  simp only [inner,Bool.and_eq_true,decide_eq_true_eq,Fr.vle] at ok
  obtain ⟨⟨⟨⟨⟨⟨hi,ha⟩,hb⟩,hd⟩,hD⟩,hM⟩,hT⟩ := ok
  rw [left_val] at ha pos ord
  rw [right_val] at hb top ord
  refine TransferCell.sharp_zero (L := t.l-1) (H := t.H-1) (prec := t.prec)
    (c := t.cells i) (R := t.R) (u := t.shifts)
    (by omega) (by omega) (by omega) pos ord top ?_ ?_ ?_ ?_ ?_ ?_
  · simp only [Zero.ZRow.val,Zero.Tile.row,Int.cast_natCast]
    positivity
  · simpa [Fr.frac,Zero.ZRow.val,Zero.Tile.row] using hd
  · simpa [Fr.frac,Zero.ZRow.val,Zero.Tile.row] using hD
  · simpa [Fr.frac,Zero.ZRow.val,Zero.Tile.row] using hM
  · simpa [Fr.frac,Zero.ZRow.val,Zero.Tile.row] using hT
  · intro p hp
    exact v.cover i hi p ⟨ha.trans_lt hp.1,hp.2.trans_le hb⟩

end EndTest
end TwoColours.Cells
