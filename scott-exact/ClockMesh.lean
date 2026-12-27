module

public import AffineCell

@[expose] public section

/-! Check all clock cells on a common mesh, with no real-valued search
for transfer enclosures remaining once prices and proposals are given. -/
open Set
namespace TwoColours.Cells
open Reduced

inductive Piece
  | affine (s : AffineCell)
  | strip (s : StripCell)

namespace Piece
def tau : Piece → Span
  | .affine s => s.tau
  | .strip s => s.tau

def check (w : KnotBox) (l H prec steps scale : ℕ) (δ : Span)
    (x y : Fr) (c : TransferCell) : Piece → Bool
  | .affine s => s.a.le x && y.le s.b && δ.inside s.delta &&
      s.check w l H steps scale && (s.frame w l H prec).check c
  | .strip s => s.a.le x && y.le s.b && s.accept w l H prec c steps scale

theorem sound {w : KnotBox} {l H prec steps scale r : ℕ} {δ : Span} {x y : Fr}
    {c : TransferCell} {v : ℝ} {R : ℝ → ℝ} {u : Prices} {p : Piece}
    (k : Knots r w.F.val w.E.val w.L.val w.c.val w.lam.val)
    (hl : l ≤ r) (hu : r ≤ H) (hd : δ.Has k.strip.δ) (hv : v ∈ Ico x.val y.val)
    (fee : R v ≤ c.band.fee.val) (prop : ∀ j, u j v = (c.band.shift j).val)
    (ok : p.check w l H prec steps scale δ x y c = true) :
    c.Covers k.clock R k.strip.dh k.strip.m u v ∧ p.tau.Has (k.clock.τ v) := by
  cases p with
  | strip s =>
    simp only [check,Bool.and_eq_true,Fr.vle] at ok
    have h : v ∈ Ico s.a.val s.b.val := ⟨ok.1.1.trans hv.1,hv.2.trans_le ok.1.2⟩
    refine ⟨StripCell.transfer k hl hu h fee prop ok.2,?_⟩
    simp only [StripCell.accept,Bool.and_eq_true] at ok
    exact (StripCell.sound k hl hu h ok.2.1.1.1).tau
  | affine s =>
    simp only [check,Bool.and_eq_true,Fr.vle] at ok
    obtain ⟨⟨⟨⟨ha,hb⟩,hd'⟩,hc⟩,hf⟩ := ok
    have h := AffineCell.enclose prec k hl hu ⟨ha.trans hv.1,hv.2.trans_le hb⟩ (hd.widen hd') hc
    simp only [AffineCell.check,AffineCell.basic,Bool.and_eq_true,Fr.vle] at hc
    have hbf : s.b.val ≤ w.F.val := by tauto
    exact ⟨Frame.transfer h.1 (((hv.2.trans_le hb).trans_le hbf).trans (by linarith [k.half])) fee prop hf,h.2⟩

end Piece

structure Mesh where
  w : KnotBox
  l : ℕ
  H : ℕ
  prec : ℕ
  steps : ℕ
  scale : ℕ
  first : StripCell
  initialFee : Fr
  initialL : Fr
  count : ℕ
  knot : ℕ → Fr
  piece : ℕ → Piece
  cells : ℕ → TransferCell

namespace Mesh
variable (t : Mesh)
def x (i : ℕ) := t.knot (min i t.count)
def delta := (t.first.box t.w t.l t.H).displacement

def check :=
  t.w.check t.l t.H && t.first.a.le t.w.F && !(t.first.b.le t.w.F) &&
  t.first.check t.w t.l t.H t.steps t.scale && t.w.E.le (t.x t.count) &&
  (List.range t.count).all fun i => (t.x i).le (t.x (i+1)) &&
    (t.piece i).check t.w t.l t.H t.prec t.steps t.scale t.delta
      (t.x i) (t.x (i+1)) (t.cells i)

lemma ordered (ok : t.check = true) : Monotone fun i => (t.x i).val := by
  simp only [check,Bool.and_eq_true,List.all_eq_true,List.mem_range,Fr.vle] at ok
  apply monotone_nat_of_le_succ
  intro i
  by_cases hi : i < t.count
  · exact (ok.2 i hi).1
  · simp [x,min_eq_right (by omega : t.count ≤ i),min_eq_right (by omega : t.count ≤ i+1)]

structure Fees (R : ℝ → ℝ) (u : Prices) : Prop where
  fee : ∀ i < t.count, ∀ v ∈ Ico (t.x i).val (t.x (i+1)).val, R v ≤ (t.cells i).band.fee.val
  prop : ∀ i < t.count, ∀ v ∈ Ico (t.x i).val (t.x (i+1)).val,
    ∀ j, u j v = ((t.cells i).band.shift j).val

structure Valid {r : ℕ} (C : Clock r) (R dh m : ℝ → ℝ) (u : Prices) : Prop where
  knots : Monotone fun i => (t.x i).val
  locate : ∀ p ∈ Ioo (0:ℝ) 1, (t.x 0).val ≤ p → p < t.w.E.val → ∃ i < t.count,
    p ∈ Ico (t.x i).val (t.x (i+1)).val ∧ (t.cells i).Covers C R dh m u p ∧
      (t.piece i).tau.Has (C.τ p)
  cover : ∀ i < t.count, ∀ v ∈ Ioo (t.x i).val (t.x (i+1)).val, (t.cells i).Covers C R dh m u v

theorem sound {r : ℕ} {R : ℝ → ℝ} {u : Prices} (hl : t.l ≤ r) (hu : r ≤ t.H)
    (fees : t.Fees R u) (ok : t.check = true) :
    ∃ k : Knots r t.w.F.val t.w.E.val t.w.L.val t.w.c.val t.w.lam.val,
      t.Valid k.clock R k.strip.dh k.strip.m u := by
  have mono := t.ordered ok
  simp only [check,Bool.and_eq_true,Bool.not_eq_true',List.all_eq_true,List.mem_range,Fr.vle] at ok
  obtain ⟨⟨⟨⟨⟨hw,ha⟩,hb⟩,hf⟩,he⟩,rows⟩ := ok
  have k := KnotBox.sound hl hu hw
  have hb' : t.w.F.val < t.first.b.val := by
    by_contra! h
    rw [← Fr.vle] at h
    simp [h] at hb
  have hd : t.delta.Has k.strip.δ := StripCell.initial_bound k hl hu ⟨ha,hb'⟩ hf
  have all (i : ℕ) (hi : i < t.count) (v : ℝ) (hv : v ∈ Ico (t.x i).val (t.x (i+1)).val) :=
    Piece.sound k hl hu hd hv (fees.fee i hi v hv) (fees.prop i hi v hv) (rows i hi).2
  refine ⟨k,mono,?_,fun i hi v hv => (all i hi v ⟨hv.1.le,hv.2⟩).1⟩
  · intro p _ hp hE
    have find (j : ℕ) (hj : p < (t.x j).val) : ∃ i < j, p ∈ Ico (t.x i).val (t.x (i+1)).val := by
      induction j with
      | zero => exact (not_lt.mpr hp hj).elim
      | succ j ih =>
        rcases lt_or_ge p (t.x j).val with h|h
        · obtain ⟨i,hi,hi'⟩ := ih h
          exact ⟨i,by omega,hi'⟩
        · exact ⟨j,by omega,h,hj⟩
    obtain ⟨i,hi,h⟩ := find t.count (hE.trans_le he)
    exact ⟨i,hi,h,all i hi p h⟩

end Mesh
end TwoColours.Cells
