module

public import MeshProgram
public import FrameRows

@[expose] public section

/-! The leftmost row is reserved for the open interval before the mesh.
Every other row is indexed by the unique half-open cell containing v. -/
open Set
namespace TwoColours.Cells
open Reduced

namespace Frame

/-- No density bound is required on the initial interval. -/
def firstCheck (f : Frame) (b : Band) :=
  let x := b.box
  let q' : Span := ⟨x.qlo,x.qhi⟩
  q'.positive && f.height.positive && f.den.positive && f.q.inside q' &&
  f.y.inside ⟨x.lo,x.hi⟩ && x.hi.le (Fr.nat 1) &&
  f.speed.inside ⟨x.slo,x.shi⟩ && f.scale.inside ⟨x.blo,x.bhi⟩ &&
  (f.late b.fee).hi.le x.late

lemma first {r : ℕ} {C : Clock r} {R dh m : ℝ → ℝ} {u : Prices} {v : ℝ} {f : Frame}
    {b : Band} (h : f.Covers C dh m v) (hv : v < 1) (fee : R v ≤ b.fee.val)
    (zero : ∀ j, u j v = 0) (ok : f.firstCheck b = true) :
    b.Covers C R dh m u v := by
  simp only [firstCheck,Bool.and_eq_true,Fr.vle,Fr.vnat,Nat.cast_one] at ok
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨hp,hh⟩,hd⟩,hq⟩,hy⟩,ht⟩,hs⟩,hb⟩,hf⟩ := ok
  have q := Span.one.sub h.arg hv.le
  refine ⟨⟨Span.positive_ok hp,q.widen hq,h.y.widen hy,ht,h.speed.widen hs,?_,?_⟩,
    fee,fun j => (zero j).le.trans (Fr.nn _)⟩
  · rw [scaleB,pow_one]
    exact ((h.ratio.mul h.arg).div ((h.height.mul q).mul h.growth) hd).widen hb
  · have a := h.ratio.div h.height hh
    exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right fee h.y.nn) a.nn).trans
      ((a.mul ((Span.point _).mul h.y)).2.trans hf)
end Frame

namespace Piece

def frame (w : KnotBox) (l H prec : ℕ) : Piece → Frame
  | .affine s => s.frame w l H prec
  | .strip s => s.frame w l H prec

lemma enclose {w : KnotBox} {l H prec steps scale r : ℕ} {δ : Span} {x y : Fr}
    {c : TransferCell} {v : ℝ} {p : Piece}
    (k : Knots r w.F.val w.E.val w.L.val w.c.val w.lam.val)
    (hl : l ≤ r) (hu : r ≤ H) (hd : δ.Has k.strip.δ) (hv : v ∈ Ico x.val y.val)
    (ok : p.check w l H prec steps scale δ x y c = true) :
    (p.frame w l H prec).Covers k.clock k.strip.dh k.strip.m v := by
  cases p with
  | strip s =>
    simp only [check,Bool.and_eq_true,Fr.vle] at ok
    exact StripCell.enclose k hl hu ⟨ok.1.1.trans hv.1,hv.2.trans_le ok.1.2⟩ ok.2
  | affine s =>
    simp only [check,Bool.and_eq_true,Fr.vle] at ok
    obtain ⟨⟨⟨⟨ha,hb⟩,hd'⟩,hc⟩,_⟩ := ok
    exact AffineCell.sound prec k hl hu ⟨ha.trans hv.1,hv.2.trans_le hb⟩ (hd.widen hd') hc

end Piece

namespace Mesh

variable (t : Mesh)

def rowsOK (a : Program t.count) (f : Frame) :=
  f.firstCheck (a.bands 0) && t.initialFee.le (a.bands 0).fee &&
  f.supports (a.many 0) && t.initialFee.le (a.many 0).price &&
  (List.finRange t.count).all fun i =>
    ((t.piece i).frame t.w t.l t.H t.prec).supports (a.many i.succ) &&
    (t.cells i).band.fee.le (a.many i.succ).price

open Classical in
noncomputable def index (v : ℝ) : Fin (t.count+1) :=
  if h : ∃ i, t.hit v i then (Fin.mk h.choose h.choose_spec.1).succ else 0

variable {t} {a : Program t.count} {f : Frame} {r : ℕ} {v : ℝ}

lemma miss (ok : t.check = true) (hv : v < (t.x 0).val) : ¬∃ i, t.hit v i := by
  rintro ⟨i,_,hi,_⟩
  exact (not_le.mpr hv) ((t.ordered ok (Nat.zero_le i)).trans hi)

lemma initialPrice (ok : t.check = true) (hv : v < (t.x 0).val) :
    t.R v ≤ t.initialFee.val := by
  unfold R price
  split
  · rw [value,dite_eq_right (miss ok hv)]
  · exact Fr.nn _

lemma firstBand (k : Knots r t.w.F.val t.w.E.val t.w.L.val t.w.c.val t.w.lam.val)
    (ok : t.check = true) (rows : t.rowsOK a f = true)
    (initial : ∀ v ∈ Ioo 0 (t.x 0).val, ∃ d : Span,
      Frame.Covers {f with density := d} k.clock k.strip.dh k.strip.m v)
    (v : ℝ) (hv : v ∈ Ioo 0 (t.x 0).val) (hv1 : v < 1) :
    (a.bands 0).Covers k.clock t.R k.strip.dh k.strip.m t.shifts v := by
  simp only [rowsOK,Bool.and_eq_true,Fr.vle] at rows
  obtain ⟨_,h⟩ := initial v hv
  refine Frame.first h hv1 ((initialPrice ok hv.2).trans rows.1.1.1.2) ?_ rows.1.1.1.1
  intro j
  rw [shifts,value,dite_eq_right (miss ok hv.2)]

end Mesh
end TwoColours.Cells
