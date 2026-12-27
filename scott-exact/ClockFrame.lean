module

public import StripCell
public import BlockTransfer

@[expose] public section

/-! Common interface of affine and curved clock cells with the transfer scan. -/
open Set Real
namespace TwoColours.Cells
open Reduced

structure Frame where
  v : Span
  height : Span
  y : Span
  speed : Span
  growth : Span
  density : Span
  A : Span

namespace Frame
variable (f : Frame)
def q := (Span.nat 1).sub f.v
def den := (f.height.mul f.q).mul f.growth
def scale := (f.A.mul f.v).div f.den
def late (price : Fr) := (f.A.div f.height).mul ((Span.pt price).mul f.y)

def check (c : TransferCell) :=
  let b := c.band.box
  let q' : Span := ⟨b.qlo,b.qhi⟩
  q'.positive && f.height.positive && f.den.positive && f.q.inside q' &&
  f.y.inside ⟨b.lo,b.hi⟩ && b.hi.le (Fr.nat 1) &&
  f.speed.inside ⟨b.slo,b.shi⟩ && f.scale.inside ⟨b.blo,b.bhi⟩ &&
  (f.late c.band.fee).hi.le b.late && f.density.inside ⟨c.dlo,c.dhi⟩ &&
  f.height.inside ⟨c.hmin,c.hmax⟩

structure Covers {r : ℕ} (C : Clock r) (dh m : ℝ → ℝ) (v : ℝ) : Prop where
  arg : f.v.Has v
  height : f.height.Has (C.h v)
  y : f.y.Has (eta C v)
  speed : f.speed.Has (dh v)
  growth : f.growth.Has (m v)
  density : f.density.Has (mu C m v)
  ratio : f.A.Has (TwoColours.ratio C v)

variable {f} {r : ℕ} {C : Clock r} {R dh m : ℝ → ℝ} {v : ℝ} {c : TransferCell} {u : Prices}

theorem transfer (h : f.Covers C dh m v) (hv : v < 1)
    (fee : R v ≤ c.band.fee.val) (prop : ∀ j, u j v = (c.band.shift j).val)
    (ok : f.check c = true) : c.Covers C R dh m u v := by
  simp only [check,Bool.and_eq_true,Fr.vle,Fr.vnat,Nat.cast_one] at ok
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hp,hh⟩,hd⟩,hq⟩,hy⟩,ht⟩,hs⟩,hb⟩,hf⟩,hm⟩,he⟩ := ok
  have q := Span.one.sub h.arg hv.le
  refine ⟨⟨⟨Span.positive_ok hp,q.widen hq,h.y.widen hy,ht,h.speed.widen hs,?_,?_⟩,
    fee,fun j => (prop j).le⟩,h.density.widen hm,h.height.widen he,fun j _ => prop j⟩
  · rw [scaleB,pow_one]
    exact ((h.ratio.mul h.arg).div ((h.height.mul q).mul h.growth) hd).widen hb
  · have a := h.ratio.div h.height hh
    exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right fee h.y.nn) a.nn).trans
      ((a.mul ((Span.point _).mul h.y)).2.trans hf)
end Frame

namespace StripBox
def frame (s : StripBox) (A : Span) : Frame :=
  ⟨s.v,s.height,s.displacement,s.speed,s.growth,s.density,A⟩

theorem Covers.frame_ok {r : ℕ} {F E L c lam v : ℝ} {k : Knots r F E L c lam}
    {s : StripBox} {A : Span} (h : s.Covers k v) (hv : s.v.Has v)
    (ha : A.Has (ratio k.clock v)) :
    (s.frame A).Covers k.clock k.strip.dh k.strip.m v :=
  ⟨hv,h.height,h.eta,h.speed,h.growth,h.density,ha⟩

end StripBox
end TwoColours.Cells
