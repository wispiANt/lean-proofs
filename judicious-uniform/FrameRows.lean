module

public import ClockFrame

@[expose] public section

/-! Reuse the transfer enclosures for the other two scans. The multiple
intersection scale cancels v before taking interval bounds. -/
open Set
namespace TwoColours.Cells
open Reduced

namespace Frame
variable (f : Frame)

def denom := (Span.nat 3).mul ((Span.nat 1).sub f.y)
def second := f.height.mul f.den
def bound :=
  let x := f.v.hi.hi (f.height.hi.div f.denom.lo)
  (f.A.hi.mul x).div f.second.lo

def supports (a : Entry) :=
  let q' : Span := ⟨a.qlo,a.qhi⟩
  q'.positive && f.q.inside q' && f.y.hi.le a.y && f.speed.hi.le a.speed &&
  f.denom.positive && f.height.positive && f.second.positive &&
  f.bound.le a.b && f.A.hi.le a.A && (f.y.div f.height).hi.le a.t

variable {f} {a : Entry} {r : ℕ} {C : Clock r} {dh m R : ℝ → ℝ} {v : ℝ}

theorem many (h : f.Covers C dh m v) (hv : v ∈ Ioo (0:ℝ) 1)
    (fee : R v ≤ a.price.val) (hy : eta C v ≤ 1)
    (ok : f.supports a = true) : a.row.Covers C R dh m v := by
  simp only [supports,Bool.and_eq_true,Fr.vle] at ok
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨hp,hq⟩,hcap⟩,hs⟩,hd⟩,hh⟩,he⟩,hb⟩,ha⟩,ht⟩ := ok
  have q := Span.one.sub h.arg hv.2.le
  refine ⟨Span.positive_ok hp,(q.widen hq).1,(q.widen hq).2,fee,h.y.2.trans hcap,
    h.speed.2.trans hs,?_,h.ratio.2.trans ha,(h.y.div h.height hh).2.trans ht⟩
  have h0 := hv.1
  have eq : v * factor C v = max v (C.h v/(3*(1-eta C v))) := by
    rw [factor,mul_max_of_nonneg _ _ h0.le,mul_one]
    congr 1
    rw [show 3*v*(1-eta C v) = 3*(1-eta C v)*v by ring]
    field_simp
  have three : (Span.nat 3).Has 3 := by simpa using Span.num 3
  have d : f.denom.Has (3*(1-eta C v)) := three.mul (Span.one.sub h.y hy)
  have e : f.second.Has (C.h v^2*(1-v)*m v) := by
    rw [show C.h v^2*(1-v)*m v = C.h v*(C.h v*(1-v)*m v) by ring]
    exact h.height.mul ((h.height.mul q).mul h.growth)
  rw [scaleB,← mul_div_right_comm,mul_assoc _ v _,eq]
  refine le_trans ?_ hb
  have up := (h.height.div d hd).2
  simp only [Span.div,Fr.vdiv] at up
  simp only [bound,Fr.vdiv,Fr.vmul,Fr.vhi]
  exact div_le_div₀ (mul_nonneg f.A.hi.nn (le_max_of_le_left f.v.hi.nn)) (mul_le_mul h.ratio.2
    (max_le_max h.arg.2 up) (le_max_of_le_left h0.le) (Fr.nn _))
    (Span.positive_ok he) e.1
end Frame

namespace TransferCell
variable {r L H prec : ℕ} {C : Clock r} {R dh m : ℝ → ℝ} {u : Prices}
    {c : TransferCell} {w : Zero.Row}

theorem zero (hL : 1 ≤ L) (hl : L ≤ r-1) (hu : r-1 ≤ H)
    (pos : 0 < w.a) (ord : w.a ≤ w.b) (top : w.b < 1) (nn : 0 ≤ w.T)
    (lo : w.d ≤ c.dlo.val) (hi : c.dhi.val ≤ w.D)
    (hm : (c.band.box.diag L H 0 prec).val ≤ w.M)
    (ht : w.T ≤ (c.band.box.tZero H prec).val)
    (h : ∀ v ∈ Ioo w.a w.b, c.Covers C R dh m u v) :
    Zero.Covers C dh m w := by
  refine ⟨pos,ord,top,nn,?_⟩
  intro v hv
  have e := h v hv
  exact ⟨⟨lo.trans e.density.1,e.density.2.trans hi⟩,
    (Box.diag_ok e.band.cell hL hl hu (by omega : 0 < r-1) prec).trans hm,
    ht.trans (Box.tZero_ok e.band.cell hu prec)⟩
end TransferCell
end TwoColours.Cells
