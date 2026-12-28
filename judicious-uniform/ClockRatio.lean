module

public import ClockFrame

@[expose] public section

/-! The curved part has ratio exactly one. Before the join, use
rank monotonicity of the numerator with binary power bounds. -/
open Set Real
namespace TwoColours.Cells
open Reduced

namespace Span
def powers (b : Span) (l H prec : ℕ) : Span :=
  ⟨b.lo.powFloor H prec,b.hi.upperPow l prec⟩

theorem Has.powers {b : Span} {x : ℝ} {l r H : ℕ} (hx : b.Has x) (hb : b.hi.val ≤ 1)
    (hl : l ≤ r) (hu : r ≤ H) (prec : ℕ) : (b.powers l H prec).Has (x^r) := by
  constructor
  · exact (Fr.powFloor_le b.lo H prec).trans ((pow_le_pow_left₀ b.lo.nn hx.1 H).trans
      (pow_le_pow_of_le_one hx.nn (hx.2.trans hb) hu))
  · exact (pow_le_pow_left₀ hx.nn hx.2 r).trans
      ((pow_le_pow_of_le_one b.hi.nn hb hl).trans (Fr.upperPow_ok hb l prec))
end Span

namespace StripCell
variable (s : StripCell) (w : KnotBox) (l H prec : ℕ)

def base := (Span.mk s.a s.b).quad true
def A := if (twice s.b).le (join w) then (s.base.powers l H prec).div s.tau else Span.nat 1
def frame := (s.box w l H).frame (s.A w l H prec)
def accept (c : TransferCell) (steps scale : ℕ) :=
  s.check w l H steps scale && s.base.hi.le (Fr.nat 1) && s.tau.positive &&
    (s.frame w l H prec).check c

variable {s w l H prec} {r steps scale : ℕ} {v : ℝ} {c : TransferCell} {R : ℝ → ℝ} {u : Prices}

theorem enclose (k : Knots r w.F.val w.E.val w.L.val w.c.val w.lam.val)
    (hl : l ≤ r) (hu : r ≤ H) (hv : v ∈ Ico s.a.val s.b.val)
    (ok : s.accept w l H prec c steps scale = true) :
    (s.frame w l H prec).Covers k.clock k.strip.dh k.strip.m v := by
  simp only [accept,Bool.and_eq_true,Fr.vle,Fr.vnat,Nat.cast_one] at ok
  obtain ⟨⟨⟨hc,hb⟩,ht⟩,_⟩ := ok
  have h := sound k hl hu hv hc
  simp only [check,Bool.and_eq_true,Bool.or_eq_true,twice,join,Fr.vle,Fr.vmul,
    Fr.vnat,Nat.cast_ofNat,Nat.cast_one,Fr.vsub,max_eq_right (sub_nonneg.mpr k.join.2.le)] at hc
  have hv1 := (hv.2.trans_le hc.1.1.1.1.2).trans k.hi
  have hv0 := k.f.1.trans_le (hc.1.1.1.1.1.trans hv.1)
  refine h.frame_ok ⟨hv.1,hv.2.le⟩ ?_
  unfold A
  split
  · rename_i ht'
    simp only [twice,join,Fr.vle,Fr.vmul,Fr.vnat,Nat.cast_ofNat,Nat.cast_one,Fr.vsub,
      max_eq_right (sub_nonneg.mpr k.join.2.le)] at ht'
    have arg : (Span.mk s.a s.b).Has v := ⟨hv.1,hv.2.le⟩
    have b : s.base.Has (4*v*(1-v)) := arg.quad hv1.le true
      (by simp only [ite_true]; linarith [hv.2,k.join.1])
    exact (b.powers hb hl hu prec).div h.tau ht
  · rename_i ht'
    simp only [twice,join,Fr.vle,Fr.vmul,Fr.vnat,Nat.cast_ofNat,Nat.cast_one,Fr.vsub,
      max_eq_right (sub_nonneg.mpr k.join.2.le)] at ht'
    have he := hc.1.1.2.resolve_left ht'
    have htau : k.clock.τ v = (4*v*(1-v))^r := by
      change exp (-phi r w.c.val w.lam.val v) = _
      rw [phi,ite_eq_right (by linarith [hv.1]),neg_mul,neg_neg,
        exp_natCast_mul,exp_log (by have := sub_pos.mpr hv1; positivity)]
    rw [ratio,htau,div_self (by have := sub_pos.mpr hv1; positivity)]
    exact Span.one

theorem transfer (k : Knots r w.F.val w.E.val w.L.val w.c.val w.lam.val)
    (hl : l ≤ r) (hu : r ≤ H) (hv : v ∈ Ico s.a.val s.b.val)
    (fee : R v ≤ c.band.fee.val) (prop : ∀ j, u j v = (c.band.shift j).val)
    (ok : s.accept w l H prec c steps scale = true) :
    c.Covers k.clock R k.strip.dh k.strip.m u v := by
  have h := enclose k hl hu hv ok
  simp only [accept,Bool.and_eq_true] at ok
  have hc := ok.1.1.1
  simp only [check,Bool.and_eq_true,Fr.vle] at hc
  exact Frame.transfer h ((hv.2.trans_le hc.1.1.1.1.2).trans k.hi) fee prop ok.2

end StripCell
end TwoColours.Cells
