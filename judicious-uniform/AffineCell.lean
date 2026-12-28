module

public import ClockRatio

@[expose] public section

/-! Transfer enclosures below the first knot. Recover the constant
displacement at F from the first middle cell. The density uses the
power of 1+(1-v)δ/v, avoiding division by a tiny power of v. -/
open Set Real
namespace TwoColours.Cells
open Reduced

theorem StripCell.initial_bound {w : KnotBox} {r l H steps scale : ℕ} {s : StripCell}
    (k : Knots r w.F.val w.E.val w.L.val w.c.val w.lam.val)
    (hl : l ≤ r) (hu : r ≤ H) (h : w.F.val ∈ Ico s.a.val s.b.val)
    (ok : s.check w l H steps scale = true) :
    (s.box w l H).displacement.Has k.strip.δ := by
  have e := (s.sound k hl hu h ok).eta
  have hv : w.F.val ∈ Ico k.strip.F k.strip.E := ⟨le_rfl,k.half.trans k.e.1⟩
  change (s.box w l H).displacement.Has ((k.strip.h w.F.val - w.F.val)/(1-w.F.val)) at e
  rw [Strip.h,ite_eq_right (not_lt.mpr hv.1),ite_eq_left hv.2] at e
  exact e

structure AffineCell where
  a : Fr
  b : Fr
  delta : Span
  logBase : Diff
  tau : Span
  logFactor : Diff
  power : Span

namespace AffineCell
variable (s : AffineCell) (w : KnotBox) (l H prec : ℕ)

def arg : Span := ⟨s.a,s.b⟩
def trials : Span := ⟨Fr.nat (l-1),Fr.nat (H-1)⟩
def q := (Span.nat 1).sub s.arg
def shift := s.q.mul s.delta
def height := s.arg.add s.shift
def factor := (Span.nat 1).add (s.shift.div s.arg)
def speed := (Span.nat 1).sub s.delta
def slope := ((Span.nat 2).mul (Span.pt w.lam)).mul s.arg
def growth := ((Span.nat 1).add (((trials l H).mul s.delta).div s.height)).sub (s.slope w)
def budget :=
  let t := ((Span.nat 1).sub ((Span.nat 2).mul s.arg)).sub (Span.pt w.c)
  (s.logBase.mul ((trials l H).add (Span.nat 1))).neg.add
    (Diff.plus ((Span.pt w.lam).mul t))
def density := (((s.growth w l H).mul s.tau).mul s.power).div (s.arg.mul s.arg)
def frame : Frame :=
  ⟨s.arg,s.height,s.delta,s.speed,s.growth w l H,s.density w l H,
    ((s.arg.quad true).powers l H prec).div s.tau⟩
def basic (steps scale : ℕ) :=
  s.b.le w.F && s.height.positive && s.tau.positive &&
  (s.arg.quad true).hi.le (Fr.nat 1) &&
  s.logBase.logCheck ((Span.nat 1).sub ((Span.pt w.c).mul (Span.pt w.c))) steps scale &&
  (s.budget w l H).neg.expCheck s.tau steps scale

def check (steps scale : ℕ) :=
  s.basic w l H steps scale && s.arg.positive &&
  s.logFactor.logCheck s.factor steps scale &&
  (s.logFactor.mul (trials l H)).expCheck s.power steps scale

variable {s w l H} {r steps scale : ℕ} {v : ℝ}

theorem with_density (k : Knots r w.F.val w.E.val w.L.val w.c.val w.lam.val)
    (hl : l ≤ r) (hu : r ≤ H) (hv : v ∈ Ico s.a.val s.b.val)
    (hd : s.delta.Has k.strip.δ) (hv0 : 0 < v) (ok : s.basic w l H steps scale = true)
    {d : Span} (hdens : d.Has (mu k.clock k.strip.m v)) :
    Frame.Covers {s.frame w l H prec with density := d} k.clock k.strip.dh k.strip.m v ∧
    s.tau.Has (k.clock.τ v) := by
  simp only [basic,Bool.and_eq_true,Fr.vle,Fr.vnat,Nat.cast_one] at ok
  obtain ⟨⟨⟨⟨⟨hb,hh⟩,ht⟩,hq⟩,hlog⟩,hex⟩ := ok
  have arg : s.arg.Has v := ⟨hv.1,hv.2.le⟩
  have hvf := hv.2.trans_le hb
  have hi : v < k.strip.F := hvf
  have hvj := hvf.trans k.f.2
  have hhalf := hvf.trans k.half
  have hv1 : v < 1 := by linarith
  have hq0 := sub_pos.mpr hv1
  have hn : (trials l H).Has (↑(r-1:ℕ):ℝ) := by
    simp only [trials,Span.Has,mem_Icc,Fr.vnat,Nat.cast_le]
    omega
  have hr := k.rank
  have rank : ((trials l H).add (Span.nat 1)).Has (r:ℝ) := by
    simpa [Nat.cast_sub (by omega : 1 ≤ r)] using hn.add Span.one
  have c := Span.point w.c
  have a := Span.point w.lam
  have budget : (s.budget w l H).Has (phi r w.c.val w.lam.val v) := by
    have b := Diff.log (Span.one.sub (c.mul c) (by nlinarith [k.join.1,k.join.2])) hlog
    have z := (b.mul rank).neg.add (Diff.positive (a.mul
      ((Span.one.sub (Span.two.mul arg) (by linarith)).sub c (by linarith))))
    rw [phi,ite_eq_left hvj,sq,neg_mul,mul_comm (r:ℝ)]
    exact z
  have tau : s.tau.Has (k.clock.τ v) := budget.neg.exp hex
  have shift := (Span.one.sub arg hv1.le).mul hd
  have height : s.height.Has (k.clock.h v) := by
    change s.height.Has (k.strip.h v)
    rw [Strip.h,ite_eq_left hi]
    exact arg.add shift
  have growth : (s.growth w l H).Has (k.strip.m v) := by
    have hm := k.strip.growth v ⟨hv0,hv1⟩
    change 0 < k.strip.m v at hm
    have eq : k.strip.m v = 1+(↑(r-1:ℕ):ℝ)*k.strip.δ/k.clock.h v-2*w.lam.val*v := by
      rw [Strip.m,ite_eq_left hi]
      change _ + phiP r w.c.val w.lam.val v = _
      rw [phiP,ite_eq_left hvj,neg_mul,neg_mul,sub_eq_add_neg]
      rfl
    rw [eq] at hm ⊢
    exact (Span.one.add ((hn.mul hd).div height hh)).sub ((Span.two.mul a).mul arg)
      (sub_nonneg.mp hm.le)
  refine ⟨?_,tau⟩
  refine ⟨arg,height,?_,?_,growth,hdens,?_⟩
  · change s.delta.Has ((k.strip.h v-v)/(1-v))
    rw [Strip.h,ite_eq_left hi,add_sub_cancel_left,mul_div_cancel_left₀ _ hq0.ne']
    exact hd
  · rw [Strip.dh,ite_eq_left hi]
    exact Span.one.sub hd k.strip.delta.2.le
  · exact ((arg.quad hv1.le true hhalf.le).powers hq hl hu prec).div tau ht

lemma density_span (k : Knots r w.F.val w.E.val w.L.val w.c.val w.lam.val)
    (hv : v ∈ Ioo (0:ℝ) 1) : ∃ d : Span, d.Has (mu k.clock k.strip.m v) := by
  have hr := k.rank
  have hpos := (k.strip.data.smooth (by omega : 1 ≤ r)).mu_pos hv
  refine ⟨⟨Fr.nat 0,Fr.nat ⌈mu k.clock k.strip.m v⌉₊⟩,?_,?_⟩
  · rw [Fr.vnat,Nat.cast_zero]; exact hpos.le
  · rw [Fr.vnat]; exact Nat.le_ceil _

theorem enclose (k : Knots r w.F.val w.E.val w.L.val w.c.val w.lam.val)
    (hl : l ≤ r) (hu : r ≤ H) (hv : v ∈ Ico s.a.val s.b.val)
    (hd : s.delta.Has k.strip.δ) (ok : s.check w l H steps scale = true) :
    (s.frame w l H prec).Covers k.clock k.strip.dh k.strip.m v ∧
    s.tau.Has (k.clock.τ v) := by
  simp only [check,Bool.and_eq_true] at ok
  obtain ⟨⟨⟨hb,hp⟩,hf⟩,he⟩ := ok
  have arg : s.arg.Has v := ⟨hv.1,hv.2.le⟩
  have hv0 := (Span.positive_ok hp).trans_le arg.1
  have bf := hb
  simp only [basic,Bool.and_eq_true,Fr.vle] at bf
  have hi : v < k.strip.F := hv.2.trans_le bf.1.1.1.1.1
  have hv1 : v < 1 := (show v < w.F.val from hi).trans (k.half.trans (by norm_num))
  have hn : (trials l H).Has (↑(r-1:ℕ):ℝ) := by
    simp only [trials,Span.Has,mem_Icc,Fr.vnat,Nat.cast_le]
    omega
  have hr := k.rank
  have shift := (Span.one.sub arg hv1.le).mul hd
  obtain ⟨d,hd'⟩ := density_span k (show v ∈ Ioo (0:ℝ) 1 from ⟨hv0,hv1⟩)
  obtain ⟨h,tau⟩ := with_density prec k hl hu hv hd hv0 hb hd'
  have growth : (s.growth w l H).Has (k.strip.m v) := h.growth
  refine ⟨⟨h.arg,h.height,h.y,h.speed,h.growth,?_,h.ratio⟩,tau⟩
  · have fac : s.factor.Has (k.clock.h v/v) := by
      change s.factor.Has (k.strip.h v/v)
      rw [Strip.h,ite_eq_left hi,add_div,div_self hv0.ne']
      exact Span.one.add (shift.div arg hp)
    have pow := ((Diff.log fac hf).mul hn).exp he
    rw [mul_comm,exp_natCast_mul,exp_log (div_pos (k.clock.hpos ⟨hv0.le,hv1.le⟩) hv0)] at pow
    have eq : mu k.clock k.strip.m v =
        k.strip.m v*k.clock.τ v*(k.clock.h v/v)^(r-1)/(v*v) := by
      rw [mu,Clock.β,k.clock.scale _ ⟨hv0,hv1⟩,one_div,inv_div,div_pow,
        show v^r = v^(r-1)*v by rw [← pow_succ,Nat.sub_add_cancel (by omega)]]
      field_simp
    rw [eq]
    exact ((growth.mul tau).mul pow).div (arg.mul arg) (Span.square_pos hp)

theorem sound (k : Knots r w.F.val w.E.val w.L.val w.c.val w.lam.val)
    (hl : l ≤ r) (hu : r ≤ H) (hv : v ∈ Ico s.a.val s.b.val)
    (hd : s.delta.Has k.strip.δ) (ok : s.check w l H steps scale = true) :
    (s.frame w l H prec).Covers k.clock k.strip.dh k.strip.m v :=
  (enclose prec k hl hu hv hd ok).1

end AffineCell
end TwoColours.Cells
