module

public import ClockRange
public import Knots

@[expose] public section

/-! Stable clock evaluation on the strip. In particular the density uses
exp Z, avoiding the ratio of two exponentially small powers. -/
open Set Real
namespace TwoColours.Cells

structure StripBox where
  v : Span
  n : Span
  Z : Diff
  phi : Diff
  P : Diff
  M : Span
  tau : Span
  factor : Span
  expZ : Span

namespace StripBox
def q (s : StripBox) := (Span.nat 1).sub s.v
def logFactor (s : StripBox) := (s.Z.add s.phi).center.div s.n
def speed (s : StripBox) :=
  s.factor.mul (((Diff.plus (Span.nat 1)).add ((s.P.add (Diff.plus s.M).neg).div s.n)).clip)
def height (s : StripBox) := s.v.mul s.factor
def displacement (s : StripBox) := ((s.factor.sub (Span.nat 1)).mul s.v).div s.q
def growth (s : StripBox) := (Span.nat 1).add s.M
def density (s : StripBox) := (s.growth.mul s.expZ).div (s.v.mul s.v)

def check (s : StripBox) (steps scale : ℕ) :=
  s.n.positive && s.v.positive && s.q.positive &&
  s.phi.neg.expCheck s.tau steps scale &&
  s.logFactor.expCheck s.factor steps scale &&
  s.Z.expCheck s.expZ steps scale

variable {s : StripBox} {r steps scale : ℕ} {F E L c lam v : ℝ}

structure Input (s : StripBox) (r : ℕ) (F E L c lam v : ℝ) : Prop where
  inside : v ∈ Ico F E
  arg : s.v.Has v
  trials : s.n.Has (↑(r-1:ℕ):ℝ)
  log : s.Z.Has (logStrip r E L v)
  budget : s.phi.Has (TwoColours.phi r c lam v)
  deriv : s.P.Has (phiP r c lam v)
  slope : s.M.Has (branch r E L v)

structure Covers (s : StripBox) (k : Knots r F E L c lam) (v : ℝ) : Prop where
  tau : s.tau.Has (k.clock.τ v)
  height : s.height.Has (k.clock.h v)
  eta : s.displacement.Has (TwoColours.eta k.clock v)
  speed : s.speed.Has (k.strip.dh v)
  growth : s.growth.Has (k.strip.m v)
  density : s.density.Has (mu k.clock k.strip.m v)

theorem sound (k : Knots r F E L c lam) (i : s.Input r F E L c lam v)
    (ok : s.check steps scale = true) : s.Covers k v := by
  simp only [check,Bool.and_eq_true] at ok
  obtain ⟨⟨⟨⟨⟨hn,hv⟩,hq⟩,hτ⟩,hf⟩,hz⟩ := ok
  have hv0 := (Span.positive_ok hv).trans_le i.arg.1
  have hv1 := i.inside.2.trans k.hi
  have hi : v ∈ Ico k.strip.F k.strip.E := i.inside
  let n := (↑(r-1:ℕ):ℝ)
  let t := (logStrip r E L v+TwoColours.phi r c lam v)/n
  have hn0 : 0 < n := (Span.positive_ok hn).trans_le i.trials.1
  have hlog : s.logFactor.Has t := (i.log.add i.budget).center.div i.trials hn
  have hfac := hlog.exp hf
  have he : k.clock.h v = v*exp t := by
    change k.strip.h v = _
    rw [Strip.h,ite_eq_right (not_lt.mpr hi.1),ite_eq_left hi.2]
    rfl
  have hg : k.strip.m v = 1+branch r E L v := by
    rw [Strip.m,ite_eq_right (not_lt.mpr hi.1),ite_eq_left hi.2]
    rfl
  have hτ' : k.clock.τ v = exp (-TwoColours.phi r c lam v) := rfl
  have hb : k.clock.β v = exp (logStrip r E L v)/v := by
    have hp : (exp t)^(r-1) = exp (logStrip r E L v+TwoColours.phi r c lam v) := by
      rw [← exp_natCast_mul]
      exact congrArg exp (mul_div_cancel₀ _ hn0.ne')
    rw [Clock.β,k.clock.scale _ ⟨hv0,hv1⟩]
    rw [he,mul_pow,hp,hτ',one_div,inv_div,exp_add,exp_neg,
      show v^r = v^(r-1)*v by rw [← pow_succ,Nat.sub_add_cancel (by have := k.rank; omega)]]
    field_simp
  have hm := Span.one.add i.slope
  refine ⟨i.budget.neg.exp hτ,?_,?_,?_,hg.symm ▸ hm,?_⟩
  · rw [he]; exact i.arg.mul hfac
  · have hpos : 0 ≤ t := div_nonneg (k.strip.high v i.inside) hn0.le
    rw [TwoColours.eta,he,show v*exp t-v = (exp t-1)*v by ring]
    exact ((hfac.sub Span.one (one_le_exp_iff.mpr hpos)).mul i.arg).div
      (Span.one.sub i.arg hv1.le) hq
  · have hfast : branch r E L v - phiP r c lam v < n := k.strip.fast v i.inside
    have hp : 0 ≤ 1+(phiP r c lam v + -branch r E L v)/n := by
      have : -1 ≤ (phiP r c lam v + -branch r E L v)/n := (le_div_iff₀ hn0).mpr (by linarith)
      linarith
    have hd := ((Diff.positive Span.one).add
      ((i.deriv.add (Diff.positive i.slope).neg).div i.trials hn)).clip hp
    rw [Strip.dh,ite_eq_right (not_lt.mpr hi.1),ite_eq_left hi.2]
    change s.speed.Has (k.clock.h v/v*(1+(phiP r c lam v-branch r E L v)/n))
    rw [he,mul_div_cancel_left₀ _ hv0.ne',sub_eq_add_neg]
    exact hfac.mul hd
  · rw [mu,hg,hb,show (1+branch r E L v)*(exp (logStrip r E L v)/v)/v =
        (1+branch r E L v)*exp (logStrip r E L v)/(v*v) by ring]
    exact (hm.mul (i.log.exp hz)).div (i.arg.mul i.arg) (Span.square_pos hv)

end StripBox
end TwoColours.Cells
