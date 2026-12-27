module

public import ClockExp

@[expose] public section

/-! Nonnegative intervals and signed differences for clock enclosures.
Subtraction clips at zero and requires a sign proof at the point of use. -/
open Set Real
namespace TwoColours.Cells
open Reduced

structure Span where
  lo : Fr
  hi : Fr

namespace Span
def Has (s : Span) (x : ℝ) := x ∈ Icc s.lo.val s.hi.val
def pt (x : Fr) : Span := ⟨x,x⟩
def nat (n : ℕ) := pt (Fr.nat n)
def add (a b : Span) : Span := ⟨a.lo.add b.lo,a.hi.add b.hi⟩
def sub (a b : Span) : Span := ⟨a.lo.sub b.hi,a.hi.sub b.lo⟩
def mul (a b : Span) : Span := ⟨a.lo.mul b.lo,a.hi.mul b.hi⟩
def div (a b : Span) : Span := ⟨a.lo.div b.hi,a.hi.div b.lo⟩
def meet (a b : Span) : Span := ⟨a.lo.hi b.lo,a.hi.lo b.hi⟩
def positive (a : Span) := !(a.lo.le (Fr.nat 0))
def inside (a b : Span) := b.lo.le a.lo && a.hi.le b.hi

variable {a b : Span} {x y : ℝ}

lemma point (x : Fr) : (pt x).Has x.val := ⟨le_rfl,le_rfl⟩
lemma num (n : ℕ) : (nat n).Has n := by simpa [nat] using point (Fr.nat n)
lemma one : (nat 1).Has 1 := by simpa using num 1
lemma two : (nat 2).Has 2 := by simpa using num 2
lemma zero : (nat 0).Has 0 := by simpa using num 0
lemma Has.nn (h : a.Has x) : 0 ≤ x := a.lo.nn.trans h.1

lemma positive_ok (h : a.positive = true) : 0 < a.lo.val := by
  rw [← not_le]
  intro he
  have hz : a.lo.le (Fr.nat 0) = true := by simpa using he
  simp [positive,hz] at h

lemma Has.widen (hx : a.Has x) (h : a.inside b = true) : b.Has x := by
  simp only [inside,Bool.and_eq_true,Fr.vle] at h
  exact ⟨h.1.trans hx.1,hx.2.trans h.2⟩

lemma Has.add (hx : a.Has x) (hy : b.Has y) : (a.add b).Has (x+y) := by
  simp only [Has,Span.add,Fr.vadd]
  exact ⟨add_le_add hx.1 hy.1,add_le_add hx.2 hy.2⟩

lemma Has.sub (hx : a.Has x) (hy : b.Has y) (hs : y ≤ x) : (a.sub b).Has (x-y) := by
  simp only [Has,Span.sub,Fr.vsub]
  exact ⟨max_le (sub_nonneg.mpr hs) (sub_le_sub hx.1 hy.2),
    le_max_of_le_right (sub_le_sub hx.2 hy.1)⟩

lemma Has.mul (hx : a.Has x) (hy : b.Has y) : (a.mul b).Has (x*y) := by
  simp only [Has,Span.mul,Fr.vmul]
  exact ⟨mul_le_mul hx.1 hy.1 b.lo.nn hx.nn,mul_le_mul hx.2 hy.2 hy.nn a.hi.nn⟩

lemma Has.div (hx : a.Has x) (hy : b.Has y) (hb : b.positive = true) :
    (a.div b).Has (x/y) := by
  simp only [Has,Span.div,Fr.vdiv]
  have hp := positive_ok hb
  exact ⟨div_le_div₀ hx.nn hx.1 (hp.trans_le hy.1) hy.2,div_le_div₀ a.hi.nn hx.2 hp hy.1⟩

lemma Has.meet (hx : a.Has x) (hy : b.Has x) : (a.meet b).Has x := by
  simp only [Has,Span.meet,Fr.vhi,Fr.vlo]
  exact ⟨max_le hx.1 hy.1,le_min hx.2 hy.2⟩

lemma square_pos (ha : a.positive = true) : (a.mul a).positive = true := by
  have h := mul_pos (positive_ok ha) (positive_ok ha)
  unfold positive
  cases e : (a.mul a).lo.le (Fr.nat 0) with
  | false => rfl
  | true =>
    rw [Fr.vle] at e
    simp [Span.mul] at e
    exact (not_le.mpr h e).elim

end Span

structure Diff where
  p : Span
  n : Span

namespace Diff
def Has (s : Diff) (x : ℝ) := ∃ u v : ℝ, s.p.Has u ∧ s.n.Has v ∧ x = u-v
def plus (x : Span) : Diff := ⟨x,Span.nat 0⟩
def add (a b : Diff) : Diff := ⟨a.p.add b.p,a.n.add b.n⟩
def neg (a : Diff) : Diff := ⟨a.n,a.p⟩
def mul (a : Diff) (b : Span) : Diff := ⟨a.p.mul b,a.n.mul b⟩
def div (a : Diff) (b : Span) : Diff := ⟨a.p.div b,a.n.div b⟩
def center (a : Diff) : Diff := ⟨a.p.sub a.n,a.n.sub a.p⟩
def clip (a : Diff) := a.p.sub a.n
def expCheck (a : Diff) (b : Span) (steps scale : ℕ) :=
  Fr.expCheck steps scale a.p.lo a.n.hi a.p.hi a.n.lo b.lo b.hi
def logCheck (a : Diff) (b : Span) (steps scale : ℕ) :=
  Fr.logCheck steps scale b.lo b.hi a.p.lo a.n.hi a.p.hi a.n.lo &&
    a.p.lo.le a.p.hi && a.n.lo.le a.n.hi

variable {a b : Diff} {s : Span} {x y : ℝ} {steps scale : ℕ}

lemma positive (hx : s.Has x) : (plus s).Has x := ⟨x,0,hx,Span.zero,by ring⟩
lemma Has.add (hx : a.Has x) (hy : b.Has y) : (a.add b).Has (x+y) := by
  obtain ⟨_,_,hp,hn,rfl⟩ := hx
  obtain ⟨_,_,hp',hn',rfl⟩ := hy
  exact ⟨_,_,hp.add hp',hn.add hn',by ring⟩
lemma Has.neg (hx : a.Has x) : a.neg.Has (-x) := by
  obtain ⟨_,_,hp,hn,rfl⟩ := hx
  exact ⟨_,_,hn,hp,by ring⟩
lemma Has.mul (hx : a.Has x) (hy : s.Has y) : (a.mul s).Has (x*y) := by
  obtain ⟨_,_,hp,hn,rfl⟩ := hx
  exact ⟨_,_,hp.mul hy,hn.mul hy,by ring⟩
lemma Has.div (hx : a.Has x) (hy : s.Has y) (hs : s.positive = true) :
    (a.div s).Has (x/y) := by
  obtain ⟨_,_,hp,hn,rfl⟩ := hx
  exact ⟨_,_,hp.div hy hs,hn.div hy hs,by ring⟩
lemma Has.center (hx : a.Has x) : a.center.Has x := by
  obtain ⟨u,v,hp,hn,rfl⟩ := hx
  have bound {b c : Span} {s t : ℝ} (hs : b.Has s) (ht : c.Has t) :
      (b.sub c).Has (max 0 (s-t)) := by
    simp only [Span.Has,Span.sub,Fr.vsub]
    exact ⟨max_le_max le_rfl (sub_le_sub hs.1 ht.2),max_le_max le_rfl (sub_le_sub hs.2 ht.1)⟩
  exact ⟨_,_,bound hp hn,bound hn hp,by cases le_total u v <;> grind⟩
lemma Has.clip (hx : a.Has x) (h : 0 ≤ x) : a.clip.Has x := by
  obtain ⟨_,_,hp,hn,rfl⟩ := hx
  exact hp.sub hn (sub_nonneg.mp h)
lemma Has.exp (hx : a.Has x) (ok : a.expCheck s steps scale = true) : s.Has (Real.exp x) := by
  obtain ⟨_,_,hp,hn,rfl⟩ := hx
  exact Fr.expCheck_ok ⟨sub_le_sub hp.1 hn.2,sub_le_sub hp.2 hn.1⟩ ok

lemma log (h : s.Has x) (ok : a.logCheck s steps scale = true) : a.Has (Real.log x) := by
  simp only [logCheck,Bool.and_eq_true,Fr.vle] at ok
  have hz := Fr.logCheck_ok h ok.1.1
  let y := max a.n.lo.val (a.p.lo.val-Real.log x)
  have ha := ok.1.2
  have hb := ok.2
  have hl := hz.1
  have hu := hz.2
  refine ⟨Real.log x+y,y,⟨?_,?_⟩,⟨le_max_left _ _,?_⟩,by ring⟩
  · linarith [show a.p.lo.val-Real.log x ≤ y from le_max_right _ _]
  · rw [← le_sub_iff_add_le']
    exact max_le (by linarith) (by linarith)
  · exact max_le hb (by linarith)

end Diff
end TwoColours.Cells
