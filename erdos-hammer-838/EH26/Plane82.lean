module

public import EH26.ProductGame

/-! Rational estimates for small boxes. A point is confined to
a box around a rational centre. Two such boxes whose centres are far apart
in comparison with their size have all secant slopes close to the slope
of the centres. -/

@[expose] public section
namespace EH26.Flat82
open EH26.Geo.Words.Game EH26.Geo.RealPlane
open Erdos838.Geometry Erdos838.Extraction.Plane

def Box (C : Point) (h : Rat) (p : Point) : Prop :=
  C.x-h ≤ p.x ∧ p.x ≤ C.x+h ∧ C.y-h ≤ p.y ∧ p.y ≤ C.y+h

def Within (C : Point) (h : Rat) (a : Pt) : Prop :=
  Eventually fun n => Box C h (sample n a)

theorem Box.widen {C : Point} {h k : Rat} {p : Point} (b : Box C h p) (le : h ≤ k) : Box C k p := by
  unfold Box at *; grind

/-- Moving the centre inside a box enlarges the box. -/
theorem Box.recentre {C D : Point} {h k : Rat} {p : Point} (b : Box D h p) (e : Box C k D) :
    Box C (h+k) p := by
  unfold Box at *; grind

theorem within_embed {C : Point} {h : Rat} {p : Point} (b : Box C h p) : Within C h (embed p) :=
  ⟨0,fun _ _ => b⟩

/-- A closed triangle containing the box of radius h around C. -/
def tri (C : Point) (h : Rat) : Triangle :=
  ⟨embed ⟨C.x-4*h,C.y-2*h⟩,embed ⟨C.x+4*h,C.y-2*h⟩,embed ⟨C.x,C.y+6*h⟩⟩

private theorem hull_box {C : Point} {h : Rat} {V : Region} (v : ∀ p, V p → Box C h p) :
    ∀ p, Hull V p → Box C h p := by
  intro p hp
  induction hp with
  | vertex a => exact v _ a
  | @join a b t _ _ lo hi ia ib =>
    have s : 0 ≤ 1-t := by grind
    have t' := Rat.le_of_lt lo
    unfold Box at *
    simp only [mix]
    have a1 := Rat.mul_le_mul_of_nonneg_left ia.1 s
    have a2 := Rat.mul_le_mul_of_nonneg_left ia.2.1 s
    have a3 := Rat.mul_le_mul_of_nonneg_left ia.2.2.1 s
    have a4 := Rat.mul_le_mul_of_nonneg_left ia.2.2.2 s
    have b1 := Rat.mul_le_mul_of_nonneg_left ib.1 t'
    have b2 := Rat.mul_le_mul_of_nonneg_left ib.2.1 t'
    have b3 := Rat.mul_le_mul_of_nonneg_left ib.2.2.1 t'
    have b4 := Rat.mul_le_mul_of_nonneg_left ib.2.2.2 t'
    refine ⟨?_,?_,?_,?_⟩ <;> grind

theorem tri_within {C : Point} {h : Rat} (pos : 0 < h) {a : Pt} (e : (tri C h).contains a) :
    Within C (7*h) a := by
  refine (e h pos).mono ?_
  rintro n ⟨q,hq,near⟩
  have b : Box C (6*h) q := by
    apply hull_box _ q hq
    rintro p (rfl|rfl|rfl) <;> simp only [tri,sample,embed,Box] <;> grind
  unfold Near at near
  unfold Box at *
  grind

theorem tri_contains {C : Point} {h : Rat} (pos : 0 < h) {p : Point} (b : Box C h p) :
    (tri C h).contains (embed p) := by
  intro ε he
  refine ⟨0,fun n _ => ⟨p,?_,by simp only [Near,sample,embed]; grind⟩⟩
  unfold Box at b
  have h8 : 0 < 8*h := by grind
  let t := (p.y-C.y+2*h)/(8*h)
  have et : t*(8*h) = p.y-C.y+2*h := Rat.div_mul_cancel (Rat.ne_of_gt h8)
  have lt : 0 < t := (Rat.lt_div_iff h8).mpr (by grind)
  have ht : t ≤ 3/8 := by
    apply Rat.not_lt.mp
    intro gt
    have r := Rat.mul_lt_mul_of_pos_right gt h8
    rw [et,show (3/8:Rat)*(8*h) = 3*h by
      rw [← Rat.mul_assoc,show (3/8:Rat)*8 = 3 by decide +kernel]] at r
    grind
  have hs : 0 < 1-t := by grind
  let d := (p.x-C.x)/(1-t)
  have ed : d*(1-t) = p.x-C.x := Rat.div_mul_cancel (Rat.ne_of_gt hs)
  have dlo : -(2*h) < d := (Rat.lt_div_iff hs).mpr (by
    have := Rat.mul_le_mul_of_nonneg_left ht (Rat.le_of_lt pos)
    grind)
  have dhi : d < 2*h := (Rat.div_lt_iff hs).mpr (by
    have := Rat.mul_le_mul_of_nonneg_left ht (Rat.le_of_lt pos)
    grind)
  let u := (d+4*h)/(8*h)
  have eu : u*(8*h) = d+4*h := Rat.div_mul_cancel (Rat.ne_of_gt h8)
  have ulo : 0 < u := (Rat.lt_div_iff h8).mpr (by grind)
  have uhi : u < 1 := (Rat.div_lt_iff h8).mpr (by grind)
  have base := Hull.join (V:=fun x => x = sample n (tri C h).a ∨ x = sample n (tri C h).b ∨
      x = sample n (tri C h).d) (.vertex (.inl rfl)) (.vertex (.inr (.inl rfl))) ulo uhi
  have all := Hull.join base (.vertex (.inr (.inr rfl))) lt (by grind)
  have eq : mix t (mix u (sample n (tri C h).a) (sample n (tri C h).b)) (sample n (tri C h).d) = p := by
    cases p
    simp only [mix,sample,tri,embed,Point.mk.injEq] at *
    constructor <;> grind
  exact eq ▸ all

/-- The secant from u to v runs rightwards by at least w, and its slope
is within e of m. -/
structure Edge (m e w : Rat) (u v : Point) : Prop where
  wide : w ≤ v.x-u.x
  lo : (m-e)*(v.x-u.x) ≤ v.y-u.y
  hi : v.y-u.y ≤ (m+e)*(v.x-u.x)

theorem slope_mul {p q : Point} (lt : p.x < q.x) : slope p q*(q.x-p.x) = q.y-p.y :=
  Rat.div_mul_cancel (by grind)

/-- Boxes of radius h whose centres are at horizontal distance at least
2w have secants within e of the slope of the centres. -/
theorem Edge.of_box {U V u v : Point} {h w e L : Rat} (hw : 0 < w) (hh : 0 ≤ h) (hL : 0 ≤ L)
    (far : 2*w ≤ V.x-U.x) (lo : -L ≤ slope U V) (hi : slope U V ≤ L)
    (thin : 2*h ≤ w) (small : 2*h*(1+L) ≤ e*w) (a : Box U h u) (b : Box V h v) :
    Edge (slope U V) e w u v := by
  have lt : U.x < V.x := by grind
  have c := slope_mul lt
  generalize slope U V = m at *
  unfold Box at a b
  have wide : w ≤ v.x-u.x := by grind
  have he : 0 ≤ e := by
    apply Rat.not_lt.mp
    intro neg
    have := Rat.mul_pos (show 0 < -e by grind) hw
    have := Rat.mul_nonneg (show 0 ≤ 2*h by grind) (show 0 ≤ 1+L by grind)
    grind
  have grow := Rat.mul_le_mul_of_nonneg_left wide he
  -- the error in x is at most 2h, and so m times it is at most 2hL
  obtain ⟨d,ed⟩ : ∃ d, (v.x-u.x)-(V.x-U.x) = d := ⟨_,rfl⟩
  have p1 := Rat.mul_nonneg (show 0 ≤ L-m by grind) (show 0 ≤ 2*h+d by grind)
  have p2 := Rat.mul_nonneg (show 0 ≤ L+m by grind) (show 0 ≤ 2*h-d by grind)
  have p3 := Rat.mul_nonneg (show 0 ≤ L-m by grind) (show 0 ≤ 2*h-d by grind)
  have p4 := Rat.mul_nonneg (show 0 ≤ L+m by grind) (show 0 ≤ 2*h+d by grind)
  have q1 : m*d ≤ 2*h*L := by grind
  have q2 : -(2*h*L) ≤ m*d := by grind
  have q3 : m*(v.x-u.x) = m*d+(V.y-U.y) := by rw [← c,← ed]; grind
  have q4 : 2*h+2*h*L ≤ e*(v.x-u.x) := by grind
  refine ⟨wide,?_,?_⟩
  · rw [show (m-e)*(v.x-u.x) = m*(v.x-u.x)-e*(v.x-u.x) by grind,q3]; grind
  · rw [Rat.add_mul,q3]; grind

theorem Edge.slope_lo {m e w : Rat} {u v : Point} (hw : 0 < w) (h : Edge m e w u v) :
    m-e ≤ slope u v := by
  have := h.wide
  have pos : 0 < v.x-u.x := by grind
  apply Rat.not_lt.mp
  intro lt
  have := (Rat.div_lt_iff pos).mp lt
  have := h.lo
  grind

theorem Edge.slope_hi {m e w : Rat} {u v : Point} (hw : 0 < w) (h : Edge m e w u v) :
    slope u v ≤ m+e := by
  have := h.wide
  have pos : 0 < v.x-u.x := by grind
  apply Rat.not_lt.mp
  intro lt
  have := (Rat.lt_div_iff pos).mp lt
  have := h.hi
  grind

/-- Two consecutive secants with separated ideal slopes turn by a fixed amount. -/
theorem Edge.turn {m n e w : Rat} {a b c : Point} (hw : 0 < w) (he : m+2*e < n)
    (p : Edge m e w a b) (q : Edge n e w b c) : (n-m-2*e)*(w*w) ≤ det a b c := by
  have pa := p.wide
  have qa := q.wide
  have x : 0 ≤ b.x-a.x := by grind
  have y : 0 ≤ c.x-b.x := by grind
  have u := Rat.mul_le_mul_of_nonneg_left q.lo x
  have v := Rat.mul_le_mul_of_nonneg_right p.hi y
  have r1 := Rat.mul_le_mul_of_nonneg_right pa y
  have r2 := Rat.mul_le_mul_of_nonneg_left qa (Rat.le_of_lt hw)
  have r3 := Rat.mul_le_mul_of_nonneg_left (Rat.le_trans r2 r1) (show 0 ≤ n-m-2*e by grind)
  unfold det
  grind

theorem Edge.bend {m n e w : Rat} {a b c : Point} (hw : 0 < w) (he : n+2*e < m)
    (p : Edge m e w a b) (q : Edge n e w b c) : (m-n-2*e)*(w*w) ≤ -det a b c := by
  have pa := p.wide
  have qa := q.wide
  have x : 0 ≤ b.x-a.x := by grind
  have y : 0 ≤ c.x-b.x := by grind
  have u := Rat.mul_le_mul_of_nonneg_left q.hi x
  have v := Rat.mul_le_mul_of_nonneg_right p.lo y
  have r1 := Rat.mul_le_mul_of_nonneg_right pa y
  have r2 := Rat.mul_le_mul_of_nonneg_left qa (Rat.le_of_lt hw)
  have r3 := Rat.mul_le_mul_of_nonneg_left (Rat.le_trans r2 r1) (show 0 ≤ m-n-2*e by grind)
  unfold det
  grind

/-! The same statements for Cauchy points. -/
def Far (m e w : Rat) (a b : Pt) : Prop := Eventually fun n => Edge m e w (sample n a) (sample n b)

theorem Far.of_box {U V : Point} {a b : Pt} {h w e L : Rat} (hw : 0 < w) (hh : 0 ≤ h) (hL : 0 ≤ L)
    (far : 2*w ≤ V.x-U.x) (lo : -L ≤ slope U V) (hi : slope U V ≤ L)
    (thin : 2*h ≤ w) (small : 2*h*(1+L) ≤ e*w) (p : Within U h a) (q : Within V h b) :
    Far (slope U V) e w a b :=
  (p.and q).mono fun _ r => Edge.of_box hw hh hL far lo hi thin small r.1 r.2

variable {m n e w w' : Rat} {a b c : Pt}

theorem Far.left (hw : 0 < w) (h : Far m e w a b) : Left a b :=
  ⟨w,hw,h.mono fun _ r => r.wide⟩

theorem Far.weaken (le : w' ≤ w) (h : Far m e w a b) : Far m e w' a b :=
  h.mono fun _ r => ⟨Rat.le_trans le r.wide,r.lo,r.hi⟩

theorem Far.cup (hw : 0 < w) (he : m+2*e < n) (p : Far m e w a b) (q : Far n e w b c) :
    Sign .cup a b c :=
  ⟨(n-m-2*e)*(w*w),Rat.mul_pos (by grind) (Rat.mul_pos hw hw),
    (p.and q).mono fun _ r => r.1.turn hw he r.2⟩

theorem Far.cap (hw : 0 < w) (he : n+2*e < m) (p : Far m e w a b) (q : Far n e w b c) :
    Sign .cap a b c :=
  ⟨(m-n-2*e)*(w*w),Rat.mul_pos (by grind) (Rat.mul_pos hw hw),
    (p.and q).mono fun _ r => r.1.bend hw he r.2⟩

/-- A constant slope interval. -/
def bandOf (lo hi : Rat) (h : lo < hi) : Interval where
  atN _ := ⟨lo,hi⟩
  left := Cauchy.const _
  right := Cauchy.const _
  openGap := (pos_const _).mpr (by dsimp; grind)

theorem Far.inside {lo hi : Rat} {lt : lo < hi} (hw : 0 < w) (p : Far m e w a b)
    (below : lo+e < m) (above : m+e < hi) : (bandOf lo hi lt).inside a b := by
  constructor
  · exact ⟨m-e-lo,by grind,p.mono fun _ r => by have := r.slope_lo hw; simp only [bandOf]; grind⟩
  · exact ⟨hi-m-e,by grind,p.mono fun _ r => by have := r.slope_hi hw; simp only [bandOf]; grind⟩

end EH26.Flat82
