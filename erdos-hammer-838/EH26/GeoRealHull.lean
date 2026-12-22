module

public import EH26.GeoStable

/-!
Closed real hull membership via arbitrarily accurate rational convex
combinations of sufficiently late samples. A strict real support functional
rules this out even when its coefficients also vary along the sequence.
-/

@[expose] public section
namespace EH26.Geo.RealPlane
open Erdos838.Geometry Erdos838.Extraction.Plane EH25.Geo.Cutting

def Near (ε : Rat) (p q : Point) :=
  -ε < q.x-p.x ∧ q.x-p.x < ε ∧ -ε < q.y-p.y ∧ q.y-p.y < ε

/-- Is p in the closed convex hull of the other points of xs? At a
stable sample those others are exactly the other labels of xs. -/
def InHull (xs : List Pt) (p : Pt) :=
  ∀ ε : Rat, 0 < ε → Eventually fun n =>
    ∃ q, Hull (Others (xs.map (sample n)) (sample n p)) q ∧ Near ε (sample n p) q

def Extreme (xs : List Pt) := ∀ p ∈ xs, ¬ InHull xs p

structure Direction where
  A : Nat → Rat
  B : Nat → Rat
  ca : Cauchy A
  cb : Cauchy B

def Direction.eval (v : Direction) (p : Pt) (n : Nat) (q : Point) :=
  v.A n * (q.x - (sample n p).x) + v.B n * (q.y - (sample n p).y)

def Exposes (v : Direction) (xs : List Pt) (p : Pt) :=
  ∀ q ∈ xs, q ≠ p → Pos fun n => v.eval p n (sample n q)

theorem small_product {x t M e : Rat} (hm : 0 < M)
    (lower : -M < x) (upper : x < M) (lo : -e < t) (hi : t < e) : x*t < M*e := by
  by_cases pos : 0 ≤ t
  · have a := Rat.mul_le_mul_of_nonneg_right (Rat.le_of_lt upper) pos
    have b := Rat.mul_pos hm (show 0 < e-t by grind)
    grind
  · have a := Rat.mul_le_mul_of_nonneg_right (Rat.le_of_lt lower) (show 0 ≤ -t by grind)
    have b := Rat.mul_pos hm (show 0 < e+t by grind)
    grind

theorem Exposes.outside {v : Direction} {xs : List Pt} {p : Pt}
    (h : Exposes v xs p) : ¬ InHull xs p := by
  obtain ⟨d,hd,all⟩ := uniform xs (fun q n => v.eval p n (sample n q)) (· ≠ p) h
  obtain ⟨M,m,f⟩ := v.ca.bound
  obtain ⟨N,t,g⟩ := v.cb.bound
  have den : 0 < M+N := by grind
  let e := d/(M+N)
  have epos : 0 < e := (Rat.lt_div_iff den).mpr (by grind)
  have eq : e*(M+N) = d := Rat.div_mul_cancel (Rat.ne_of_gt den)
  intro inside
  obtain ⟨n,⟨q,hq,near⟩,u,x,y⟩ := ((inside e epos).and (all.and (f.and g))).some
  have a := small_product m x.1 x.2 near.1 near.2.1
  have b := small_product t y.1 y.2 near.2.2.1 near.2.2.2
  have lt : v.eval p n q < d := by unfold Direction.eval; grind
  let L := fun z => v.eval p n z - v.eval p n q
  have aff : Affine L := by
    intro w i j
    simp only [L,Direction.eval,mix]
    grind
  have step : ∀ z, Others (xs.map (sample n)) (sample n p) z → 0 < L z := by
    rintro z ⟨hz,ne⟩
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hz
    have := u r hr (fun e => ne (congrArg (sample n) e))
    unfold L
    grind
  have bad := positive aff step q hq
  unfold L at bad
  grind

theorem InHull.of_eventual {xs : List Pt} {p : Pt}
    (h : Eventually fun n => Hull (Others (xs.map (sample n)) (sample n p)) (sample n p)) :
    InHull xs p := by
  intro ε he
  refine h.mono fun n hn => ⟨_,hn,?_⟩
  unfold Near
  grind

end EH26.Geo.RealPlane
