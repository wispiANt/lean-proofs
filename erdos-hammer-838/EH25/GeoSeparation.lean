module

public import Erdos838.Extraction

/-!
Prefix separation and generic endpoints in the rational plane of Extraction.
-/

@[expose] public section
namespace EH25.Geo.Separation
open Erdos838.Geometry
open Erdos838.Extraction.Plane

variable {X : Type}

def Interval (P : Rat → Prop) :=
  ∀ a b c, a ≤ b → b ≤ c → P a → P c → P b

/-- Finite one-dimensional Helly, also valid for open intervals.
Intersect the two subfamilies and use the median of three witnesses. -/
theorem helly (xs : List X) (P : X → Rat → Prop) (iv : ∀ x, Interval (P x))
    (pair : ∀ x ∈ xs, ∀ y ∈ xs, ∃ t, P x t ∧ P y t) :
    ∃ t, ∀ x ∈ xs, P x t := by
  induction xs with
  | nil => exact ⟨0,by simp⟩
  | cons x xs ih =>
    obtain ⟨a,ha⟩ := ih (fun y hy z hz => pair y (by simp [hy]) z (by simp [hz]))
    have sub (ys : List X) (inside : ∀ y ∈ ys, y ∈ xs) :
        ∃ t, P x t ∧ ∀ y ∈ ys, P y t := by
      induction ys with
      | nil =>
        obtain ⟨t,px,_⟩ := pair x (by simp) x (by simp)
        exact ⟨t,px,by simp⟩
      | cons y ys ih =>
        obtain ⟨b,bx,hb⟩ := ih fun z hz => inside z (by simp [hz])
        have ay := ha y (inside y (by simp))
        obtain ⟨c,cx,cy⟩ := pair x (by simp) y (by simp [inside y (by simp)])
        have hy : ∀ z ∈ ys, P z a := fun z hz => ha z (inside z (by simp [hz]))
        rcases (Rat.le_total : a ≤ b ∨ b ≤ a) with ab | ba
        · by_cases h : c ≤ a
          · exact ⟨a,iv x c a b h ab cx bx,by grind⟩
          by_cases k : b ≤ c
          · have by' := iv y a b c ab k ay cy
            exact ⟨b,bx,by grind⟩
          refine ⟨c,cx,?_⟩
          intro z hz
          rcases List.mem_cons.mp hz with rfl | h'
          · exact cy
          · exact iv z a c b (by grind) (by grind) (hy z h') (hb z h')
        · by_cases h : c ≤ b
          · have by' := iv y c b a h ba cy ay
            exact ⟨b,bx,by grind⟩
          by_cases k : a ≤ c
          · exact ⟨a,iv x b a c ba k bx cx,by grind⟩
          refine ⟨c,cx,?_⟩
          intro z hz
          rcases List.mem_cons.mp hz with rfl | h'
          · exact cy
          · exact iv z b c a (by grind) (by grind) (hb z h') (hy z h')
    obtain ⟨t,tx,rest⟩ := sub xs (fun _ h => h)
    exact ⟨t,by grind⟩

/-- A finite strict gap, disallowing any finite set of levels.
Either end of the gap may be unbounded. -/
theorem gap (L U bad : List Rat) (ord : ∀ l ∈ L, ∀ u ∈ U, l < u) :
    ∃ t, (∀ l ∈ L, l < t) ∧ (∀ u ∈ U, t < u) ∧ t ∉ bad := by
  induction bad generalizing L with
  | nil =>
    let P := fun p : Bool × Rat => fun t => if p.1 then p.2 < t else t < p.2
    let xs := (L.map (Prod.mk true)) ++ (U.map (Prod.mk false))
    have iv (p : Bool × Rat) : Interval (P p) := by
      intro a b c ab bc
      unfold P
      split <;> grind
    have pair : ∀ x ∈ xs, ∀ y ∈ xs, ∃ t, P x t ∧ P y t := by
      intro x hx y hy
      simp only [xs,List.mem_append,List.mem_map] at hx hy
      rcases hx with ⟨l,hl,rfl⟩|⟨u,hu,rfl⟩ <;> rcases hy with ⟨k,hk,rfl⟩|⟨v,hv,rfl⟩
      · exact ⟨(if l < k then k else l) + 1,by simp [P]; grind⟩
      · have := ord l hl v hv
        have eq := Rat.div_mul_cancel (a:=l+v) (show (2:Rat) ≠ 0 by decide)
        exact ⟨(l+v)/2,by simp [P]; grind⟩
      · have := ord k hk u hu
        have eq := Rat.div_mul_cancel (a:=k+u) (show (2:Rat) ≠ 0 by decide)
        exact ⟨(k+u)/2,by simp [P]; grind⟩
      · exact ⟨(if u < v then u else v) - 1,by simp [P]; grind⟩
    obtain ⟨t,h⟩ := helly xs P iv pair
    exact ⟨t,fun l hl => h (true,l) (by simp [xs,hl]),
      fun u hu => h (false,u) (by simp [xs,hu]),by simp⟩
  | cons b bad ih =>
    obtain ⟨t,l,u,k⟩ := ih L ord
    by_cases e : t = b
    · obtain ⟨v,j,h,n⟩ := ih (t::L) (by grind)
      have tv := j t (by simp)
      have ne : v ≠ b := by grind
      exact ⟨v,fun w hw => j w (by simp [hw]),h,by simp [ne,n]⟩
    · exact ⟨t,by grind⟩

def value (p : Point) (t : Rat) := p.y + t*p.x

theorem interpolate (p q : Point) : Interval (fun t => value q t < value p t) := by
  intro a b c ab bc ha hc
  unfold value at *
  rcases (Rat.le_total : p.x ≤ q.x ∨ q.x ≤ p.x) with l | r
  · have := Rat.mul_nonneg (show 0 ≤ c-b by grind) (show 0 ≤ q.x-p.x by grind)
    grind
  · have := Rat.mul_nonneg (show 0 ≤ b-a by grind) (show 0 ≤ p.x-q.x by grind)
    grind

/-- Opposite signs at the two endpoints of a linear comparison force a
zero, between any pair of witnesses with these signs. -/
theorem between (d e t x y : Rat) (zero : d+t*e = 0)
    (left : 0 < d+x*e) (right : d+y*e < 0) :
    (x ≤ t ∧ t ≤ y) ∨ (y ≤ t ∧ t ≤ x) := by
  rcases (Rat.le_total : 0 ≤ e ∨ e ≤ 0) with l|r
  · right
    by_cases a : t < y
    · have := Rat.mul_le_mul_of_nonneg_right (Rat.le_of_lt a) l
      grind
    by_cases b : x < t
    · have := Rat.mul_le_mul_of_nonneg_right (Rat.le_of_lt b) l
      grind
    grind
  · left
    by_cases a : t < x
    · have := Rat.mul_le_mul_of_nonneg_right (Rat.le_of_lt a) (show 0 ≤ -e by grind)
      grind
    by_cases b : y < t
    · have := Rat.mul_le_mul_of_nonneg_right (Rat.le_of_lt b) (show 0 ≤ -e by grind)
      grind
    grind

theorem middle (p q : Point) (x t y : Rat) (lo : value q x < value p x)
    (hi : value q y < value p y)
    (bt : (x ≤ t ∧ t ≤ y) ∨ (y ≤ t ∧ t ≤ x)) : value q t < value p t := by
  rcases bt with ⟨a,b⟩|⟨a,b⟩
  · exact interpolate p q _ _ _ a b lo hi
  · exact interpolate p q _ _ _ a b hi lo

/-- For two cross-prefix comparisons, the third and fourth comparisons
supply the strict inequalities needed at the common comparison time. -/
theorem two (i j k l : Point) (a b c d : Rat)
    (ia : value j a < value i a) (ib : value j b < value i b)
    (kc : value l c < value k c) (kd : value l d < value k d)
    (la : value l a < value i a) (ld : value l d < value i d)
    (jb : value j b < value k b) (jc : value j c < value k c) :
    ∃ t, value j t < value i t ∧ value l t < value k t := by
  by_cases wa : value l a < value k a
  · exact ⟨a,ia,wa⟩
  by_cases wb : value l b < value k b
  · exact ⟨b,ib,wb⟩
  by_cases wc : value j c < value i c
  · exact ⟨c,wc,kc⟩
  by_cases wd : value j d < value i d
  · exact ⟨d,wd,kd⟩
  let u := i.y-j.y-(k.y-l.y)
  let v := i.x-j.x-(k.x-l.x)
  have diff (t : Rat) : u+t*v = (value i t-value j t) - (value k t-value l t) := by
    unfold value u v; grind
  have pa : 0 < u+a*v := by rw [diff]; grind
  have pb : 0 < u+b*v := by rw [diff]; grind
  have nc : u+c*v < 0 := by rw [diff]; grind
  have nd : u+d*v < 0 := by rw [diff]; grind
  have nv : v ≠ 0 := by intro h; rw [h,Rat.mul_zero] at pa nc;grind
  let t := -u/v
  have zero : u+t*v = 0 := by unfold t; rw [Rat.div_mul_cancel nv]; grind
  have p := middle i l a t d la ld (between u v t a d zero pa nd)
  have q := middle k j b t c jb jc (between u v t b c zero pb nc)
  rw [diff] at zero
  exact ⟨t,by grind⟩

/-- Each pair across the prefix is compared in the right direction
at both individual cut times. There is one line separating the whole
prefix, including either possible empty side. -/
theorem prefix_line (left right : List X) (point : X → Point) (cut : X → Rat)
    (ok : ∀ i ∈ left, ∀ j ∈ right,
      value (point j) (cut i) < value (point i) (cut i) ∧
      value (point j) (cut j) < value (point i) (cut j)) :
    ∃ t h, (∀ i ∈ left, h < value (point i) t) ∧ (∀ j ∈ right, value (point j) t < h) := by
  let pairs := left.flatMap fun i => right.map (Prod.mk i)
  let P := fun p : X × X => fun t => value (point p.2) t < value (point p.1) t
  have cross : ∀ x ∈ pairs, ∀ y ∈ pairs, ∃ t, P x t ∧ P y t := by
    intro x hx y hy
    obtain ⟨i,hi,jj⟩ := List.mem_flatMap.mp hx
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp jj
    obtain ⟨k,hk,ll⟩ := List.mem_flatMap.mp hy
    obtain ⟨l,hl,rfl⟩ := List.mem_map.mp ll
    exact two _ _ _ _ _ _ _ _ (ok i hi j hj).1 (ok i hi j hj).2
      (ok k hk l hl).1 (ok k hk l hl).2 (ok i hi l hl).1 (ok i hi l hl).2
      (ok k hk j hj).2 (ok k hk j hj).1
  obtain ⟨t,h⟩ := helly pairs P (fun p => interpolate (point p.1) (point p.2)) cross
  let f := fun x => value (point x) t
  have all : ∀ l ∈ right.map f, ∀ u ∈ left.map f, l < u := by
    intro l hl u hu
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hl
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hu
    exact h (i,j) (List.mem_flatMap.mpr ⟨i,hi,List.mem_map.mpr ⟨j,hj,rfl⟩⟩)
  obtain ⟨z,lo,hi,_⟩ := gap _ _ [] all
  exact ⟨t,z,fun i hx => hi _ (List.mem_map.mpr ⟨i,hx,rfl⟩),
    fun j hx => lo _ (List.mem_map.mpr ⟨j,hx,rfl⟩)⟩

end EH25.Geo.Separation
