module

public import EH25.GeoHull

/-!
The last-turn test generates the all-triples cup and cap families.
Use reversed lists to put the last point at the head.
-/

@[expose] public section
namespace EH26.Alt
open Erdos838.Geometry
open EH25.Geo.Cutting

def Decreasing (xs : List Point) := xs.Pairwise (fun p q => q.x < p.x)

def val : Dir → Point → Point → Rat
  | .cup, u,v => slope u v
  | .cap, u,v => -slope u v

theorem turn (d : Dir) (u v w : Point) :
    Turns d (slope u v) (slope v w) ↔ val d u v < val d v w := by
  cases d <;> simp only [Turns,val] <;> grind

theorem between {d : Dir} {a b c : Point} (ab : a.x < b.x) (bc : b.x < c.x)
    (h : val d a b < val d b c) :
    val d a b < val d a c ∧ val d a c < val d b c := by
  have slope_eq (u v : Point) (e : u.x < v.x) :
      slope u v * (v.x-u.x) = v.y-u.y :=
    Rat.div_mul_cancel (show v.x-u.x ≠ 0 by grind)
  have span : val d a c * (c.x-a.x) =
      val d a b * (b.x-a.x) + val d b c * (c.x-b.x) := by
    have x := slope_eq a b ab
    have y := slope_eq b c bc
    have z := slope_eq a c (by grind)
    cases d <;> simp only [val] <;> grind
  have l : 0 < b.x-a.x := by grind
  have r : 0 < c.x-b.x := by grind
  have w : 0 < c.x-a.x := by grind
  have u := (Rat.mul_lt_mul_right l).mpr h
  have v := (Rat.mul_lt_mul_right r).mpr h
  constructor <;> rw [← Rat.mul_lt_mul_right w] <;> grind

theorem Decreasing.nd {xs : List Point} (h : Decreasing xs) : xs.Nodup := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    obtain ⟨a,b⟩ := List.pairwise_cons.mp h
    exact List.nodup_cons.mpr ⟨fun m => Rat.lt_irrefl (a x m),ih b⟩

theorem Decreasing.before {v : Point} {xs : List Point} (h : Decreasing (v::xs)) :
    ∀ u ∈ xs, u.x < v.x := (List.pairwise_cons.mp h).1

theorem Decreasing.tail {v : Point} {xs : List Point} (h : Decreasing (v::xs)) :
    Decreasing xs := (List.pairwise_cons.mp h).2

theorem Decreasing.sub {xs ys : List Point} (h : Decreasing xs) (s : ys.Sublist xs) :
    Decreasing ys := List.Pairwise.sublist s h

theorem prepend_sub {v : Point} {xs ys : List Point} (h : Decreasing xs)
    (s : ys.Sublist xs) (m : v ∈ xs) (l : ∀ u ∈ ys, u.x < v.x) :
    (v::ys).Sublist xs := by
  induction s with
  | slnil => contradiction
  | cons a s ih =>
    rcases List.mem_cons.mp m with rfl | mv
    · exact .cons_cons _ s
    exact .cons _ (ih h.tail mv l)
  | cons_cons a s ih =>
    have lt := l a (by simp)
    rcases List.mem_cons.mp m with rfl|mv
    · exact False.elim (Rat.lt_irrefl lt)
    have opp := h.before _ mv
    grind

/-- The adjacent turn at u suffices for every triple involving v. -/
theorem extend_hom {d : Dir} {u v : Point} {xs : List Point}
    (ord : Decreasing (v::u::xs)) (h : Homogeneous (u::xs) d)
    (step : ∀ t ts, xs = t :: ts → val d t u < val d u v) :
    Homogeneous (v::u::xs) d := by
  have uv := ord.before u (by simp)
  have all : ∀ p ∈ xs, val d p u < val d u v := by
    intro p hp
    cases xs with
    | nil => contradiction
    | cons t ts =>
      have tu := ord.tail.before t (by simp)
      have tv := step t ts rfl
      rcases List.mem_cons.mp hp with rfl|m
      · exact tv
      have pt := ord.tail.tail.before p m
      have k := (turn d p t u).mp (h p (by simp [m]) t (by simp) u (by simp) pt tu)
      have := (between pt tu k).2
      grind
  intro x hx y hy z hz xy yz
  have back : ∀ r ∈ v::u::xs, r.x ≤ v.x := by
    intro r hr
    rcases List.mem_cons.mp hr with rfl | e
    · exact Rat.le_refl
    exact Rat.le_of_lt (ord.before _ e)
  have zv := back _ hz
  have hx' : x ∈ u::xs := (List.mem_cons.mp hx).resolve_left (by intro e;rw [e] at xy;grind)
  have hy' : y ∈ u::xs := (List.mem_cons.mp hy).resolve_left (by intro e;rw [e] at yz;grind)
  rcases List.mem_cons.mp hz with rfl|e
  · apply (turn _ _ _ _).mpr
    rcases List.mem_cons.mp hy' with rfl | ym
    · exact all x ((List.mem_cons.mp hx').resolve_left (by intro e;rw [e] at xy;grind))
    have yu := ord.tail.before _ ym
    have b := (between yu uv (all y ym)).1
    have r := (turn _ _ _ _).mp (h x hx' y hy' u (by simp) xy yu)
    grind
  · exact h _ hx' _ hy' _ e xy yz

end EH26.Alt
