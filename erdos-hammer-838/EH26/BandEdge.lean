module

public import EH26.BandGrid

@[expose] public section
namespace EH26.Band
open Erdos838.Geometry Geo

theorem slope_symm (u v : Point) : slope u v = slope v u := by
  unfold slope
  by_cases h : v.x-u.x = 0
  · rw [h,show u.x-v.x = 0 by grind]
    simp [Rat.div_def]
  have e : (v.y-u.y)/(v.x-u.x)*(u.x-v.x) = u.y-v.y := by
    have := Rat.div_mul_cancel (a:=v.y-u.y) h
    grind
  rw [← e, Rat.mul_div_cancel (show u.x-v.x ≠ 0 by grind)]

namespace Grid
variable (G : Grid)

def index (v : Point) (t : Rat) := G.p.level v t / G.stride
def edge (u v : Point) := min (G.index u (-slope u v)) (G.index v (-slope u v))

theorem symm (u v : Point) : G.edge u v = G.edge v u := by
  rw [edge,edge,slope_symm u v,Nat.min_comm]

theorem inside (v : Point) (t : Rat) : G.index v t < G.q :=
  Nat.lt_succ_of_le (Nat.div_le_div_right (Nat.le_of_lt (G.p.bound v t)))

theorem bounds {v : Point} {t : Rat} {i : Nat} (h : G.index v t = i) :
    G.time i ≤ G.p.level v t ∧ G.p.level v t < G.time (i+1) := by
  have a := Nat.div_mul_le_self (G.p.level v t) G.stride
  have b := (Nat.div_lt_iff_lt_mul G.positive).mp (show G.index v t < i+1 by omega)
  have z : G.p.level v t < G.p.top := G.p.bound v t
  rw [← h] at b ⊢
  unfold time index
  unfold index at b
  omega

theorem monotone (u : Point) {s t : Rat} (le : s ≤ t) : G.index u s ≤ G.index u t :=
  Nat.div_le_div_right (G.p.mono u s t le)

structure Placed (ys : List Point) (gap : Point → Point → Nat) : Prop where
  same : G.Same ys
  apart : ∀ u ∈ ys, ∀ v ∈ ys, u.x < v.x → G.w ≤ gap u v
  cross : ∀ u ∈ ys, ∀ v ∈ ys, u.x < v.x →
    G.p.X u (-slope u v) + gap u v ≤ G.p.X v (-slope u v) ∧
    G.p.Y v (-slope u v) + gap u v ≤ G.p.Y u (-slope u v)

namespace Placed
variable {G : Grid} {ys : List Point} {gap : Point → Point → Nat} (P : G.Placed ys gap)
include P

theorem sync {u v : Point} (hu : u ∈ ys) (hv : v ∈ ys) (lt : u.x < v.x) :
    G.index u (-slope u v) = G.index v (-slope u v) := by
  let t := -slope u v
  have cmp {a b : Point} (ha : a ∈ ys) (hb : b ∈ ys)
      (h : G.index a t < G.index b t) :
      G.p.X a t < G.p.X b t + G.w ∧ G.p.Y a t < G.p.Y b t + G.w := by
    let r := G.index a t + 1
    have l : G.p.level a t ≤ G.time r := Nat.le_of_lt (G.bounds (v:=a) (t:=t) rfl).2
    have z : G.time r ≤ G.p.level b t := Nat.le_trans
      (Nat.min_le_left _ _) ((Nat.le_div_iff_mul_le G.positive).mp h)
    obtain ⟨la,ua⟩ := G.p.left a _ t l
    obtain ⟨lb,ub⟩ := G.p.right b _ t z
    have e := P.same a ha b hb r (G.inside a t)
    have p := G.fits a r
    have q := G.fits b r
    omega
  have g := P.apart u hu v hv lt
  have c := P.cross u hu v hv lt
  change G.index u t = G.index v t
  change G.p.X u t + gap u v ≤ G.p.X v t ∧ G.p.Y v t + gap u v ≤ G.p.Y u t at c
  rcases Nat.lt_trichotomy (G.index u t) (G.index v t) with h|h|h
  · have := cmp hu hv h; omega
  · exact h
  · have := cmp hv hu h; omega

theorem incident {u v : Point} (hu : u ∈ ys) (hv : v ∈ ys) (ne : u.x ≠ v.x) :
    G.edge u v = G.index u (-slope u v) := by
  rw [edge]
  by_cases h : u.x < v.x
  · rw [P.sync hu hv h,Nat.min_self]
  rw [slope_symm,P.sync hv hu (by grind),Nat.min_self]

theorem slopes (u : Point) (hu : u ∈ ys) (v : Point) (hv : v ∈ ys) (z : Point) (hz : z ∈ ys)
    (a : u.x ≠ v.x) (b : u.x ≠ z.x) (lt : G.edge u v < G.edge u z) :
    slope u z < slope u v := by
  rw [P.incident hu hv a,P.incident hu hz b] at lt
  apply Classical.byContradiction
  intro no
  have := G.monotone u (s:=-slope u z) (t:=-slope u v) (by grind)
  omega

end Placed
end Grid
end EH26.Band
