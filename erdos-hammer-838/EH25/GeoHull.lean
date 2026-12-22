module

public import EH25.GeoContact

/-!
No separate hull-vertex bound is needed. Remove redundant generators.
On each vertical through a remaining generator, the hull of the others
lies strictly above it or strictly below it (or is empty). This divides
the generators into a cup and a cap.
-/

@[expose] public section
namespace EH25.Geo.Cutting
open Erdos838.Geometry
open Erdos838.Extraction.Plane
open Erdos838.Core

theorem flatten_hull {U V : Region} (sub : ∀ p, U p → Hull V p)
    {x : Point} (h : Hull U x) : Hull V x := by
  induction h with
  | vertex h => exact sub _ h
  | join _ _ a b ih ij => exact .join ih ij a b

def Others (xs : List Point) (p : Point) : Region := fun x => x ∈ xs ∧ x ≠ p

def Minimal (xs : List Point) := ∀ p ∈ xs, ¬Hull (Others xs p) p

theorem reduce (xs : List Point) :
    ∃ vs, vs.Sublist xs ∧ Minimal vs ∧ ∀ x ∈ xs, Hull (fun p => p ∈ vs) x := by
  classical
  generalize size : xs.length = n
  induction n using Nat.strongRecOn generalizing xs with
  | ind n ih =>
    by_cases h : Minimal xs
    · exact ⟨xs,.refl _,h,fun _ hx => .vertex hx⟩
    unfold Minimal at h
    obtain ⟨x,hx,r⟩ : ∃ x ∈ xs, Hull (Others xs x) x := by
      apply Classical.byContradiction
      exact fun no => h fun x hx bad => no ⟨x,hx,bad⟩
    let ys := xs.filter (fun y => decide (y ≠ x))
    have sub : ys.Sublist xs := List.filter_sublist
    have lt : ys.length < n := by
      have le := sub.length_le
      have neq : ys.length ≠ xs.length := by
        intro eq
        have e : ys = xs := sub.eq_of_length eq
        have m : x ∈ ys := by rw [e];exact hx
        simp [ys] at m
      omega
    obtain ⟨vs,u,v,all⟩ := ih ys.length lt ys rfl
    refine ⟨vs,u.trans sub,v,?_⟩
    have lifts : ∀ y, Others xs x y → Hull (fun p => p ∈ vs) y :=
      fun y hy => all y (List.mem_filter.mpr ⟨hy.1,decide_eq_true hy.2⟩)
    intro y hy
    by_cases e : y = x
    · subst y;exact flatten_hull lifts r
    · exact lifts y ⟨hy,e⟩

def Above (xs : List Point) (p : Point) :=
  ∃ v, Hull (Others xs p) v ∧ v.x = p.x ∧ p.y < v.y

private theorem point_eq {a b : Point} (hx : a.x = b.x) (hy : a.y = b.y) : a = b := by
  cases a;cases b;congr

theorem vertical {xs : List Point} {p v : Point} (h : Minimal xs) (hp : p ∈ xs)
    (hv : Hull (Others xs p) v) (x : v.x = p.x) :
    (Above xs p → p.y < v.y) ∧ (¬Above xs p → v.y < p.y) := by
  have ne : v.y ≠ p.y := by
    intro e
    have eq := point_eq x e
    exact h p hp (eq ▸ hv)
  constructor
  · rintro ⟨u,hu,ux,uy⟩
    apply Classical.byContradiction
    intro no
    have lo : v.y < p.y := by grind
    let t := (p.y-v.y)/(u.y-v.y)
    have d : 0 < u.y-v.y := by grind
    have a : 0 < t := (Rat.lt_div_iff d).mpr (by grind)
    have b : t < 1 := (Rat.div_lt_iff d).mpr (by grind)
    have eq : mix t v u = p := by
      apply point_eq
      · simp only [mix,x,ux];grind
      · have : t*(u.y-v.y) = p.y-v.y := Rat.div_mul_cancel (Rat.ne_of_gt d)
        simp only [mix];grind
    have w := Hull.join hv hu a b
    rw [eq] at w
    exact h p hp w
  · intro no
    have n : ¬p.y < v.y := fun e => no ⟨v,hv,x,e⟩
    grind

theorem bridge {xs : List Point} {a p b : Point}
    (ha : a ∈ xs) (hb : b ∈ xs) (l : a.x < p.x) (r : p.x < b.x) :
    ∃ v, Hull (Others xs p) v ∧ v.x = p.x ∧
      det a p b = (b.x-a.x)*(v.y-p.y) := by
  let t := (p.x-a.x)/(b.x-a.x)
  have pos : 0 < b.x-a.x := by grind
  have lo : 0 < t := (Rat.lt_div_iff pos).mpr (by grind)
  have hi : t < 1 := (Rat.div_lt_iff pos).mpr (by grind)
  have eq : t*(b.x-a.x) = p.x-a.x := Rat.div_mul_cancel (Rat.ne_of_gt pos)
  refine ⟨mix t a b,.join (.vertex ⟨ha,by grind⟩) (.vertex ⟨hb,by grind⟩) lo hi,?_,?_⟩
  · simp only [mix];grind
  · have e := congrArg (fun z : Rat => z*(b.y-a.y)) eq
    simp only [det,mix];grind

def Homogeneous (xs : List Point) (d : Dir) :=
  ∀ a ∈ xs, ∀ p ∈ xs, ∀ b ∈ xs, a.x < p.x → p.x < b.x →
    Turns d (slope a p) (slope p b)

def Budget (xs : List Point) (d : Dir) (m : Nat) :=
  ∀ ys : List Point, ys.Sublist xs → Homogeneous ys d → ys.length ≤ m

theorem generators {xs : List Point} {u v : Nat} (cups : Budget xs .cup u)
    (caps : Budget xs .cap v) : Generators xs (u+v) := by
  classical
  intro ys sub
  obtain ⟨vs,sv,h,all⟩ := reduce ys
  let test := fun p => decide (Above vs p)
  have us := sv.trans sub
  have cup : (vs.filter test).length ≤ u := by
    apply cups _ (List.filter_sublist.trans us)
    intro a ha p hp b hb l r
    obtain ⟨z,hz,x,eq⟩ := bridge (List.mem_filter.mp ha).1 (List.mem_filter.mp hb).1 l r
    have f := (vertical h (List.mem_filter.mp hp).1 hz x).1
      (of_decide_eq_true (List.mem_filter.mp hp).2)
    apply (turn_iff l r .cup).mpr
    rw [signed,eq]
    exact Rat.mul_pos (by grind) (by grind)
  have cap : (vs.filter fun p => !test p).length ≤ v := by
    apply caps _ (List.filter_sublist.trans us)
    intro a ha p hp b hb l r
    obtain ⟨z,hz,x,eq⟩ := bridge (List.mem_filter.mp ha).1 (List.mem_filter.mp hb).1 l r
    have f := (vertical h (List.mem_filter.mp hp).1 hz x).2
      (by simpa [test] using (List.mem_filter.mp hp).2)
    apply (turn_iff l r .cap).mpr
    rw [signed,eq]
    have := Rat.mul_pos (show 0 < b.x-a.x by grind) (show 0 < p.y-z.y by grind)
    grind
  refine ⟨vs,?_,fun v hv => sv.subset hv,all⟩
  have eq : (vs.filter test).length + (vs.filter fun p => !test p).length = vs.length := by
    have e := split_mass vs (fun _ => 1) test
    rw [total_const,total_const,total_const,Rat.mul_one,Rat.mul_one,Rat.mul_one] at e
    exact Nat.le_antisymm
      (Rat.natCast_le_natCast.mp (by rw [Rat.natCast_add,e];exact Rat.le_refl))
      (Rat.natCast_le_natCast.mp (by rw [Rat.natCast_add,e];exact Rat.le_refl))
  omega

end EH25.Geo.Cutting
