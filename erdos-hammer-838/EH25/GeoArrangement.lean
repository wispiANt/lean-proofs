module

public import Erdos838.Extraction

/-!
Count strict sign classes in an arbitrary rational convex region. No
general-position hypothesis on the lines. Faces are excluded because
all sampled dichotomies are strict on the labels.
-/

@[expose] public section
namespace EH25.Geo.Cutting
open Erdos838.Geometry
open Erdos838.Extraction.Plane

structure Line where
  a : Rat
  b : Rat
  c : Rat
  proper : a ≠ 0 ∨ b ≠ 0

def Line.val (f : Line) (p : Point) := f.a*p.x + f.b*p.y + f.c

theorem Line.affine (f : Line) : Affine f.val := by
  intro t a b
  unfold val mix
  grind

def pos (f : Line) (V : Region) : Region := fun p => V p ∧ 0 < f.val p
def neg (f : Line) (V : Region) : Region := fun p => V p ∧ f.val p < 0
def on (f : Line) (V : Region) : Region := fun p => V p ∧ f.val p = 0

def Convex (V : Region) :=
  ∀ x y, V x → V y → ∀ t : Rat, 0 < t → t < 1 → V (mix t x y)

variable {V : Region}

theorem Convex.pos_side (v : Convex V) (f : Line) : Convex (pos f V) := by
  rintro x y ⟨a,b⟩ ⟨c,d⟩ t l r
  refine ⟨v x y a c t l r,?_⟩
  rw [f.affine]
  have := Rat.mul_pos (show 0 < 1-t by grind) b
  have := Rat.mul_pos l d
  grind

theorem Convex.neg_side (v : Convex V) (f : Line) : Convex (neg f V) := by
  rintro x y ⟨a,b⟩ ⟨c,d⟩ t l r
  refine ⟨v x y a c t l r,?_⟩
  rw [f.affine]
  have := Rat.mul_pos (show 0 < 1-t by grind) (show 0 < -f.val x by grind)
  have := Rat.mul_pos l (show 0 < -f.val y by grind)
  grind

theorem Convex.on_line (v : Convex V) (f : Line) : Convex (on f V) := by
  rintro x y ⟨a,b⟩ ⟨c,d⟩ t l r
  refine ⟨v x y a c t l r,?_⟩
  rw [f.affine,b,d];grind

theorem Convex.cross (v : Convex V) (f : Line) (p : ∃ x, pos f V x) (n : ∃ y, neg f V y) :
    ∃ z, on f V z := by
  obtain ⟨x,a,b⟩ := p
  obtain ⟨y,c,d⟩ := n
  let t := f.val x / (f.val x - f.val y)
  have e : 0 < f.val x - f.val y := by grind
  have l : 0 < t := (Rat.lt_div_iff e).mpr (by grind)
  have r : t < 1 := (Rat.div_lt_iff e).mpr (by grind)
  refine ⟨mix t x y,v x y a c t l r,?_⟩
  have w : t*(f.val x-f.val y) = f.val x := Rat.div_mul_cancel (Rat.ne_of_gt e)
  rw [f.affine]
  grind

open Classical in
noncomputable def cells : List Line → Region → Nat
  | [], V => if ∃ x, V x then 1 else 0
  | f::fs, V => cells fs (pos f V) + cells fs (neg f V)

theorem empty (fs : List Line) (h : ¬ ∃ x, V x) : cells fs V = 0 := by
  induction fs generalizing V with
  | nil => rw [cells,if_neg h]
  | cons f fs ih =>
    rw [cells, ih (V:=pos f V) (by rintro ⟨x,e,_⟩;exact h ⟨x,e⟩),
      ih (V:=neg f V) (by rintro ⟨x,e,_⟩;exact h ⟨x,e⟩)]

theorem singleton (fs : List Line) (h : ∀ x y, V x → V y → x = y) : cells fs V ≤ 1 := by
  induction fs generalizing V with
  | nil => rw [cells];split <;> omega
  | cons f fs ih =>
    rw [cells]
    by_cases p : ∃ x, pos f V x
    · obtain ⟨x,a,b⟩ := p
      have e : ¬∃ y, neg f V y := by
        rintro ⟨y,c,d⟩
        rw [h y x c a] at d
        grind
      rw [empty fs e,Nat.add_zero]
      exact ih fun x y u v => h x y u.1 v.1
    · rw [empty fs p,Nat.zero_add]
      exact ih fun x y u v => h x y u.1 v.1

/-- Deletion and restriction. Every strict cell cut into two contributes
one cell on the cutting line, witnessed by affine interpolation. -/
theorem restrict_count (fs : List Line) (v : Convex V) (f : Line) :
    cells fs (pos f V) + cells fs (neg f V) ≤ cells fs V + cells fs (on f V) := by
  classical
  induction fs generalizing V with
  | nil =>
    have a : (∃ x, pos f V x) → ∃ x, V x := by rintro ⟨x,h,_⟩;exact ⟨x,h⟩
    have b : (∃ x, neg f V x) → ∃ x, V x := by rintro ⟨x,h,_⟩;exact ⟨x,h⟩
    have c := v.cross f
    simp only [cells]
    by_cases p : ∃ x, pos f V x
    · rw [if_pos p,if_pos (a p)]
      by_cases n : ∃ x, neg f V x
      · rw [if_pos n,if_pos (c p n)];omega
      · rw [if_neg n];omega
    · rw [if_neg p]
      by_cases n : ∃ x, neg f V x
      · rw [if_pos n,if_pos (b n)];omega
      · rw [if_neg n];omega
  | cons g gs ih =>
    have p := ih (v.pos_side g)
    have q := ih (v.neg_side g)
    have commute (a b : Point → Prop) :
        (fun x => (V x ∧ a x) ∧ b x) = (fun x => (V x ∧ b x) ∧ a x) := by
      funext x
      exact propext ⟨fun h => ⟨⟨h.1.1,h.2⟩,h.1.2⟩,fun h => ⟨⟨h.1.1,h.2⟩,h.1.2⟩⟩
    simp only [cells]
    unfold pos neg on at p q ⊢
    rw [commute (fun x => 0 < f.val x) (fun x => 0 < g.val x),
        commute (fun x => 0 < f.val x) (fun x => g.val x < 0),
        commute (fun x => f.val x < 0) (fun x => 0 < g.val x),
        commute (fun x => f.val x < 0) (fun x => g.val x < 0),
        commute (fun x => f.val x = 0) (fun x => 0 < g.val x),
        commute (fun x => f.val x = 0) (fun x => g.val x < 0)]
    dsimp only at p q
    omega

private theorem cancel {a b : Rat} (na : a ≠ 0) (e : a*b = 0) : b = 0 := by
  have t : a⁻¹*(a*b) = 0 := by rw [e,Rat.mul_zero]
  rwa [← Rat.mul_assoc,Rat.inv_mul_cancel _ na,Rat.one_mul] at t

/-- Two distinct points common to f and g force g to vanish on f. -/
theorem coincident (f g : Line) (x y z : Point) (ne : x ≠ y)
    (fx : f.val x = 0) (fy : f.val y = 0) (fz : f.val z = 0)
    (gx : g.val x = 0) (gy : g.val y = 0) : g.val z = 0 := by
  let d := f.a*g.b-f.b*g.a
  have det : d = 0 := by
    have h : x.x ≠ y.x ∨ x.y ≠ y.y := by
      cases x; cases y; simp_all only [ne_eq, Point.mk.injEq];grind
    unfold Line.val at *
    rcases h with a|b
    · apply cancel (show x.x-y.x ≠ 0 by grind)
      unfold d
      grind
    · apply cancel (show x.y-y.y ≠ 0 by grind)
      unfold d
      grind
  unfold d at det
  unfold Line.val at *
  rcases f.proper with a|b
  · apply cancel a
    grind
  · apply cancel b
    grind

theorem along (fs : List Line) (v : Convex V) (f : Line) :
    cells fs (on f V) ≤ fs.length+1 := by
  induction fs with
  | nil => rw [cells];split <;> simp
  | cons g gs ih =>
    rw [cells,List.length_cons]
    by_cases h : ∃ z, on f V z ∧ g.val z ≠ 0
    · obtain ⟨z,hz,ne⟩ := h
      have h := restrict_count gs (v.on_line f) g
      have e : cells gs (on g (on f V)) ≤ 1 := by
        apply singleton
        intro x y hx hy
        exact Classical.byContradiction (fun neq => ne (coincident f g x y z neq hx.1.2
          hy.1.2 hz.2 hx.2 hy.2))
      omega
    · have a : ¬∃ x, pos g (on f V) x := by
        rintro ⟨x,p,q⟩;exact h ⟨x,p,Rat.ne_of_gt q⟩
      have b : ¬∃ x, neg g (on f V) x := by
        rintro ⟨x,p,q⟩;exact h ⟨x,p,Rat.ne_of_lt q⟩
      rw [empty gs a,empty gs b]
      omega

theorem plane_count (fs : List Line) (v : Convex V) :
    cells fs V ≤ (fs.length+1)*(fs.length+1) := by
  induction fs with
  | nil => rw [cells]; split <;> simp
  | cons g gs ih =>
    rw [cells,List.length_cons]
    have a := restrict_count gs v g
    have b := along gs v g
    rw [Nat.succ_mul (gs.length+1), Nat.mul_succ (gs.length+1)]
    omega

end EH25.Geo.Cutting
