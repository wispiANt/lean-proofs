module

public import EH26.JointRound

/-! A Boolean test for cheap approximate laws which survive i+1 copies.
A hit at a sufficiently late i gives a strict, competitive price.  A
miss at any i rules out a nearly full entropy extraction witness. -/

@[expose] public section
namespace EH26.Joint
open EH25.Opt Erdos838.Core EH26.Geo.Words.Game EH26.Cofinal

def depth (k : Nat) (r : Rat) := terms (cap k) r

def mesh (k : Nat) (r : Rat) (a : Family) := a.menu.mesh (cap k) (depth k r) r

def entries (k : Nat) (r : Rat) (a : Family) := a.menu.grid (mesh k r a)

def point (k : Nat) (r : Rat) (a : Family) (p : Point) :=
  a.menu.d.sample (atom (depth k r)) p

def hit (x r : Rat) (k i : Nat) :=
  (Family.all k).any fun a =>
    Render.accepts a (i+1) && (entries k r a).any fun p =>
      let v := point k r a p
      decide (1-3*r ≤ v.S ∧ v.N ≤ x+4*r)

theorem hit_iff {x r : Rat} {k i : Nat} :
    hit x r k i = true ↔
      ∃ a ∈ Family.all k, Render.bounded i a ∧ ∃ p ∈ entries k r a,
        1-3*r ≤ (point k r a p).S ∧ (point k r a p).N ≤ x+4*r := by
  simp only [hit,List.any_eq_true,Bool.and_eq_true,decide_eq_true_eq,Render.bounded]

variable {x r y : Rat} {k i : Nat}

/-- Required only for a lower certificate with x+r strictly above
the lower limit.  There is no hypothesis at prices ≥ 1/2. -/
def Near (k : Nat) (z : Rat) :=
  ∃ a ∈ Family.all k, Marked a ∧ Price a (z+4/(k:Rat)) (Extract.testS k)

theorem hit_of_near (hk : 8 ≤ k) (px : 0 ≤ x) (pr : 0 < r) (small : 4/(k:Rat) ≤ r)
    (h : Near k (x+r)) (i : Nat) : hit x r k i = true := by
  obtain ⟨a,ha,w,p,hp,l,u⟩ := h
  have g := a.regular ha
  obtain ⟨f,e⟩ := Menu.exact_match g hp
  obtain ⟨A,_,t⟩ := f.lower l
  obtain ⟨B,_,v⟩ := e.upper u
  let m := A+B+depth k r
  have hm : depth k r ≤ m := by unfold m; omega
  have s := t m (by unfold m; omega)
  have n := v m (by unfold m; omega)
  have j : 4/(k:Rat) = 4*Extract.unit k := by simp [Extract.unit,Rat.div_def]
  have z := (Extract.unit_bounds hk).1
  have q := congrArg (fun a : Rat => a * Extract.unit k)
    (Rat.div_mul_cancel (a:=8) (b:=5) (by decide))
  have base : 1-r ≤ Extract.testS k ∧ Extract.testS k ≤ 1 :=
    by unfold Extract.testS; grind
  have sq : (Extract.testS k)^2 ≤ 1 := by
    have u := (Extract.slack hk).1
    have := Rat.mul_le_mul_of_nonneg_left base.2 (show 0 ≤ Extract.testS k by grind)
    rw [Rat.pow_succ,Rat.pow_one]
    grind
  have upper := Rat.mul_le_mul_of_nonneg_left sq
    (show 0 ≤ x+r+4/(k:Rat) by grind)
  obtain ⟨s1,n1⟩ := truncate g hp pr hm
  obtain ⟨m1,s2,n2⟩ := rounded g hp (terms_pos (cap k) r) pr
  refine hit_iff.mpr ⟨a,ha,(Render.all_counts a).mp w _ (Nat.succ_pos i),_,m1,?_,?_⟩
  · unfold point depth
    grind
  · unfold point depth
    grind

private theorem room (px : 0 ≤ x) (pr : 0 < r) (py : y ≤ 1/2) (gap : x+12*r ≤ y) :
    x+5*r < y*(1-5*r)^2 := by
  have a := Rat.mul_le_mul_of_nonneg_right py (Rat.le_of_lt pr)
  have t := congrArg (fun v : Rat => v*r) (Tail.half 1)
  have p : 0 ≤ y := by grind
  have b := Rat.mul_nonneg p (Rat.mul_nonneg (Rat.le_of_lt pr) (Rat.le_of_lt pr))
  rw [Rat.pow_succ,Rat.pow_one]
  grind

theorem price_of_hit (px : 0 ≤ x) (pr : 0 < r) (py : y ≤ 1/2)
    (gap : x+12*r ≤ y)
    (stable : ∀ a ∈ Family.all k, Render.bounded i a ↔ Marked a)
    (h : hit x r k i = true) :
    ∃ a ∈ Family.all k, Marked a ∧ Price a y (1-5*r) := by
  obtain ⟨a,m,w,p,hp,s,n⟩ := hit_iff.mp h
  have g := a.regular m
  have d := a.menu.grid_sound g _ (Menu.mesh_pos _ _ _ _) p hp
  obtain ⟨lo,hi⟩ := Menu.exact_match g d
  refine ⟨a,m,(stable a m).mp w,p,d,(lo.lower_iff _).mpr ⟨1-4*r,by grind,depth k r,?_⟩,
    (hi.upper_iff _).mpr ⟨x+5*r,room px pr py gap,depth k r,?_⟩⟩
  · intro t ht
    have := (uniform pr g d (Nat.le_refl (depth k r)) ht).1
    unfold point at s
    grind
  · intro t ht
    have := (uniform pr g d (Nat.le_refl (depth k r)) ht).2
    unfold point at n
    grind

end EH26.Joint
