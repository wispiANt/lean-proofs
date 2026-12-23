module

public import RainbowP5.Construction
public import RainbowP5.Core

@[expose] public section

namespace RainbowP5
open Incidence
variable {V : Type}

noncomputable def distance (G H : Graph V) (l : List V) (c i : Color) :=
  square l fun x y => flag (¬(G.edge c x y ↔ H.edge i x y))

theorem groupCount (l : List V) (t : V → Label) (i : Color) (hi : i ≠ 0) :
    groupSize l (group ∘ t) i = mass l t (a i) := by
  unfold groupSize mass
  congr 1
  funext x
  rw [← group_eq i hi]
  simp only [Function.comp_apply,flag]
  grind

private theorem allowed_core (c i : Color) (x y : Label)
    (hx : S (turn c x) = 0) (hy : S (turn c y) = 0) :
    permits (other c i) x y ↔ linked i (group (turn c x)) (group (turn c y)) := by
  change (M (other c i) x y == 1) = true ↔ _
  rw [covariance,coreExact _ _ _ hx hy]
  simp only [figurePair,linked]
  split <;> simp

private theorem flagBound (G : Graph V) (t : V → Label) (c i : Color) (u : V → Color)
    (x y : V) :
    flag (¬(G.edge (other c i) x y ↔ (figure u).edge i x y)) + flag (permits (other c i) (t x) (t y)) ≤
    flag (¬(G.edge (other c i) x y ↔ permits (other c i) (t x) (t y))) +
    flag ((figure u).edge i x y) +
    2 * ((S (turn c (t x)) + flag (group (turn c (t x)) ≠ u x)) +
      (S (turn c (t y)) + flag (group (turn c (t y)) ≠ u y)) + flag (x = y)) := by
  have aux (p q r : Prop) (k : Nat) (h : k = 0 → (q ↔ r)) :
      flag (¬(p ↔ r)) + flag q ≤ flag (¬(p ↔ q)) + flag r + 2*k := by
    unfold flag; grind
  apply aux
  intro h
  have hx : S (turn c (t x)) = 0 := by omega
  have hy : S (turn c (t y)) = 0 := by omega
  have ex : group (turn c (t x)) = u x := by
    apply Classical.byContradiction; intro ne
    rw [flag_eq ne] at h; omega
  have ey : group (turn c (t y)) = u y := by
    apply Classical.byContradiction; intro ne
    rw [flag_eq ne] at h; omega
  have ne : x ≠ y := by
    intro e; rw [flag_eq e] at h; omega
  rw [allowed_core c i _ _ hx hy,ex,ey]
  exact (and_iff_right ne).symm

private theorem cost (l : List V) (hl : l.Nodup) (f : V → Nat) :
    square l (fun x y => 2 * (f x + f y + flag (x = y))) =
    4 * tally l f * l.length + 2*l.length := by
  have row : square l (fun x _ => f x) = tally l f*l.length := by
    have hh := rectangle l f (fun _ => 1)
    simpa only [Nat.mul_one,tally_const] using hh
  have col : square l (fun _ y => f y) = tally l f*l.length :=
    (exchange l l (fun x _ => f x)).symm.trans row
  have diag : square l (fun x y => flag (x = y)) = l.length := by
    rw [show square l (fun x y => flag (x = y)) = square l (fun y x => flag (x = y)) from
      exchange l l (fun x y => flag (x = y))]
    have hh : (l.map fun y => tally l (fun x => flag (x = y))) = l.map (fun _ => 1) :=
      List.map_congr_left (fun y hy => (singleton l hl y).trans (flag_eq hy))
    exact (congrArg List.sum hh).trans (by change tally l (fun _ => 1) = _; simp [tally_const])
  simp only [Nat.two_mul,square_add,row,col,diag]
  grind

theorem editTransfer (G : Graph V) (l : List V) (hl : l.Nodup) (t : V → Label)
    (c i : Color) (u : V → Color)
    (h : G.edits l t (other c i) + G.ordered l (other c i) ≤
      capacity l t (other c i) + 48*l.length) :
    distance G (figure u) l (other c i) i + G.ordered l (other c i) ≤
      (figure u).ordered l i + 50*l.length +
      4*(mass l (turn c ∘ t) S + changes l (group ∘ turn c ∘ t) u)*l.length := by
  let f := fun x => S (turn c (t x)) + flag (group (turn c (t x)) ≠ u x)
  have hh := tally_le l fun x => tally_le l fun y => flagBound G t c i u x y
  have hs : distance G (figure u) l (other c i) i + capacity l t (other c i) ≤
      G.edits l t (other c i) + (figure u).ordered l i +
      square l (fun x y => 2 * (f x + f y + flag (x = y))) := by
    unfold distance capacity Graph.edits Graph.ordered
    rw [← square_add,← square_add,← square_add]
    exact hh
  rw [cost l hl f] at hs
  simp only [f,tally_add] at hs
  simp only [mass,changes,Function.comp_apply]
  omega

end RainbowP5
