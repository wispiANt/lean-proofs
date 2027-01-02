module

public import Green24.Cone

@[expose] public section

namespace Green24.Cone
open Column

def polarized (x y z : Ray → Int) (p q : Ray) :=
  ((x p+y p+z p)*(x q+y q+z q)-2*(x p*x q+y p*y q+z p*z q))
  + clipped (fun r => x r-y r-z r) p q
  + clipped (fun r => y r-x r-z r) p q
  + clipped (fun r => z r-x r-y r) p q

theorem Linear.diff {f g : Ray → Int} (a : Linear f) (b : Linear g) :
    Linear fun p => f p-g p := by
  constructor
  · intro p q
    rw [a.sum,b.sum]; omega
  · intro k p h
    rw [a.hom _ _ h,b.hom _ _ h,Int.mul_sub]

theorem Linear.plus {f g : Ray → Int} (a : Linear f) (b : Linear g) :
    Linear fun p => f p+g p := by
  constructor
  · intro p q
    rw [a.sum,b.sum]; omega
  · intro k p h
    rw [a.hom _ _ h,b.hom _ _ h,Int.mul_add]

theorem polarized_upper {x y z : Ray → Int} (a : Linear x) (b : Linear y) (c : Linear z) :
    Upper (polarized x y z) := by
  unfold polarized
  apply Upper.plus _ (Upper.clipped ((c.diff a).diff b))
  apply Upper.plus _ (Upper.clipped ((b.diff a).diff c))
  apply Upper.plus _ (Upper.clipped ((a.diff b).diff c))
  constructor <;> intro r <;> apply Linear.regular <;> constructor
  all_goals first
    | intro p q
      rw [a.sum,b.sum,c.sum]
      grind
    | intro k p h
      rw [a.hom _ _ h,b.hom _ _ h,c.hom _ _ h]
      grind

theorem clip_diag (f : Ray → Int) (p : Ray) :
    clipped f p p = hinge (f p) := by
  unfold clipped hinge
  split
  · rw [show max 0 (f p)=0 by omega]; simp
  · rw [show max 0 (f p)=f p by omega]

private theorem scaled_diag {x y z : Int} (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) :
    G (18*x) (18*y) (18*z) = 324*((x+y+z)*(x+y+z)-2*(x*x+y*y+z*z)
      + hinge (x-y-z)+hinge (y-x-z)+hinge (z-x-y)) := by
  unfold G hinge
  by_cases a : y+z ≤ x
  · rw [if_pos (show 18*y+18*z ≤ 18*x by omega),if_pos (show y-x-z ≤ 0 by omega),
      if_pos (show z-x-y ≤ 0 by omega)]
    split
    · rw [show x=y+z by omega]; grind
    grind
  rw [if_neg (show ¬18*y+18*z ≤ 18*x by omega),if_pos (show x-y-z ≤ 0 by omega)]
  by_cases b : x+z ≤ y
  · rw [if_pos (show 18*x+18*z ≤ 18*y by omega),if_pos (show z-x-y ≤ 0 by omega)]
    split
    · rw [show y=x+z by omega]; grind
    grind
  rw [if_neg (show ¬18*x+18*z ≤ 18*y by omega),if_pos (show y-x-z ≤ 0 by omega)]
  split <;> split
  · rw [show z=x+y by omega]; grind
  · grind
  · grind
  · omega

theorem polarized_diag (x y z : Ray → Int) (p : Ray) {a b w : Nat}
    (ha : x p=a) (hb : y p=b) (hw : z p=w) :
    polarized x y z p p = G4 a b w := by
  have e := scaled_diag (x := a) (y := b) (z := w) (by omega) (by omega) (by omega)
  rw [scaledG] at e
  simp only [polarized,clip_diag,ha,hb,hw]
  omega

end Green24.Cone
