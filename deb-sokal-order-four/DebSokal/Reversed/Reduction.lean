module

public import DebSokal.Reversed.Vectors
public import DebSokal.Reversed.Expansion
public import DebSokal.OrderFour.Decode

/-!
# The local four-row identity for the reversal

Subtract earlier rows from the three updated rows. The final intercept cancels and the
first two enter only through `a - 1` and `t = b - a`. The resulting expression is
quadratic in the offset and affine in the increment.
-/

@[expose] public section

noncomputable section
namespace DebSokal.Four
open Three (S T Vec)

lemma drop_four (f g h t : Vec) (a b c : ℝ) :
    let x := a • f + g
    let y := b • x + ((a+1) • g + h)
    let z := c • y + (b • ((a+1) • g + h) + ((a+1) • g + (a+3) • h + t))
    det f x y z = det f g h t := by
  have q : det f g h g = 0 := by
    rw [dswap23 f g g h,deq1,neg_zero]
  have u : det f g h f = 0 := by
    rw [dswap23 f g f h,dswap12 f f g h,deq0,neg_zero,neg_zero]
  dsimp only
  rw [dadd1,dmul1,deq0,smul_zero,zero_add]
  rw [dadd2,dmul2,dadd2 f g (a • f),dmul2,dswap12 f f g,deq0,neg_zero,smul_zero,
    deq1,add_zero,smul_zero,zero_add,dadd2,dmul2,deq1,smul_zero,zero_add]
  simp only [dadd3,dmul3,u,q,deq2,smul_zero,zero_add,add_zero]

def combination (l : List ℝ) (a t : ℝ) :=
  eval (frame l) st + t • eval (frame l) D01 +
    (a-1) • (eval (frame l) D10 + t • eval (frame l) D11) + (a-1)^2 • eval (frame l) D20

theorem local_four (l : List ℝ) (a b c : ℝ) :
    let n := l.length
    let f := Three.seed l
    let g := a • f + T n f
    let h := b • g + T (n+1) g
    let t := c • h + T (n+2) h
    det f g h t = combination l a (b-a) := by
  dsimp only
  have w := seed_certificate l
  dsimp only at w
  rw [seed_det] at w
  rw [seed_eq,first_update,T_two,T_three,drop_four,v1,u2,u3,affine_seed,w,combination]

end DebSokal.Four
