module

public import DebSokal.OrderFour.Seed
public import DebSokal.OrderFour.Lift

/-!
# Successive updates with arbitrary intercepts

Retain the parts of the second and third updates that survive row cancellation. The new
vectors depend on the first intercept `a` and the difference `b - a` between the first two
intercepts.
-/

@[expose] public section

noncomputable section
namespace DebSokal.Four
open Three (S T Vec)

def u2 (l : List ℝ) (a : ℝ) :=
  a • S (G l 0) + S (S (G l 0 + (3 : ℝ) • G l 1 + (2 : ℝ) • G l 2))

def u3 (l : List ℝ) (a t : ℝ) :=
  (a*(t-2)) • S (G l 0) + S (S ((4*a+1+t) • G l 0 + (3*a+1+t) • G l 1)) +
    S (S (S (G l 0 + (7:ℝ) • G l 1 + (12:ℝ) • G l 2 + (6:ℝ) • G l 3)))

lemma T_two (l : List ℝ) (a : ℝ) :
    T (l.length+1) (a • G l 0 + v1 l) = (a+1) • v1 l + u2 l a := by
  rw [T_add,T_mul,T_next,first_update,v1,T_S,T_add,T_root,T_root]
  funext i
  norm_num [S,Pi.add_apply,Pi.smul_apply,u2]
  ring

lemma T_three (l : List ℝ) (a b : ℝ) :
    T (l.length+2) (b • (a • G l 0 + v1 l) + ((a+1) • v1 l + u2 l a)) =
      b • ((a+1) • v1 l + u2 l a) +
      ((a+1) • v1 l + (a+3) • u2 l a + u3 l a (b-a)) := by
  rw [T_add,T_mul,T_next,T_two,T_add,T_mul,v1,u2,T_add,T_mul,T_S,T_S,T_S,T_S]
  simp only [T_add,T_mul,T_next,T_root]
  funext i
  norm_num [S,Pi.add_apply,Pi.smul_apply,u3]
  ring
