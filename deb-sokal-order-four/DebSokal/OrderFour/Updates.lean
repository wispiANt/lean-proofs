module

public import DebSokal.OrderFour.Jets

/-!
# Three successive updates at unit weight

Commute `T` with shifts and express each updated row using the vectors `G`. The vectors
`v1`, `v2` and `v3` record what remains after subtracting combinations of earlier rows.
-/

@[expose] public section

noncomputable section
namespace DebSokal.Four
open Three (Vec S T)

lemma T_add (n : ℕ) (f g : Vec) : T n (f+g) = T n f + T n g := by
  funext k; simp only [T,Pi.add_apply];ring
lemma T_mul (n : ℕ) (a : ℝ) (f : Vec) : T n (a • f) = a • T n f := by
  funext k; simp only [T,Pi.smul_apply,smul_eq_mul];ring
lemma T_S (n : ℕ) (f : Vec) : T (n+1) (S f) = S f + S (T n f) := by
  funext k
  simp only [T,S,Pi.add_apply,Int.cast_sub,Int.cast_one,Nat.cast_succ]; ring
lemma T_next (n : ℕ) (f : Vec) : T (n+1) f = T n f + S f := by
  funext k; simp only [T,S,Pi.add_apply,Nat.cast_succ]; ring

def v1 (l : List ℝ) := S (G l 0 + G l 1)
def v2 (l : List ℝ) := S (G l 0) + S (S (G l 0 + (3 : ℝ) • G l 1 + (2 : ℝ) • G l 2))
def v3 (l : List ℝ) :=
  ((-2 : ℝ) • S (G l 0)) + S (S ((5 : ℝ) • G l 0 + (4 : ℝ) • G l 1)) +
  S (S (S (G l 0 + (7 : ℝ) • G l 1 + (12 : ℝ) • G l 2 + (6 : ℝ) • G l 3)))

lemma first_update (l : List ℝ) : T l.length (G l 0) = v1 l := by
  rw [T_root];simp [v1]

lemma second_update (l : List ℝ) :
    T (l.length+1) (G l 0 + v1 l) = (2:ℝ) • v1 l + v2 l := by
  rw [T_add,T_next,first_update,v1,T_S,T_add,T_root,T_root]
  funext i
  norm_num [S,Pi.add_apply,Pi.smul_apply,v2]
  ring

lemma third_update (l : List ℝ) :
    T (l.length+2) (G l 0 + (3:ℝ) • v1 l + v2 l) =
      (4:ℝ) • v1 l + (5:ℝ) • v2 l + v3 l := by
  rw [T_add,T_add,T_mul,v1,v2,T_add,T_S,T_S,T_S,T_S]
  simp only [T_add,T_mul,T_next,T_root]
  funext i
  norm_num [S,Pi.add_apply,Pi.smul_apply,v3]
  ring

end DebSokal.Four
