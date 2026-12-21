module

public import DebSokal.OrderThree.Operators

/-!
# Corrections for successive normalized operators

Introduce the parameter `d` in the third vector and the first two corrections to the
three-row expansion. The final correction `K` is independent of this parameter and can be
reused.
-/

@[expose] public section

noncomputable section
namespace DebSokal.Three.Gen
variable (d a b c : ℝ) (f g h : Vec)

def H (d : ℝ) (a : ℝ) (f g h : Vec) := A a h + (1+a) • (d • f + (2:ℝ) • g)

def I (d : ℝ) (a : ℝ) (f g h : Vec) : Box :=
  (1+a) • (E (A a f) f (A a h) + E (A a f) (A a g) (d • f+(2:ℝ) • g)
    + (1+a) • E (A a f) f (d • f+(2:ℝ) • g))

def J (d : ℝ) (a b : ℝ) (f g : Vec) : Box :=
  let u := A a (A b f)
  ((1+a)*(1+b)) • ((2:ℝ) • E u (A a (A b g)) f +
    E u (A b f) (A a (d • f+(2:ℝ) • g)) + E u (A a f) (A b (d • f+(2:ℝ) • g)) +
    (2*(1+a)) • E u (A b f) f + (2*(1+b)) • E u (A a f) f)

lemma stepE : E (A a f) (G a f g) (H d a f g h) = L a (E f g h) + I d a f g h := by
  funext i j k
  simp only [I,G,H,E_step,add2,add3,scale2,scale3,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  ring

lemma stepI : I d a (A b f) (G b f g) (H d b f g h) = L b (I d a f g h) + J d a b f g := by
  funext i j k
  simp only [I,J,G,H,L_smul,L_add,E_step,A_add,A_mul,A_swap b a,
    add2,add3,scale2,scale3,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  ring

lemma stepJ : J d a b (A c f) (G c f g) = L c (J d a b f g) + K a b c f := by
  funext i j k
  simp only [J,K,G,L_smul,L_add,E_step,A_add,A_mul,A_swap c a,A_swap c b,
    add2,add3,scale2,scale3,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  ring

end DebSokal.Three.Gen
