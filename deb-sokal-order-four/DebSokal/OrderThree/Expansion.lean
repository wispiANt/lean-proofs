module

public import DebSokal.OrderThree.Determinants

/-!
# Successive corrections to the three-row expansion

Shift the second row once and the third twice in `E`. Inserting a factor gives the common
lift plus a correction `I`. Repeating this calculation produces `J`, then `K`, whose
update is a pure lift.
-/

@[expose] public section

noncomputable section
namespace DebSokal.Three

variable (a b c : ℝ) (f g h : Vec)
lemma shift_A : S (A a f) = A a (S f) := rfl
lemma shift_add : S (f+g) = S f + S g := rfl
lemma shift_mul : S (a • f) = a • S f := rfl
lemma A_add : A a (f+g) = A a f + A a g := by funext i;simp [A];ring
lemma A_mul : A a (b • f) = b • A a f := by funext i;simp [A];ring
lemma A_swap : A a (A b f) = A b (A a f) := by funext i;unfold A;ring

def E (f g h : Vec) := det f (S g) (S (S h))

lemma add2 (r : Vec) : E f (g+h) r = E f g r + E f h r := by
  funext i j k; simp only [E,det,shift_add,Pi.add_apply];ring
lemma add3 (r : Vec) : E f g (h+r) = E f g h + E f g r := by
  funext i j k; simp only [E,det,shift_add,Pi.add_apply];ring
lemma scale2 : E f (a • g) h = a • E f g h := by
  funext i j k; simp only [E,det,shift_mul,Pi.smul_apply,smul_eq_mul];ring
lemma scale3 : E f g (a • h) = a • E f g h := by
  funext i j k; simp only [E,det,shift_mul,Pi.smul_apply,smul_eq_mul];ring
lemma E_step : L a (E f g h) = E (A a f) (A a g) (A a h) := (expand a _ _ _).symm

def G (a : ℝ) (f g : Vec) := A a g + (1+a) • f
def H (a : ℝ) (f g h : Vec) := A a h + (1+a) • (f + (2:ℝ) • g)

def I (a : ℝ) (f g h : Vec) : Box :=
  (1+a) • (E (A a f) f (A a h) + E (A a f) (A a g) (f+(2:ℝ) • g)
    + (1+a) • E (A a f) f (f+(2:ℝ) • g))

def J (a b : ℝ) (f g : Vec) : Box :=
  let u := A a (A b f)
  ((1+a)*(1+b)) • ((2:ℝ) • E u (A a (A b g)) f +
    E u (A b f) (A a (f+(2:ℝ) • g)) + E u (A a f) (A b (f+(2:ℝ) • g)) +
    (2*(1+a)) • E u (A b f) f + (2*(1+b)) • E u (A a f) f)

def K (a b c : ℝ) (f : Vec) : Box :=
  let u := A a (A b (A c f))
  (2*(1+a)*(1+b)*(1+c)) • (E u (A b (A c f)) (A a f) +
    E u (A a (A c f)) (A b f) + E u (A a (A b f)) (A c f))

lemma stepE : E (A a f) (G a f g) (H a f g h) = L a (E f g h) + I a f g h := by
  funext i j k
  simp only [I,G,H,E_step,add2,add3,scale2,scale3,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  ring

lemma stepI : I a (A b f) (G b f g) (H b f g h) = L b (I a f g h) + J a b f g := by
  funext i j k
  simp only [I,J,G,H,L_smul,L_add,E_step,A_add,A_mul,A_swap b a,
    add2,add3,scale2,scale3,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  ring

lemma stepJ : J a b (A c f) (G c f g) = L c (J a b f g) + K a b c f := by
  funext i j k
  simp only [J,K,G,L_smul,L_add,E_step,A_add,A_mul,A_swap c a,A_swap c b,
    add2,add3,scale2,scale3,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  ring

lemma stepK (t : ℝ) : K a b c (A t f) = L t (K a b c f) := by
  simp only [K,L_smul,L_add,E_step,A_swap t a,A_swap t b,A_swap t c]

end DebSokal.Three
