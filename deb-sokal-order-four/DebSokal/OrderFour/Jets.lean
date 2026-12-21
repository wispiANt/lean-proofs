module

public import DebSokal.OrderFour.Determinants

/-!
# The root-factor identity in coefficient form

Following Mao, Lemma 2.6, apply the coefficient operator `jet` to the vector with `j`
selected factors. The result is `j + 1` times the next vector. This expresses the row
operator `T` using only shifts and neighboring vectors.
-/

@[expose] public section

noncomputable section
namespace DebSokal.Four
open Three (Vec S A o T)

lemma seed_eq (l : List ℝ) : Three.seed l = G l 0 := by
  induction l with
  | nil => rfl
  | cons a l ih => rw [Three.seed,G,ih]

def jet (n j : ℕ) (f : Vec) : Vec := fun k =>
  ((n:ℝ) - j - k)*f k + ((k:ℝ)+1)*f (k+1)

lemma jetA (a : ℝ) (n j : ℕ) (f : Vec) :
    jet (n+1) j (A a f) = A a (jet n j f) + (1+a) • f := by
  funext k
  simp only [jet,A,Nat.cast_succ,Int.cast_sub,Int.cast_one,sub_add_cancel,add_sub_cancel_right,
    Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  ring

lemma jet_add (n j : ℕ) (a : ℝ) (f g : Vec) :
    jet (n+1) (j+1) (f + a • g) = jet (n+1) (j+1) f + a • jet n j g := by
  funext k
  simp only [jet,Nat.cast_succ,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  ring

lemma jetG (l : List ℝ) (j : ℕ) :
    jet l.length j (G l j) = ((j:ℝ)+1) • G l (j+1) := by
  induction l generalizing j with
  | nil =>
    cases j with
    | zero =>
      funext k
      by_cases h : k = 0
      · subst k; norm_num [jet,G,o]
      by_cases r : k+1 = 0
      · rw [show k= -1 by omega]; norm_num [jet,G,o]
      simp [jet,G,o,h,r]
    | succ j => funext k; simp [jet,G]
  | cons a l ih =>
    cases j with
    | zero =>
      rw [List.length_cons,G,jetA,ih,G]
      simp
    | succ j =>
      rw [List.length_cons,G,jet_add,jetA,ih,ih,G,Three.A_mul]
      funext k
      simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,Nat.cast_succ]
      ring

lemma T_shifted (n j : ℕ) (f : Vec) :
    T n f = S (((j:ℝ)+1) • f + jet n j f) := by
  funext k
  simp only [T,S,jet,sub_add_cancel,Int.cast_sub,Int.cast_one,Pi.add_apply,
    Pi.smul_apply,smul_eq_mul]
  ring

lemma T_root (l : List ℝ) (j : ℕ) :
    T l.length (G l j) = S (((j:ℝ)+1) • (G l j + G l (j+1))) := by
  rw [T_shifted _ j,jetG,smul_add]

end DebSokal.Four
