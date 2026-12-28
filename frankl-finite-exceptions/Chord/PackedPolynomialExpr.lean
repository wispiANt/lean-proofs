module

public import Chord.PackedPolynomialBounds
public import Mathlib.Algebra.MvPolynomial.NoZeroDivisors

@[expose] public section

/-! Arithmetic expressions for integer certificate numerators. The
kernel checks the numerical evaluation directly, and the expression's
degree and coefficient bounds justify the packed sign test. -/

namespace Chord.Packing

open MvPolynomial

inductive PackedPolynomialExpr where
  | scalar (c : ℤ)
  | coordinate (i : Fin 2)
  | add (p q : PackedPolynomialExpr)
  | neg (p : PackedPolynomialExpr)
  | mul (p q : PackedPolynomialExpr)

namespace PackedPolynomialExpr

noncomputable def numerator : PackedPolynomialExpr → BivariateIntegerPolynomial
  | .scalar c => C c
  | .coordinate i => X i
  | .add p q => p.numerator+q.numerator
  | .neg p => -p.numerator
  | .mul p q => p.numerator*q.numerator

/-- Force a natural-number reduction before passing its result to the
next operation in a packed arithmetic check. -/
def forceNat {α : Type} (n : ℕ) (f : ℕ → α) : α :=
  Nat.rec (f 0) (fun k _ => f (k+1)) n

theorem forceNat_eq {α : Type} (n : ℕ) (f : ℕ → α) : forceNat n f = f n := by
  cases n <;> rfl

def forceInt {α : Type} (n : ℤ) (f : ℤ → α) : α :=
  match n with
  | .ofNat k => forceNat k (fun x => f (.ofNat x))
  | .negSucc k => forceNat k (fun x => f (.negSucc x))

theorem forceInt_eq {α : Type} (n : ℤ) (f : ℤ → α) : forceInt n f = f n := by
  cases n <;> simp only [forceInt,forceNat_eq]

def degree (i : Fin 2) : PackedPolynomialExpr → ℕ
  | .scalar _ => 0
  | .coordinate j => if i = j then 1 else 0
  | .add p q => max (p.degree i) (q.degree i)
  | .neg p => p.degree i
  | .mul p q => p.degree i+q.degree i

def bound : PackedPolynomialExpr → ℕ
  | .scalar c => c.natAbs
  | .coordinate _ => 1
  | .add p q => forceNat p.bound fun mp => forceNat q.bound fun mq => mp+mq
  | .neg p => p.bound
  | .mul p q =>
    forceNat (p.degree 0+q.degree 0+1) fun dx =>
      forceNat (p.degree 1+q.degree 1+1) fun dy =>
        forceNat p.bound fun mp => forceNat q.bound fun mq => dx*dy*mp*mq

def evaluate {R : Type*} [CommRing R] (f : ℤ →+* R) (x : Fin 2 → R) :
    PackedPolynomialExpr → R
  | .scalar c => f c
  | .coordinate i => x i
  | .add p q => evaluate f x p+evaluate f x q
  | .neg p => -evaluate f x p
  | .mul p q => evaluate f x p*evaluate f x q

def evaluatePacked (x : Fin 2 → ℤ) : PackedPolynomialExpr → ℤ
  | .scalar c => c
  | .coordinate i => x i
  | .add p q => forceInt (evaluatePacked x p) fun a => forceInt (evaluatePacked x q) fun b => a+b
  | .neg p => forceInt (evaluatePacked x p) fun a => -a
  | .mul p q => forceInt (evaluatePacked x p) fun a => forceInt (evaluatePacked x q) fun b => a*b

theorem evaluatePacked_eq (x : Fin 2 → ℤ) (p : PackedPolynomialExpr) :
    evaluatePacked x p = evaluate (RingHom.id ℤ) x p := by
  induction p with
  | scalar c => rfl
  | coordinate i => rfl
  | add p q hp hq => simp only [evaluatePacked,forceInt_eq,hp,hq,evaluate]
  | neg p hp => simp only [evaluatePacked,forceInt_eq,hp,evaluate]
  | mul p q hp hq => simp only [evaluatePacked,forceInt_eq,hp,hq,evaluate]

theorem evaluate_eq {R : Type*} [CommRing R] (f : ℤ →+* R) (x : Fin 2 → R)
    (p : PackedPolynomialExpr) : evaluate f x p = p.numerator.eval₂ f x := by
  induction p with
  | scalar c => exact (eval₂_C f x c).symm
  | coordinate i => simp [evaluate,numerator]
  | add p q hp hq => simp [evaluate,numerator,hp,hq]
  | neg p hp => simp [evaluate,numerator,hp]
  | mul p q hp hq => simp [evaluate,numerator,hp,hq]

theorem numerator_degree_le (p : PackedPolynomialExpr) (i : Fin 2) :
    p.numerator.degreeOf i ≤ p.degree i := by
  induction p with
  | scalar c => exact (degreeOf_C c i).le
  | coordinate j => simp [numerator,degree,degreeOf_X,eq_comm]
  | add p q hp hq => exact (degreeOf_add_le i _ _).trans (max_le_max hp hq)
  | neg p hp => simpa only [numerator,degree,degreeOf_neg] using hp
  | mul p q hp hq => exact (degreeOf_mul_le i _ _).trans (Nat.add_le_add hp hq)

theorem numerator_coeff_le (p : PackedPolynomialExpr) (e : Fin 2 →₀ ℕ) :
    |p.numerator.coeff e| ≤ (p.bound : ℤ) := by
  induction p generalizing e with
  | scalar c =>
    unfold numerator bound
    rw [coeff_C]
    split <;> simp
  | coordinate i =>
    unfold numerator bound
    rw [coeff_X]
    split <;> norm_num
  | add p q hp hq =>
    simp only [numerator,MvPolynomial.coeff_add,bound,forceNat_eq,Nat.cast_add]
    exact (abs_add_le _ _).trans (add_le_add (hp e) (hq e))
  | neg p hp => simpa only [numerator,MvPolynomial.coeff_neg,abs_neg,bound] using hp e
  | mul p q hp hq =>
    unfold numerator bound
    simp only [forceNat_eq]
    push_cast
    exact coeff_abs_mul_le_rectangle _ _ (Nat.cast_nonneg _) (Nat.cast_nonneg _)
      (Nat.add_le_add (numerator_degree_le p 0) (numerator_degree_le q 0))
      (Nat.add_le_add (numerator_degree_le p 1) (numerator_degree_le q 1)) hp hq e

theorem evaluate_nonneg_of_packed_test (p : PackedPolynomialExpr) (b : ℕ)
    (hB : p.bound < 2^b)
    (hSign : 0 ≤ evaluate (RingHom.id ℤ) ![(2 : ℤ)^(b+1),(2 : ℤ)^((b+1)*(p.degree 0+1))] p)
    (hBits : (evaluate (RingHom.id ℤ) ![(2 : ℤ)^(b+1),(2 : ℤ)^((b+1)*(p.degree 0+1))] p).toNat &&&
      fastDigitMask b ((p.degree 0+1)*(p.degree 1+1)) = 0)
    {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) : 0 ≤ evaluate (Int.castRingHom ℝ) ![x,y] p := by
  rw [evaluate_eq] at hSign hBits ⊢
  refine eval₂_nonneg_of_packed_eval (numerator_degree_le p 0) (numerator_degree_le p 1)
    (fun e => ?_) hSign hBits hx hy
  have hB' : (p.bound : ℤ) < 2^b := by exact_mod_cast hB
  exact abs_lt.mp ((numerator_coeff_le p e).trans_lt hB')

end PackedPolynomialExpr

end Chord.Packing
