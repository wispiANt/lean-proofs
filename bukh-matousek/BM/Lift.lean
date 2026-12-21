module

public import BM.Statement
public import BM.Finite
public import EH26.FrameMultilinear

@[expose] public section

/-! Sparse monomial lifting. A factor list is kept per argument of a
polynomial, so every resulting term uses exactly one entry per role. -/
namespace BM.Lift
open EH26.Frame EH26.Sweep.Scalar EH26.Sweep.Scalar.Field.Uni Lean.Grind
variable {d k : Nat}

variable {F : Type} [Lean.Grind.Field F]
attribute [local instance] Lean.Grind.Ring.intCast

def prod {A : Type} (rs : List A) (f : A → F) := rs.foldr (fun r t => f r * t) 1

theorem prod_mul {A : Type} (rs : List A) (f g : A → F) :
    prod rs (fun i => f i * g i) = prod rs f * prod rs g := by
  induction rs with
  | nil => exact (Semiring.one_mul _).symm
  | cons r rs ih =>
    change f r * g r * prod rs _ = f r * prod rs f * (g r * prod rs g)
    rw [ih]; grind

theorem prod_append {A : Type} (xs ys : List A) (f : A → F) :
    prod (xs ++ ys) f = prod xs f * prod ys f := by
  induction xs with
  | nil => exact (Semiring.one_mul _).symm
  | cons x xs ih =>
    change f x * prod (xs ++ ys) f = f x * prod xs f * prod ys f
    rw [ih,Semiring.mul_assoc]

theorem ones {A : Type} (rs : List A) : prod rs (fun _ => (1:F)) = 1 := by
  induction rs <;> simp_all [prod,Semiring.one_mul]

theorem hit {A : Type} [DecidableEq A] (rs : List A) (i : A) (x : F) (nd : rs.Nodup) :
    prod rs (fun r => if r = i then x else 1) = if i ∈ rs then x else 1 := by
  induction rs with
  | nil => simp [prod]
  | cons r rs ih =>
    change (if r = i then x else 1) * prod rs _ = _
    rw [ih (List.nodup_cons.mp nd).2]
    by_cases e : r = i
    · subst i; simp [(List.nodup_cons.mp nd).1,Semiring.mul_one]
    · simp [e,Ne.symm e,Semiring.one_mul]

def eval (x : Fin k → Vec F d) (a : Piece k d) : F :=
  (a.1 : F) * prod (List.finRange k) (fun i => prod (a.2 i) (x i))

theorem times_eval (x : Fin k → Vec F d) (a b : Piece k d) :
    eval x (times a b) = eval x a * eval x b := by
  simp only [eval,times,Lean.Grind.Ring.intCast_mul,prod_append,prod_mul]
  grind

theorem sum_append {A : Type} (xs ys : List A) (f : A → F) :
    total (xs ++ ys) f = total xs f + total ys f := by
  induction xs <;> simp_all [AddCommMonoid.zero_add,AddCommMonoid.add_assoc]

theorem sum_times (x : Fin k → Vec F d) (as bs : List (Piece k d)) :
    total (as.flatMap fun a => bs.map (times a)) (eval x) =
      total as (eval x) * total bs (eval x) := by
  rw [total_flat]
  have row (a : Piece k d) : total (bs.map (times a)) (eval x) = eval x a * total bs (eval x) := by
    induction bs <;> simp_all [times_eval,Semiring.mul_zero,Semiring.left_distrib]
  simp only [row]
  induction as <;> simp_all [Semiring.zero_mul,Semiring.right_distrib]

theorem expand_eval [LT F] (e : Env F) (p : Poly k d) :
    total (expand p) (eval (fun i j => e 0 i.val j.val)) =
      (p.code (List.finRange k)).eval (ops F) e := by
  induction p with
  | int n =>
    simp [expand,eval,show ∀ x : Vec F d, prod [] x = 1 from fun _ => rfl,
      ones,Semiring.mul_one,AddCommMonoid.add_zero,Poly.code,Term.eval,ops]
  | coord i j =>
    let x := fun (r : Fin k) => if r = i then e 0 i.val j.val else 1
    have eq : (fun r : Fin k => prod (if r = i then [j] else []) (fun l => e 0 r.val l.val)) = x := by
      funext r; by_cases h : r = i <;> simp [prod,x,h,Semiring.mul_one]
    simp only [expand,total_cons,total_nil,AddCommMonoid.add_zero,eval,
      Lean.Grind.Ring.intCast_one,Semiring.one_mul,eq]
    unfold x
    rw [hit _ _ _ rows_distinct]
    simp [Poly.code,Term.eval,i.isLt,List.finRange]
  | add p q hp hq => rw [expand,sum_append,hp,hq]; rfl
  | mul p q hp hq => rw [expand,sum_times,hp,hq]; rfl
end BM.Lift
