module

public import EH26.Det48Minor

/-! The rectangular forward map. The read matrix consists of
evaluations of the signed minor functionals on ambient unit vectors. -/

@[expose] public section
namespace EH26.Frame.Det48
open Lean.Grind Std
variable {F : Type} [Field F] {n d : Nat}

def coord (rows : List (Fin n)) (sgn : F) (L R : List (Col F n)) (v : Col F n)
    (a : Nat) : F := sgn * det rows (L.take a ++ v :: R.drop a)

def read (rows : List (Fin n)) (sgn : F) (L R : List (Col F n)) (d : Nat) :
    Rect F d n := fun i j => coord rows sgn L R (delta F j) i.val

theorem total_sub {A : Type} (xs : List A) (f g : A → F) :
    total xs (fun x => f x - g x) = total xs f - total xs g := by
  induction xs with
  | nil => rw [total_nil,total_nil,total_nil]; grind
  | cons x xs ih => rw [total_cons,ih,total_cons,total_cons]; grind

theorem Form.linear {rows : List (Fin n)} {f : Col F n → F} (h : Form rows f)
    (x : Col F n) :
    total (List.finRange n) (fun j => f (delta F j) * x j) = f x := by
  induction h with
  | proj i hi =>
    have e : (fun j => delta F j i * x j) =
        (fun j => if i = j then x i else 0) := by
      funext j
      by_cases h : i = j
      · subst j; simp [delta,Semiring.one_mul]
      · simp [delta,h,Ne.symm h,Semiring.zero_mul]
    rw [e]
    exact total_unit _ rows_distinct _ (by simp [List.finRange]) _
  | zero => exact total_zero _ _ (fun _ _ => Semiring.zero_mul _)
  | mul t _ ih =>
    simp only [Semiring.mul_assoc,total_factor,ih]
  | sub _ _ ih ik =>
    simp only [show ∀ a b c : F, (a-b)*c = a*c - b*c by intros; grind,total_sub,ih,ik]

theorem apply_read (rows : List (Fin n)) (sgn : F) (L R : List (Col F n)) (d : Nat)
    (v : Col F n) (a : Fin d) :
    applyMat (read rows sgn L R d) v a = coord rows sgn L R v a.val :=
  (Form.mul sgn (det_form rows (L.take a.val) (R.drop a.val))).linear v

theorem apply_unit (D : Rect F d n) (j : Fin n) (i : Fin d) :
    applyMat D (delta F j) i = D i j := by
  let u (s : Fin n) := if j = s then D i j else 0
  have e : (fun s => D i s * delta F j s) = u := by
    funext s
    unfold delta u
    split <;> grind
  rw [applyMat,e]
  exact total_unit _ rows_distinct _ (by simp [List.finRange]) _

theorem apply_zero (D : Rect F d n) :
    applyMat D (fun _ => 0) = fun _ => 0 := by
  funext i
  exact total_zero _ _ (fun _ _ => Semiring.mul_zero _)

theorem apply_mix (D : Rect F d n) (x y : Col F n) (t : F) :
    applyMat D (fun i => x i - t * y i) =
      fun i => applyMat D x i - t * applyMat D y i := by
  funext i
  simp only [applyMat,← total_factor,← total_sub]
  apply congrArg (total _)
  funext j
  grind

/-- Linear span, written inductively to keep the exterior support explicit. -/
inductive Span (L : List (Col F n)) : Col F n → Prop where
  | zero : Span L (fun _ => 0)
  | sample {v} (h : v ∈ L) : Span L v
  | mix {x y} (hx : Span L x) (hy : Span L y) (t : F) : Span L (fun i => x i - t * y i)

theorem span_induction (L : List (Col F n)) (C : Rect F n d) (D : Rect F d n)
    (h : ∀ x ∈ L, applyMat C (applyMat D x) = x) (x : Col F n) (hx : Span L x) :
    applyMat C (applyMat D x) = x := by
  induction hx with
  | zero => rw [apply_zero,apply_zero]
  | sample mem => exact h _ mem
  | mix _ _ _ ih ik => rw [apply_mix,apply_mix,ih,ik]

end EH26.Frame.Det48
