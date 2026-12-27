module

public import Four.CertCancel

@[expose] public section

open Matrix Finset Zhang Recht Recht.Two Recht.Three
open scoped MatrixOrder ComplexOrder

namespace UI4.Small.Cert.Fast
variable {n r : ℕ} [NeZero n]

/-- Structural merge keeps kernel evaluation independent of List.mergeSort's
well-founded fixpoint. Soundness does not assume sorted inputs. -/
def mergeAux : ℕ → Poly → Poly → Poly
  | 0, p, q => p ++ q
  | _+1, [], q => q
  | _+1, p, [] => p
  | k+1, (a,x)::p, (b,y)::q =>
    if x == y then
      if a+b == 0 then mergeAux k p q else (a+b,x) :: mergeAux k p q
    else if compare x y == .lt then (a,x)::mergeAux k p ((b,y)::q)
    else (b,y)::mergeAux k ((a,x)::p) q

def merge (p q : Poly) := mergeAux (p.length + q.length) p q

def sortAux : ℕ → Poly → Poly
  | 0, p => p
  | _+1, [] => []
  | _+1, [t] => emit t []
  | k+1, x::y::p =>
    let f := x::y::p
    let l := f.length / 2
    merge (sortAux k (f.take l)) (sortAux k (f.drop l))

def sort (p : Poly) := sortAux 32 p
def output (A : Autos n r) (p : Poly) := sort (rename A.key p)

lemma val_append (F : Word → ℝ) (p q : Poly) :
    value F (p++q) = value F p + value F q := by simp [value]

lemma val_merge_aux (F : Word → ℝ) (k : ℕ) (p q : Poly) :
    value F (mergeAux k p q) = value F p + value F q := by
  induction k generalizing p q with
  | zero => exact val_append F _ _
  | succ k ih =>
    cases p with
    | nil => simp [mergeAux,value]
    | cons a p =>
      cases q with
      | nil => simp [mergeAux,value]
      | cons b q =>
        obtain ⟨a,x⟩ := a
        obtain ⟨b,y⟩ := b
        by_cases h : x = y
        · subst y
          by_cases e : a+b = 0
          · have u := eq_neg_of_add_eq_zero_left e
            simp [mergeAux,u,value_cons,ih]
            ring
          · simp [mergeAux,e,value_cons,ih]
            ring
        · simp only [mergeAux,beq_eq_false_iff_ne.mpr h,Bool.false_eq_true,ite_false]
          split <;> simp only [value_cons,ih] <;> ring

lemma val_merge (F : Word → ℝ) (p q : Poly) :
    value F (merge p q) = value F p + value F q := val_merge_aux ..

lemma val_sort_aux (F : Word → ℝ) (k : ℕ) (p : Poly) :
    value F (sortAux k p) = value F p := by
  induction k generalizing p with
  | zero => rfl
  | succ k ih =>
    match p with
    | [] => rfl
    | [t] => exact value_emit F t []
    | x::y::p => rw [sortAux,val_merge,ih,ih,← val_append,List.take_append_drop]

lemma avg_output {m : Type*} [Fintype m] [DecidableEq m]
    (A : Autos n r) (s : Fin n → Slot m ℂ 1) (h : A.Valid) (p : Poly) :
    A.avg s (output A p) = A.avg s p := by
  rw [output,sort,A.avg_value,val_sort_aux,value_rename (A.weight_key s h),A.avg_value]

end UI4.Small.Cert.Fast
