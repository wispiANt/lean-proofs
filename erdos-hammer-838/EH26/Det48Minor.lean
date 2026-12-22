module

public import EH26.FrameBracket
public import EH26.FrameChange

/-! Projected minors by expansion along the first row.
The row list specifies the projection. Both rows and columns may repeat. -/

@[expose] public section
namespace EH26.Frame.Det48
open Lean.Grind Std
variable {F A : Type} [Field F] {n : Nat}

/-- Laplace expansion, carrying the columns skipped before the current slot. -/
def wedge (f : A → F) (g : List A → F) : List A → F
  | [] => 0
  | x :: xs => f x * g xs - wedge f (fun ys => g (x :: ys)) xs

def det : List (Fin n) → List (Col F n) → F
  | [] => fun xs => if xs.isEmpty then 1 else 0
  | i :: is => wedge (fun x => x i) (det is)

theorem wedge_zero (f : A → F) (g : List A → F) (xs : List A)
    (h : ∀ x ∈ xs, f x = 0) : wedge f g xs = 0 := by
  induction xs generalizing g with
  | nil => rfl
  | cons x xs ih =>
    rw [wedge,h x (by simp),ih _ (fun y hy => h _ (List.mem_cons_of_mem _ hy))]
    grind

theorem wedge_right_zero (f : A → F) (g : List A → F)
    (h : ∀ xs, g xs = 0) : ∀ xs, wedge f g xs = 0 := by
  intro xs
  induction xs generalizing g with
  | nil => rfl
  | cons x xs ih =>
    rw [wedge,h,ih _ (fun zs => h (x::zs))]
    grind

theorem wedge_linear (u : A → F) (t : F) (g p : List A → F) (ys : List A) :
    wedge u (fun zs => t * g zs - p zs) ys = t * wedge u g ys - wedge u p ys := by
  induction ys generalizing p g with
  | nil => simp only [wedge]; grind
  | cons y ys ih =>
    rw [wedge,wedge,wedge,
      ih (fun zs => g (y::zs)) (fun zs => p (y::zs))]
    grind

theorem wedge_step (f k : A → F) (g : List A → F) (x : A) (xs : List A) :
    wedge f (wedge k g) (x::xs) =
      f x * wedge k g xs - k x * wedge f g xs +
        wedge f (wedge k (fun zs => g (x::zs))) xs := by
  have e : (fun ys => wedge k g (x::ys)) =
      (fun ys => k x * g ys - wedge k (fun zs => g (x::zs)) ys) := by
    funext ys
    rw [wedge]
  rw [wedge,e,wedge_linear]
  grind

theorem wedge_swap (f k : A → F) (g : List A → F) (xs : List A) :
    wedge f (wedge k g) xs = -wedge k (wedge f g) xs := by
  induction xs generalizing g with
  | nil => simp only [wedge,AddCommGroup.neg_zero]
  | cons x xs ih =>
    rw [wedge_step,wedge_step,ih]
    grind

theorem wedge_repeat (f : A → F) (g : List A → F) (xs : List A) :
    wedge f (wedge f g) xs = 0 := by
  induction xs generalizing g with
  | nil => rfl
  | cons x xs ih => rw [wedge_step,ih]; grind

theorem row_repeat (rows : List (Fin n)) (i : Fin n) (h : i ∈ rows)
    (xs : List (Col F n)) : wedge (fun x => x i) (det rows) xs = 0 := by
  induction rows generalizing xs with
  | nil => contradiction
  | cons j rows ih =>
    rw [det]
    rcases List.mem_cons.mp h with rfl | tail
    · exact wedge_repeat ..
    rw [wedge_swap,wedge_right_zero _ _ (ih tail),AddCommGroup.neg_zero]

theorem wedge_neg (f : A → F) (g k : List A → F) (h : ∀ xs, g xs = -k xs)
    (xs : List A) : wedge f g xs = -wedge f k xs := by
  induction xs generalizing g k with
  | nil => simp only [wedge,AddCommGroup.neg_zero]
  | cons x xs ih =>
    rw [wedge,h,wedge,ih _ _ (fun ys => h (x::ys))]
    grind

theorem col_swap (rows : List (Fin n)) (x y : Col F n) (L R : List (Col F n)) :
    det rows (L ++ x::y::R) = -det rows (L ++ y::x::R) := by
  induction rows generalizing L R with
  | nil => cases L <;> simp [det,AddCommGroup.neg_zero]
  | cons j rows ih =>
    rw [det]
    suffices ∀ P Q : List (Col F n),
        wedge (fun v => v j) (fun vs => det rows (P ++ vs)) (Q ++ x::y::R) =
        -wedge (fun v => v j) (fun vs => det rows (P ++ vs)) (Q ++ y::x::R) from
      this [] L
    intro P Q
    induction Q generalizing P with
    | nil =>
      simp only [List.nil_append,wedge]
      have h := wedge_neg (fun v : Col F n => v j)
        (fun vs => det rows (P ++ x::y::vs)) (fun vs => det rows (P ++ y::x::vs))
        (ih P) R
      grind
    | cons v vs step =>
      simp only [List.cons_append,wedge]
      have h := step (P ++ [v])
      simp only [List.append_assoc,List.singleton_append] at h
      have := ih (P ++ vs) R
      rw [List.append_assoc,List.append_assoc] at this
      grind

/-- A functional made from linear combinations of the selected projections. -/
inductive Form (rows : List (Fin n)) : (Col F n → F) → Prop where
  | proj (i : Fin n) (hi : i ∈ rows) : Form rows (fun x => x i)
  | zero : Form rows (fun _ => 0)
  | mul {f} (t : F) (h : Form rows f) : Form rows (fun x => t * f x)
  | sub {f g} (h : Form rows f) (k : Form rows g) : Form rows (fun x => f x - g x)

theorem Form.mono {is js : List (Fin n)} (h : ∀ i ∈ is, i ∈ js)
    {f : Col F n → F} (hf : Form is f) : Form js f := by
  induction hf with
  | proj i hi => exact .proj _ (h i hi)
  | zero => exact .zero
  | mul t _ ih => exact .mul t ih
  | sub _ _ ih ik => exact .sub ih ik

theorem Form.neg {is : List (Fin n)} {f : Col F n → F} (hf : Form is f) :
    Form is (fun x => -f x) := by
  simpa only [show ∀ t : F, 0 - t = -t by intro t; grind] using Form.sub .zero hf

theorem wedge_form (rows : List (Fin n)) (u : A → F) (k : List A → Col F n → F)
    (hk : ∀ xs, Form rows (k xs)) (xs : List A) :
    Form rows (fun x => wedge u (fun ys => k ys x) xs) := by
  induction xs generalizing k with
  | nil => exact .zero
  | cons v vs ih =>
    simp only [wedge]
    exact .sub (.mul _ (hk _)) (ih (fun ys => k (v::ys)) (fun ys => hk _))

theorem det_first (rows : List (Fin n)) (R : List (Col F n)) :
    Form rows (fun x => det rows (x :: R)) := by
  induction rows generalizing R with
  | nil => simp only [det,List.isEmpty_cons,Bool.false_eq_true,if_false]; exact .zero
  | cons i is ih =>
    simp only [det,wedge]
    refine .sub ?_ (wedge_form _ _ (fun ys x => det is (x::ys))
      (fun ys => Form.mono (fun _ hj => List.mem_cons_of_mem _ hj) (ih ys)) _)
    simpa only [CommSemiring.mul_comm (det is R)] using
      Form.mul (det is R) (Form.proj i (List.mem_cons_self (a:=i) (l:=is)))

theorem det_form (rows : List (Fin n)) (L R : List (Col F n)) :
    Form rows (fun x => det rows (L ++ x :: R)) := by
  rw [← List.reverse_reverse L]
  generalize L.reverse = T
  induction T generalizing R with
  | nil => exact det_first _ _
  | cons y ys ih =>
    simp only [List.reverse_cons,List.append_assoc,List.singleton_append]
    rw [show (fun x => det rows (ys.reverse ++ y::x::R)) =
        (fun x => -det rows (ys.reverse ++ x::y::R)) from funext fun _ => col_swap ..]
    exact (ih _).neg

theorem wedge_left (f k : A → F) (t : F) (g : List A → F) (xs : List A) :
    wedge (fun x => t * f x - k x) g xs = t * wedge f g xs - wedge k g xs := by
  induction xs generalizing g with
  | nil => simp only [wedge]; grind
  | cons y ys ih =>
    rw [wedge,wedge,wedge,ih]
    grind

theorem Form.vanish {rows : List (Fin n)} {f : Col F n → F} (h : Form rows f)
    (xs : List (Col F n)) : wedge f (det rows) xs = 0 := by
  induction h with
  | proj i hi => exact row_repeat rows i hi xs
  | zero => exact wedge_zero _ _ _ (fun _ _ => rfl)
  | @mul f t _ ih =>
    have z := wedge_left f (fun _ => 0) t (det rows) xs
    rw [ih,wedge_zero (fun _ => 0) _ _ (fun _ _ => rfl)] at z
    simpa only [show ∀ t : F, t - 0 = t by intro t; grind,Semiring.mul_zero] using z
  | @sub f g _ _ ih ik =>
    have z := wedge_left f g 1 (det rows) xs
    rw [ih,ik] at z
    simpa only [Semiring.one_mul,show (0:F) - 0 = 0 by grind] using z

theorem pair_front (rows : List (Fin n)) (x y : Col F n) (L R : List (Col F n)) :
    det rows (L ++ x::y::R) = det rows (x::y::(L ++ R)) := by
  suffices ∀ P : List (Col F n), det rows (P ++ L ++ x::y::R) =
      det rows (P ++ x::y::(L ++ R)) from this []
  induction L with
  | nil => intro P; simp
  | cons w ws step =>
    intro P
    rw [show P ++ w :: ws = P ++ [w] ++ ws by simp,step,List.append_assoc,
      List.singleton_append,col_swap rows w x P,
      show P ++ x::w::y::(ws ++ R) = (P ++ [x]) ++ w::y::(ws ++ R) by simp,
      col_swap rows w y (P ++ [x]),AddCommGroup.neg_neg]
    simp

variable [LE F] [LT F] [LawfulOrderLT F] [IsLinearOrder F] [OrderedRing F]

theorem col_repeat (rows : List (Fin n)) (x : Col F n) (L R : List (Col F n))
    (h : x ∈ R) : det rows (L ++ x::R) = 0 := by
  induction R generalizing L with
  | nil => contradiction
  | cons y ys ih =>
    rcases List.mem_cons.mp h with rfl | t
    · have := col_swap rows x x L ys
      grind
    rw [col_swap]
    simpa only [List.append_assoc,List.singleton_append,AddCommGroup.neg_zero] using
      congrArg Neg.neg (ih (L ++ [y]) t)

theorem col_repeat_left (rows : List (Fin n)) (x : Col F n) (L R : List (Col F n))
    (h : x ∈ L) : det rows (L ++ x::R) = 0 := by
  obtain ⟨P,Q,e⟩ := List.append_of_mem h
  rw [e,List.append_assoc,List.cons_append]
  exact col_repeat _ _ _ _ (by simp)

def bracket (rows : List (Fin n)) (sgn : F) (L R : List (Col F n))
    (x y : Col F n) := sgn * det rows (L ++ x::y::R)

theorem plucker (rows : List (Fin n)) (sgn : F) (L R : List (Col F n)) :
    Plucker (bracket rows sgn L R) := by
  intro l i j r
  let g (x : Col F n) := det rows (l::x::(L ++ R))
  have lin : Form rows g := det_form rows [l] _
  have rel := lin.vanish (i::j::r::(L ++ R))
  have z (xs : List (Col F n) → F) : wedge g xs (L ++ R) = 0 :=
    wedge_zero _ _ _ (fun x hx => col_repeat _ _ [l] _ hx)
  simp only [wedge,z,g] at rel
  simp only [bracket,pair_front]
  grind

end EH26.Frame.Det48
