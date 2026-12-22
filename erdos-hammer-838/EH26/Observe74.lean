module

public import EH26.Array74

/-! Rows on several positions as reader expressions. A row over the
common tuple and the entries at a list of positions becomes one expression
with one role per position. Two expressions agree in the formal group at
one placement exactly when all their rational columns agree. -/

@[expose] public section
noncomputable section
namespace EH26.Frame.Observe74
open Std Lean.Grind Linear Group54 Describe60 Trajectory Joint55 Original74 Array74
open Sweep.Scalar Sweep.Scalar.Field.Uni
open R.Enum (Block basis)
open Truth67 (Expr Menu column)
open Order69 (Label)
open Order70 (keys)
open scoped Classical
variable {a : Nat}

/-- Move the entry's own position to role `i`. -/
def shift (i : Nat) : Expr a → Expr a
  | .empty => .empty
  | .common j v => .common j v
  | .role _ j v => .role i j v
  | .sum e f => .sum (shift i e) (shift i f)

def scale (m : Int) : Expr a → Expr a
  | .empty => .empty
  | .common j v => .common j (v.map ((m:Rat) * ·))
  | .role i j v => .role i j (v.map ((m:Rat) * ·))
  | .sum e f => .sum (scale m e) (scale m f)

def combo : Row → List (Expr a) → Expr a
  | m::p, e::es => .sum (scale m e) (combo p es)
  | _, _ => .empty

variable (o : Sweep.Pivot.OrderTable (Label a)) {k d : Nat} (l : Block k d)
  (x : Matrix R k d) (h : R.Enum.Independent x l)
local notation "ev" => Truth70.eval o l x h

theorem eval_shift (N i s : Nat) (is : List Nat) (hi : is[i]? = some s) (e : Expr a)
    (own : Original74.Local e) : ev N is (shift i e) = ev N [s] e := by
  induction e with
  | empty | common => rfl
  | role r j v =>
    change r = 0 at own
    subst r
    simp [shift,Truth70.eval,hi]
  | sum e f ih jh => rw [shift,Truth70.eval,Truth70.eval,ih own.1,jh own.2]

theorem value_scale (r : Nat) (m : Int) (v : List Rat) :
    Truth67.value l x h r (v.map ((m:Rat) * ·)) = m • Truth67.value l x h r v := by
  unfold Truth67.value
  rw [← single_int,int_mul]
  apply congrArg
  change R.Enum.value x l _ = R.rat m * R.Enum.value x l _
  rw [← R.Enum.value_scale]
  apply congrArg
  funext i
  simp only [List.getElem?_map,Sweep.Flags.times]
  cases v[i.val]? <;> simp

theorem eval_scale (N : Nat) (is : List Nat) (m : Int) (e : Expr a) :
    ev N is (scale m e) = m • ev N is e := by
  induction e with
  | empty => exact (IntModule.zsmul_zero _).symm
  | common j v => exact value_scale l x h _ m v
  | role i j v =>
    rw [scale,Truth70.eval,Truth70.eval]
    cases is[i]? with
    | none => exact (IntModule.zsmul_zero _).symm
    | some u => exact value_scale l x h _ m v
  | sum e f ih jh => rw [scale,Truth70.eval,Truth70.eval,ih,jh,IntModule.zsmul_add]

theorem eval_combo (N : Nat) (is : List Nat) (p : Row) (es : List (Expr a)) :
    ev N is (combo p es) = dot p (es.map (ev N is)) := by
  induction p generalizing es with
  | nil => cases es <;> rfl
  | cons m p ih =>
    cases es with
    | nil => rfl
    | cons e es => rw [combo,Truth70.eval,eval_scale,ih,List.map_cons,dot]

variable {C : Type} [DecidableEq C] (m : Menu C a)

/-- The entries of a color word, one role per position. -/
def entries : Nat → List C → List (Expr a)
  | _, [] => []
  | i, b::bs => (Truth67.slots m (some b)).map (shift i) ++ entries (i+1) bs

def observed (bs : List C) (p : Row) : Expr a := combo p (m.common ++ entries m 0 bs)

/-- One expression per color word reads the row at **every** placement of
that word, inside words of every length. -/
theorem eval_observed (fixed : ∀ e ∈ m.common, Original74.Fixed e)
    (own : ∀ b, ∀ e ∈ Truth67.slots m (some b), Original74.Local e)
    (N : Nat) (ρ : Fin N → C) (is : List (Fin N)) (p : Row) :
    ev N (is.map Fin.val) (observed m (is.map ρ) p) = dot p (formal o l x h m N ρ is) := by
  have tail (js : List (Fin N)) (pre : List Nat) :
      (entries m pre.length (js.map ρ)).map (ev N (pre ++ js.map Fin.val)) =
        js.flatMap fun i => (Truth67.slots m (some (ρ i))).map (ev N [i.val]) := by
    induction js generalizing pre with
    | nil => rfl
    | cons j js ih =>
      have t := ih (pre ++ [j.val])
      rw [List.length_append,List.length_singleton,List.append_assoc] at t
      simp only [List.map_cons,entries,List.map_append,List.flatMap_cons]
      refine congr (congrArg _ ?_) t
      rw [List.map_map]
      exact List.map_congr_left fun e he =>
        eval_shift o l x h N pre.length j.val _ (by simp) e (own _ e he)
  rw [observed,eval_combo,List.map_append]
  have t := tail is []
  simp only [List.length_nil,List.nil_append] at t
  rw [t]
  apply congrArg (fun ys => dot p (ys ++ _))
  exact List.map_congr_left fun e he => eval_fixed o l x h e (fixed e he) N _ _

end EH26.Frame.Observe74
