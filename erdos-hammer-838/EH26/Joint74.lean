module

public import EH26.Good74
public import EH26.Observe74

/-! Fill the free columns from the joint array of complete colors. Then
every generated value, at a canonical word or not, is the recipe of the
earlier stage applied to the joint array at the same complete colors. -/

@[expose] public section
noncomputable section
namespace EH26.Frame.Records74
open Std Lean.Grind Linear Trajectory Cert50 Truth67
open EH26.Sweep.Scalar EH26.Sweep.Scalar.Field.Uni R.Enum
open EH26.Sweep.Scalar.Field (Sign)
variable {a : Nat}

theorem bare_fixed (e : Expr a) (fixed : Original74.Fixed e) : bare e = e := by
  induction e with
  | empty | common => rfl
  | role => exact fixed.elim
  | sum e f he hf => rw [bare,he fixed.1,hf fixed.2]

theorem place_local (i : Nat) (e : Expr a) (own : Original74.Local e) :
    place i e = Observe74.shift i e := by
  induction e with
  | empty | common => rfl
  | role r j v => change r = 0 at own; subst r; rfl
  | sum e f he hf => rw [place,Observe74.shift,he own.1,hf own.2]

theorem gather_combo (es : List (Expr a)) (p : Row) : gather es p = Observe74.combo p es := by
  have scaled (m : Int) (e : Expr a) : scale (m : Rat) e = Observe74.scale m e := by
    induction e with
    | empty | common | role => rfl
    | sum e f he hf => rw [scale,Observe74.scale,he,hf]
  induction p generalizing es with
  | nil => cases es <;> rfl
  | cons m p ih =>
    cases es with
    | nil => rfl
    | cons e es => rw [gather,Observe74.combo,scaled,ih]

theorem scale_inv (n : Nat) (e : Expr a) :
    Observe74.scale (n+1 : Nat) (scale (((n+1 : Nat) : Rat)⁻¹) e) = e := by
  have nz : ((n+1 : Nat) : Rat) ≠ 0 :=
    Rat.ne_of_gt (Rat.natCast_pos.mpr (Nat.succ_pos _))
  have vec (v : List Rat) :
      (v.map (((n+1 : Nat) : Rat)⁻¹ * ·)).map ((((n+1 : Nat) : Int) : Rat) * ·) = v := by
    rw [List.map_map]
    conv => rhs; rw [← List.map_id v]
    apply List.map_congr_left
    intro q _
    simp only [Function.comp_apply,Rat.intCast_natCast,id]
    rw [← Rat.mul_assoc,Rat.mul_inv_cancel _ nz,Rat.one_mul]
  induction e with
  | empty => rfl
  | common j v => simp only [scale,Observe74.scale,vec]
  | role i j v => simp only [scale,Observe74.scale,vec]
  | sum e f he hf => rw [scale,Observe74.scale,he,hf]

variable {A B C : Type} [DecidableEq C] (m : Menu C a) (s : B → C)

/-- The columns of the earlier stage at each complete color. -/
def joint (b : B) : List (Expr a) := Truth67.slots m (some (s b))

theorem sources_joint (fixed : ∀ e ∈ m.common, Original74.Fixed e)
    (own : ∀ b, ∀ e ∈ Truth67.slots m (some b), Original74.Local e) (w : List B) :
    sources m.common (joint m s) w = m.common ++ Observe74.entries m 0 (w.map s) := by
  have tail (n : Nat) : ((List.finRange w.length).flatMap fun i =>
      (joint m s (w.get i)).map (place (n+i.val))) = Observe74.entries m n (w.map s) := by
    induction w generalizing n with
    | nil => rfl
    | cons b w ih =>
      change (List.finRange (w.length+1)).flatMap (fun i : Fin (w.length+1) =>
        (joint m s ((b::w).get i)).map (place (n+i.val))) = _
      rw [List.finRange_succ,List.flatMap_cons,List.map_cons,Observe74.entries,
        ← ih (n+1),List.flatMap_map]
      refine congr (congrArg _ ?_) ?_
      · exact List.map_congr_left fun e he => place_local _ e (own _ e he)
      · simp only [Fin.val_succ,Nat.add_assoc,Nat.add_comm 1]
        rfl
  unfold sources
  have t := tail 0
  simp only [Nat.zero_add] at t
  rw [t]
  congr 1
  conv => rhs; rw [← List.map_id m.common]
  exact List.map_congr_left fun e he => bare_fixed e (fixed e he)

variable (o : EH26.Sweep.Pivot.OrderTable (Order69.Label a)) {k d : Nat} (l : Block k d)
  (x : Matrix R k d) (h : R.Enum.Independent x l)

/-- **Incoming values at every word.** Read a word w of new records at the
complete colors s. The generated value, times its denominator, is the row
of the earlier recipe at the prior word, evaluated on the joint array at
those colors. No position needs to be a canonical extension. -/
theorem value (fixed : ∀ e ∈ m.common, Original74.Fixed e)
    (own : ∀ b, ∀ e ∈ Truth67.slots m (some b), Original74.Local e)
    (prior : B → A) (g : Graph A) (w : List B) (t : Term)
    (N : Nat) (ρ : Fin N → C) (is : List (Fin N)) (col : is.map ρ = w.map s) :
    (((g (w.map prior) t).2.1+1 : Nat) : Int) •
      Truth70.eval o l x h N (is.map Fin.val) (entry prior m.common (joint m s) g w t).2 =
    dot (g (w.map prior) t).2.2 (Array74.formal o l x h m N ρ is) := by
  rw [← Observe74.eval_scale,entry,scale_inv,gather_combo,sources_joint m s fixed own,← col]
  exact Observe74.eval_observed o l x h m fixed own N ρ is _

end EH26.Frame.Records74
