module

public import EH26.Seed71

/-! Clear the threshold denominator on each key and basis coordinate.
The finite equality transfers to every occurrence of the pattern. -/

@[expose] public section
namespace EH26.Frame.Seed71
open Std Lean.Grind Cert50 Trajectory Describe60 Chain65 Pass62 Report68 Truth67 Linear
open Sweep.Scalar Sweep.Scalar.Field.Uni R.Enum
open Sweep.Scalar.Field (Sign)
open scoped Classical
set_option maxHeartbeats 1200000
variable {A B : Type} [DecidableEq A] [DecidableEq B] {a k d m n : Nat}
  (o : Sweep.Pivot.OrderTable (Order69.Label a)) (valid : Truth70.Valid o)
  (C : Syntax60.Cert A B) (l : Block k d) (x : Matrix R k d) (h : Independent x l)
  (u : Truth67.Menu B a) (v : Truth67.Menu A a) (r : Recipe A)
local notation "M" => Formal Nat R
local notation "Col" => Truth64.Column (J:=Truth67.Key a) l

open Seed69 (same rows)

variable (div : Divisible M) (f : Fin m → Fin n) (inc : ∀ i j, i < j → f i < f j)
local notation "S" => symbols (basis x l h) (Order70.rankAt o f) (Order70.keys o m) (Order70.ordered o Sweep.Flags.rational valid f inc)

theorem sound (gs : List Col) (e : Expr a) (p : Threshold)
    (ok : same l m gs e p = true) :
    Truth70.eval o l x h n ((List.finRange m).map (fun i => (f i).val)) e =
      root div (gs.map (S).value) p := by
  let y := column l (List.finRange m) e
  let lhs := Sweep.Flags.mul (p.1+1 : Nat) y
  let rhs := Pivot54.combine gs p.2
  have eq (j : Truth67.Key a) (hj : j ∈ Order70.keys o m) : lhs j = rhs j := by
    funext i
    exact eq_of_beq (List.all_eq_true.mp (List.all_eq_true.mp ok j ((Order70.perm o m).mem_iff.mp hj)) i (Word53.listed i))
  have ev : (S).value lhs = (S).value rhs := by
    unfold Pivot58.Symbols.value aggregate

    let s := S
    suffices ∀ ts : List (Truth67.Key a), (∀ j ∈ ts, lhs j = rhs j) →
        aggregate ts (fun j => s.read j (lhs j)) = aggregate ts (fun j => s.read j (rhs j)) by
      apply this
      exact eq
    intro ts
    induction ts with
    | nil => intro; rfl
    | cons j ts ih =>
      intro sub
      simp only [aggregate,List.foldr_cons,sub j (.head _)]
      exact congrArg (_ + ·) (ih fun i hi => sub i (.tail _ hi))
  have mul : (p.1+1) • (S).value y = (p.1+1) • root div (gs.map (S).value) p := by
    rw [root_eq]
    exact ((S).side [y] |>.nat_mul (p.1+1) (.gen (.head _))).symm.trans
      (ev.trans (((S).side gs).combine_eq gs (fun _ hg => .gen hg) _))
  rw [← Truth70.restrict o l x h valid f inc]
  change (S).value y = _
  rcases LinearOrder.trichotomy ((S).value y) (root div (gs.map (S).value) p) with lt|e|gt
  · exact False.elim ((Preorder.lt_irrefl _) (mul ▸ (scale_lt p.1).mpr lt))
  · exact e
  · have t := (scale_lt p.1).mpr gt
    rw [mul] at t
    exact False.elim (Preorder.lt_irrefl _ t)

theorem liftRows (gs : List Col) (ps : Marks (Expr a)) (qs : Marks Threshold)
    (ok : rows l m gs ps qs = true) :
    remap (Truth70.eval o l x h n ((List.finRange m).map (fun i => (f i).val))) ps =
    remap (root div (gs.map (S).value)) qs := by
  induction ps generalizing qs with
  | nil => cases qs <;> simp_all [Seed69.rows,remap]
  | cons p ps ih =>
    cases qs with
    | nil => simp [Seed69.rows] at ok
    | cons q qs =>
      simp only [Seed69.rows,Bool.and_eq_true] at ok
      have eq := ih qs ok.2
      simp only [remap,List.map_cons,eq_of_beq ok.1.1,sound o valid l x h div f inc gs _ _ ok.1.2] at eq ⊢
      rw [eq]

end EH26.Frame.Seed71
