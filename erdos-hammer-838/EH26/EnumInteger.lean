module

public import EH26.SweepSearch
public import EH26.UniExtract

/-! Integral polynomial arithmetic for checking a proposed power basis. -/

@[expose] public section
namespace EH26.Sweep.Scalar.Field.Uni.R.Enum
open Std Lean.Grind

abbrev Z := List Int
abbrev zadd := Poly.add intOps
abbrev zscale := Poly.scale intOps
abbrev zmul := Poly.mul intOps
noncomputable abbrev cast (a : Int) := (ops R).int a
noncomputable abbrev val (p : Z) (x : R) := polynomial p x
def eval : Z → Int → Int
  | [], _ => 0
  | a::l, x => a + x * eval l x

theorem cast_mul (a b : Int) : cast (a*b) = cast a * cast b := Ring.intCast_mul ..
theorem cast_add (a b : Int) : cast (a+b) = cast a + cast b := Ring.intCast_add ..
@[simp] theorem cast_zero : cast 0 = 0 := Ring.intCast_zero
@[simp] theorem cast_one : cast 1 = 1 := Ring.intCast_one
theorem cast_neg (a : Int) : cast (-a) = -cast a := Ring.intCast_neg ..
theorem cast_inj {a b : Int} : cast a = cast b → a = b := by
  change rat (a:Rat) = rat (b:Rat) → _
  intro h
  have lt := lt_rat (a:Rat) (b:Rat)
  have gt := lt_rat (b:Rat) (a:Rat)
  have e : (a:Rat) = (b:Rat) := by grind
  exact Rat.intCast_inj.mp e

theorem cast_nz {a : Int} (h : a ≠ 0) : cast a ≠ 0 :=
  fun e => h (cast_inj (e.trans cast_zero.symm))

@[simp] theorem nil (x : R) : val [] x = 0 := ev_nil x
@[simp] theorem cons (a : Int) (p : Z) (x : R) :
    val (a::p) x = cast a + x * val p x := rfl

theorem at_int (p : Z) (x : Int) : val p (cast x) = cast (eval p x) := by
  induction p with
  | nil => simp [eval]
  | cons a p ih => rw [cons,eval,cast_add,cast_mul,ih]

theorem add_val (p q : Z) (x : R) : val (zadd p q) x = val p x + val q x := by
  induction p generalizing q with
  | nil => simp [zadd,Poly.add,AddCommMonoid.zero_add]
  | cons a p ih =>
    cases q with
    | nil => simp [zadd,Poly.add,Semiring.add_zero]
    | cons b q =>
      change val ((a+b)::zadd p q) x = _
      rw [cons,cons,cons,cast_add,ih]
      grind

theorem scale_val (a : Int) (p : Z) (x : R) : val (zscale a p) x = cast a * val p x := by
  induction p with
  | nil => simp [zscale,Poly.scale,Semiring.mul_zero]
  | cons b p ih =>
    change val ((a*b)::zscale a p) x = _
    rw [cons,cons,cast_mul,ih]
    grind

theorem mul_val (p q : Z) (x : R) : val (zmul p q) x = val p x * val q x := by
  induction p with
  | nil => simp [zmul,Poly.mul,Semiring.zero_mul]
  | cons a p ih =>
    change val (zadd (zscale a q) (0::zmul p q)) x = _
    rw [add_val,scale_val,cons,cons,cast_zero,ih]
    grind

theorem add_length (p q : Z) : (zadd p q).length = max p.length q.length := by
  induction p generalizing q with
  | nil => simp [zadd,Poly.add]
  | cons a p ih =>
    cases q with
    | nil => simp [zadd,Poly.add]
    | cons b q =>
      change ((a+b)::zadd p q).length = _
      simp only [List.length_cons,ih]; omega

theorem scale_length (a : Int) (p : Z) : (zscale a p).length = p.length :=
  List.length_map ..

theorem zero_iff (p : Z) : polynomial p = 0 ↔ ∀ a ∈ p, a = 0 := by
  induction p with
  | nil => exact ⟨by simp,fun _ => P.ext nil⟩
  | cons a p ih =>
    change P.H (cast a :: p.map cast) = 0 ↔ _
    rw [P.split_zero,List.forall_mem_cons,← ih]
    exact and_congr ⟨fun e => cast_inj (e.trans cast_zero.symm),by rintro rfl; exact cast_zero⟩ Iff.rfl

theorem parts {a b : Int} {p q : Z} (h : ∀ x, val (a::p) x = val (b::q) x) :
    a = b ∧ ∀ x, val p x = val q x := by
  have e : P.C (cast a) + P.X * polynomial p = P.C (cast b) + P.X * polynomial q :=
    P.ext h
  exact ⟨cast_inj (P.parts e).1,fun x => congrArg (fun f : P R => f x) (P.parts e).2⟩

end EH26.Sweep.Scalar.Field.Uni.R.Enum
