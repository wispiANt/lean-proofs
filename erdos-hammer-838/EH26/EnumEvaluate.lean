module

public import EH26.EnumPivot

/-! Evaluate the compiled sign tree in an algebraic matrix directly.
No extra quantifier block is needed to bind the generator or the matrix. -/

@[expose] public section
namespace EH26.Sweep.Scalar.Field.Uni.R.Enum
open Std Lean.Grind

open Tree
abbrev Frac := Z × Int
variable {k d n : Nat}

def expr (v : Matrix (Vec n) k d) : Term → Frac
  | .int b => ([b],1)
  | .var a i j =>
    if a = 0 then
      if hi : i < k then
        if hj : j < d then clear n (v ⟨i,hi⟩ ⟨j,hj⟩) else ([],1)
      else ([],1)
    else ([],1)
  | .add p q =>
    let r := expr v p
    let t := expr v q
    (zadd (zscale t.2 r.1) (zscale r.2 t.1),r.2*t.2)
  | .mul p q =>
    let r := expr v p
    let t := expr v q
    (zmul r.1 t.1,r.2*t.2)

def Represents (x y : R) (f : Frac) := 0 < cast f.2 ∧ val f.1 x = y * cast f.2
theorem represents_zero (x : R) : Represents x 0 ([],1) :=
  ⟨by rw [cast_one]; exact pos_one,by rw [nil,Semiring.zero_mul]⟩

theorem expr_eq (x : R) (v : Matrix (Vec n) k d) (s : Term) :
    Represents x (s.eval (ops R) (envM (decodeMatrix x v))) (expr v s) := by
  induction s with
  | int b =>
    change Represents x (cast b) ([b],1)
    exact ⟨by rw [cast_one]; exact pos_one,by rw [cons,nil,cast_one]; grind⟩
  | var a i j =>
    cases a with
    | zero =>
      simp only [expr,if_true,Term.eval,envM,extend]
      split
      · split
        · exact ⟨clear_pos ..,clear_eq ..⟩
        · exact represents_zero _
      · exact represents_zero _
    | succ l => rw [expr,if_neg (by omega)]; exact represents_zero _
  | add p q ih jh =>
    rw [expr,Term.eval]
    refine ⟨by rw [cast_mul]; exact mul_pos ih.1 jh.1,?_⟩
    rw [add_val,scale_val,scale_val,ih.2,jh.2,cast_mul]
    change _ = (_ + _) * _
    grind
  | mul p q ih jh =>
    rw [expr,Term.eval]
    refine ⟨by rw [cast_mul]; exact mul_pos ih.1 jh.1,?_⟩
    rw [mul_val,ih.2,jh.2,cast_mul]
    change _ = (_ * _) * _
    grind

def inspect (i : Isolator) (v : Matrix (Vec n) k d) : Tree Bool → Bool
  | .leaf b => b
  | .ask s f => inspect i v (f (Sign.ofInt (i.query4 (expr v s).1)))

theorem inspect_eq {i : Isolator} {x : R} (h : i.unique = true) (a : i.accept x)
    (v : Matrix (Vec n) k d) (t : Tree Bool) :
    inspect i v t = run library.laws.toGround (envM (decodeMatrix x v)) t := by
  induction t with
  | leaf b => rfl
  | ask s f ih =>
    obtain ⟨p,e⟩ := expr_eq x v s
    rw [inspect,run_ask,Isolator.query_sign h a]
    unfold val at e
    rw [e,sign_mul_pos _ p]
    exact ih _

def evaluate (p : Sentence) (ls : List (Block k d)) (g : Generator)
    (v : Matrix (Vec g.dim) k d) :=
  g.check && ls.all (linearCheck v) && inspect g.iso v (compile p)

theorem evaluate_eq (p : Sentence) (ls : List (Block k d)) (g : Generator)
    (v : Matrix (Vec g.dim) k d) :
    evaluate p ls g v = probe p ls g v := by
  by_cases h : g.check = true
  · obtain ⟨x,a⟩ := Generator.sound h
    apply Bool.eq_iff_iff.mpr
    have u := g.iso.unique_iff.mpr ⟨x,a.1⟩
    simp only [evaluate,h,Bool.and_eq_true,true_and,List.all_eq_true,
      linearCheck_iff a,inspect_eq u ((a.1 x).mpr rfl),compile_iff,
      probe_iff h a,Meets,envM,and_comm]
  · have z := Bool.eq_false_iff.mpr h
    simp [evaluate,probe,z]

end EH26.Sweep.Scalar.Field.Uni.R.Enum
