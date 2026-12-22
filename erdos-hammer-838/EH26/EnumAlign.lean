module

public import EH26.EnumBasis

/-! Symbolic anchor and proportionality tests, with positive denominators. -/

@[expose] public section
namespace EH26.Sweep.Scalar.Field.Uni.R.Enum
open Std Lean.Grind

open Flags
open scoped Classical
variable {k d : Nat} {L : Type} (l : Block k d)
variable (m : Matrix R k d) (h : Independent m l)

noncomputable def direction := (basis m l h).directions

def anyOf {A : Type} (xs : List A) (f : A → Sentence) :=
  Sentence.neg (.all xs (fun a => .neg (f a)))

theorem anyOf_iff {A : Type} (xs : List A) (f : A → Sentence) (e : Env R) :
    (anyOf xs f).holds (ops R) e ↔ ∃ a ∈ xs, (f a).holds (ops R) e := by
  simp only [anyOf,Sentence.holds,Sentence.all_iff]
  exact ⟨fun t => Classical.byContradiction (fun z => t (fun a w r => z ⟨a,w,r⟩)),
    fun ⟨a,u,v⟩ t => t a u v⟩

def pairTerm (v w : Vec l.length) : Term × Int :=
  let p := linear l v l.length
  let q := linear l w l.length
  (.mul p.1 q.1,p.2*q.2)

theorem pair_pos (v w : Vec l.length) : 0 < cast (pairTerm l v w).2 := by
  rw [pairTerm,cast_mul]; exact mul_pos (linear_pos ..) (linear_pos ..)

theorem pair_value (v w : Vec l.length) :
    (pairTerm l v w).1.eval (ops R) (envM m) =
      value m l v * value m l w * cast (pairTerm l v w).2 := by
  rw [pairTerm,Term.eval,linear_eq,linear_eq,cast_mul]
  unfold value; change _ * _ * (_ * _) = _; grind

def aligned (v w : Vec l.length) := Sentence.less (.int 0) (pairTerm l v w).1
def ratio (a b v w : Vec l.length) :=
  let p := pairTerm l v b
  let q := pairTerm l w a
  Sentence.equal (.mul p.1 (.int q.2)) (.mul q.1 (.int p.2))

theorem ratio_iff (a b v w : Vec l.length) :
    (ratio l a b v w).holds (ops R) (envM m) ↔
    (direction l m h).same a b v w = true := by
  rw [ratio,Sentence.holds,Term.eval,Term.eval,Term.eval,Term.eval,pair_value,pair_value]
  let p := cast (pairTerm l v b).2
  let q := cast (pairTerm l w a).2
  have z : 0 < p*q := mul_pos (pair_pos ..) (pair_pos ..)
  let x := value m l v * value m l b
  let y := value m l w * value m l a
  change x * p * q = y * q * p ↔ decide (x=y) = true
  rw [decide_eq_true_eq]
  constructor
  · intro u
    have e : (x-y)*(p*q) = 0 := by grind
    have := (Lean.Grind.Field.of_mul_eq_zero e).resolve_right (by grind)
    grind
  · intro u; grind

theorem aligned_iff (v w : Vec l.length) :
    (aligned l v w).holds (ops R) (envM m) ↔
    (direction l m h).sign v ≠ none ∧ (direction l m h).sign v = (direction l m h).sign w := by
  rw [aligned,Sentence.holds,Term.eval,pair_value]
  let x := value m l v
  let y := value m l w
  let p := cast (pairTerm l v w).2
  have z : 0 < p := pair_pos ..
  change 0 < x*y*p ↔ sgn x ≠ none ∧ sgn x = sgn y
  constructor
  · intro r
    have k : 0 < x*y := by
      by_cases b : x*y ≤ 0
      · have := OrderedRing.mul_le_mul_of_nonneg_right b (show 0 ≤ p by grind)
        rw [Semiring.zero_mul] at this; grind
      · grind
    rcases LinearOrder.trichotomy x 0 with a|a|a
    · have b : y < 0 := by
        rcases LinearOrder.trichotomy y 0 with b|b|b
        · exact b
        · rw [b,Semiring.mul_zero] at k; grind
        · have := OrderedRing.mul_neg_of_neg_of_pos a b; grind
      rw [sgn_neg a,sgn_neg b]; simp
    · rw [a,Semiring.zero_mul] at k; grind
    · have b : 0 < y := by
        rcases LinearOrder.trichotomy y 0 with b|b|b
        · have := OrderedRing.mul_neg_of_pos_of_neg a b; grind
        · rw [b,Semiring.mul_zero] at k; grind
        · exact b
      rw [sgn_pos a,sgn_pos b]; simp
  · rintro ⟨r,s⟩
    rcases sgn_cases r s with ⟨a,b⟩|⟨a,b⟩
    · exact mul_pos (mul_pos a b) z
    · exact mul_pos (OrderedRing.mul_pos_of_neg_of_neg a b) z

def align (a b : L) (gs : List (Col L (Fin l.length))) :=
  anyOf (Directions.candidates gs) fun z =>
    .both (aligned l (z a) (z b)) (.all gs fun v => ratio l (z a) (z b) (v a) (v b))

theorem align_iff (a b : L) (gs : List (Col L (Fin l.length))) :
    (align l a b gs).holds (ops R) (envM m) ↔
    (direction l m h).align a b gs = true := by
  simp only [align,anyOf_iff,Sentence.holds,aligned_iff l m h,Sentence.all_iff,ratio_iff l m h,
    Directions.align,List.any_eq_true,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true]

end EH26.Sweep.Scalar.Field.Uni.R.Enum
