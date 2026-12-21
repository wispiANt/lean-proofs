module

public import BM.Indices
public import BM.Statement
public import EH26.UniIsolate

@[expose] public section

/-! Rational input syntax. Denominators are positive by the invariant
of Lean's Rat. Clear denominators independently at each atom. -/
namespace BM.Rational
open EH26.Sweep.Scalar EH26.Sweep.Scalar.Field.Uni
open Lean.Grind
variable {k d : Nat}

noncomputable def Poly.eval (xs : List (Point d)) : Poly k d → R
  | .rat q => R.rat q
  | .coord i j => (xs[i.val]?.getD (fun _ => 0)) j
  | .add a b => a.eval xs + b.eval xs
  | .mul a b => a.eval xs * b.eval xs

def Formula.eval (xs : List (Point d)) : Formula k d → Prop
  | .eq a b => a.eval xs = b.eval xs
  | .lt a b => a.eval xs < b.eval xs
  | .le a b => a.eval xs ≤ b.eval xs
  | .neg p => ¬ p.eval xs
  | .both p q => p.eval xs ∧ q.eval xs
  | .either p q => p.eval xs ∨ q.eval xs

def Input.isES (a : Input) :=
  ∀ n : Nat, ∃ N : Nat, ∀ xs : List (Point a.dim), xs.length = N →
    ∃ is : List (Fin xs.length), is.Pairwise (· < ·) ∧ is.length = n ∧
      ∃ p ∈ a.family, ∀ js : List (Fin (is.map xs.get).length),
        js.Pairwise (· < ·) → js.length = p.arity →
          p.body.eval (js.map (is.map xs.get).get)

noncomputable def den (n : Nat) := (ops R).int n

theorem den_mul (m n : Nat) : den (m*n) = den m * den n := by
  change R.rat ((m*n : Nat) : Rat) = R.rat (m:Rat) * R.rat (n:Rat)
  rw [Rat.natCast_mul,R.mul_rat]

theorem Poly.correct (xs : List (Point d)) (a : Poly k d) :
    0 < den a.clear.2 ∧ a.clear.1.eval xs = a.eval xs * den a.clear.2 := by
  induction a with
  | rat q => exact ⟨R.rat_den q,(R.rat_num q).symm⟩
  | coord i j =>
    refine ⟨R.pos_one,?_⟩
    exact (Semiring.mul_one _).symm
  | add a b ha hb =>
    simp only [clear,eval,BM.Poly.eval,den_mul]
    refine ⟨R.mul_pos ha.1 hb.1,?_⟩
    change a.clear.1.eval xs * den b.clear.2 + b.clear.1.eval xs * den a.clear.2 = _
    rw [ha.2,hb.2]
    grind
  | mul a b ha hb =>
    simp only [clear,eval,BM.Poly.eval,den_mul]
    refine ⟨R.mul_pos ha.1 hb.1,?_⟩
    change a.clear.1.eval xs * b.clear.1.eval xs = _
    rw [ha.2,hb.2]
    grind

theorem Poly.cross_eval (xs : List (Point d)) (a b : Poly k d) :
    (a.cross b).eval xs = a.eval xs * (den a.clear.2 * den b.clear.2) := by
  change a.clear.1.eval xs * den b.clear.2 = _
  rw [(a.correct xs).2,Semiring.mul_assoc]

theorem Poly.cross_lt (xs : List (Point d)) (a b : Poly k d) :
    (a.cross b).eval xs < (b.cross a).eval xs ↔ a.eval xs < b.eval xs := by
  rw [cross_eval,cross_eval,CommSemiring.mul_comm (den b.clear.2) (den a.clear.2)]
  have pos := R.mul_pos (a.correct xs).1 (b.correct xs).1
  refine ⟨fun h => ?_,fun h => OrderedRing.mul_lt_mul_of_pos_right h pos⟩
  by_cases rev : b.eval xs ≤ a.eval xs
  · have := OrderedRing.mul_le_mul_of_nonneg_right rev (show 0 ≤ den a.clear.2 * den b.clear.2 by grind)
    grind
  grind

theorem Poly.cross_eq (xs : List (Point d)) (a b : Poly k d) :
    (a.cross b).eval xs = (b.cross a).eval xs ↔ a.eval xs = b.eval xs := by
  have := cross_lt xs a b
  have := cross_lt xs b a
  grind

theorem Formula.correct (xs : List (Point d)) (p : Formula k d) :
    p.clear.eval xs ↔ p.eval xs := by
  induction p <;> simp_all only [clear,eval,BM.Formula.eval,Poly.cross_eq,Poly.cross_lt] <;> grind

theorem Input.correct (a : Input) : BM.Original a.clear ↔ a.isES := by
  simp only [BM.Original,clear,isES]
  apply forall_congr'
  intro n
  apply exists_congr
  intro N
  apply forall_congr'
  intro xs
  apply imp_congr_right
  intro _
  apply exists_congr
  intro is
  refine and_congr_right fun _ => and_congr_right fun _ => ?_
  constructor
  · rintro ⟨q,hq,ev⟩
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hq
    exact ⟨p,hp,fun js hj len => (p.body.correct _).mp (ev js hj len)⟩
  · rintro ⟨p,hp,ev⟩
    exact ⟨p.clear,List.mem_map.mpr ⟨p,hp,rfl⟩,fun js hj len => (p.body.correct _).mpr (ev js hj len)⟩

end BM.Rational
