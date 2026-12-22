module

public import EH26.UniCertificate

/-! Reading an arbitrary univariate decision tree at an isolated root.
The weighted Sturm query returns four times the sign there. -/

@[expose] public section
namespace EH26.Sweep.Scalar.Field.Uni.R
open Tree Poly Moments

theorem Isolator.query_sign {i : Isolator} (hi : i.unique = true) {x : R} (hx : i.accept x)
    (q : List Int) : Sign.ofInt (i.query4 q) = sign (polynomial q x) := by
  have eq (xs : List R) (m : ∀ y ∈ xs, polynomial i.coeff y = 0) :
      total library.laws.toGround (q.map (ops R).int) (specialize (ops R) zeroEnv i.tests) xs =
      sg (polynomial q x) * total library.laws.toGround [(ops R).int 1]
        (specialize (ops R) zeroEnv i.tests) xs := by
    induction xs with
    | nil => simp [total]
    | cons y xs ih =>
      rw [total,total,ih (fun z k => m z (List.mem_cons_of_mem _ k)),i.weight_eq,
        eval_scalar library.laws.toRing,library.laws.sign]
      change sg (polynomial q y) * _ + _ = _ * (1 * _ + _)
      split
      · rename_i t
        have := Isolator.single hi (x:=y) ⟨t.1,t.2,m y List.mem_cons_self⟩ hx
        subst y; grind
      · grind
  have k : i.count4 = 4 := of_decide_eq_true hi
  rw [i.query_eq,eq _ (fun y m => ((P.mem _ _).mp m).2),← i.count_eq,k,sg]
  cases sign (polynomial q x) <;> rfl

end EH26.Sweep.Scalar.Field.Uni.R
