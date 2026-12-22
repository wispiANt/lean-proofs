module

public import EH26.Decode49Matrices

/-! Eliminate the uniquely named finite table from *any*
ordered-field query, even one involving profile rows. The defining
graphs see only the parameter tuple and the fixed data. -/

@[expose] public section
noncomputable section
namespace EH26.Frame.Seed48
open Std Trajectory Gap45 Min47 Cells EH26.Sweep.Scalar EH26.Sweep.Scalar.Field.Uni
variable {C F K : Type} [Lean.Grind.Field F] [LT F] [Lean.Grind.Field K] [LT K] {m : Nat}

def entryEnv (k : Fin m) : Env Term
  | 0,i,j => if i = 0 ∧ j = 0 then .var 0 0 k.val else .int 0
  | 1,i,j => .var 1 i j
  | 4,i,j => .var 4 i j
  | _,_,_ => .int 0

theorem entryEnv_ok (r : World C F) (vs : List F) (is : List Index) (a : Fin m → F)
    (k : Fin m) :
    Subst.Realizes (entryEnv k) (addRow (env r vs is) a) (Fiber.push (a k) (env r vs [])) := by
  intro d i j
  match d with
  | 0 =>
    by_cases h : i = 0 <;> by_cases t : j = 0 <;>
      simp [entryEnv,h,t,Term.eval,addRow,Fiber.push,extend,k.isLt]
  | 1 | 4 => rfl
  | 2 | 3 | _+5 => exact Subst.zero (F:=F)

def tableQuery (θ : Fin m → Sentence) (p : Sentence) : Sentence :=
  .ex 1 m (.both (every m fun i => Subst.apply (entryEnv i) (Fiber.uniqueTest (θ i)))
    (Subst.apply replace p))

theorem table_iff (r : World C F) (vs : List F) (is : List Index)
    (θ : Fin m → Sentence) (p : Sentence) :
    (tableQuery θ p).holds (ops F) (env r vs is) ↔
      ∃ a : Fin m → F, (∀ i, Fiber.Unique (θ i) (env r vs []) (a i)) ∧
        p.holds (ops F) (env r (List.ofFn a) is) := by
  rw [tableQuery,Sentence.one_row]
  apply exists_congr
  intro a
  rw [Sentence.holds,every_ok]
  refine and_congr ?_ (Subst.holds (newRow r vs is a) p)
  apply forall_congr'
  intro i
  exact (Subst.holds (entryEnv_ok r vs is a i) _).trans (Fiber.unique_ok _ _ _)

theorem table_ok {r : World C F} {vs : List F} (is : List Index)
    {θ : Fin m → Sentence} {a : Fin m → F}
    (ha : ∀ i, Fiber.Unique (θ i) (env r vs []) (a i)) (p : Sentence) :
    (tableQuery θ p).holds (ops F) (env r vs is) ↔ p.holds (ops F) (env r (List.ofFn a) is) := by
  rw [table_iff]
  constructor
  · rintro ⟨b,h,u⟩
    have eq : b = a := funext fun i => (ha i _).mp ((h i _).mpr rfl)
    rwa [eq] at u
  exact fun h => ⟨a,ha,h⟩

/-- Indiscernibility by color survives decoding, with the table and
all fixed parameters held constant. -/
theorem table_same {r : World C F} {vs : List F} (good : Good r vs)
    {θ : Fin m → Sentence} {a : Fin m → F}
    (ha : ∀ i, Fiber.Unique (θ i) (env r vs []) (a i))
    (is js : List Index) (hi : Increasing is) (hj : Increasing js)
    (eq : is.map r.color = js.map r.color) :
    Same (env r (List.ofFn a) is) (env r (List.ofFn a) js) :=
  fun p => (table_ok is ha p).symm.trans ((good.same is js hi hj eq _).trans (table_ok js ha p))

/-- Change fields and parameters while retaining the same table formulas. -/
theorem table_transfer {r : World C F} {vs : List F} {s : World C K} {ws : List K}
    {θ : Fin m → Sentence} {a : Fin m → F} {b : Fin m → K}
    (ha : ∀ i, Fiber.Unique (θ i) (env r vs []) (a i))
    (hb : ∀ i, Fiber.Unique (θ i) (env s ws []) (b i))
    (is js : List Index)
    (agree : ∀ p : Sentence, p.holds (ops F) (env r vs is) ↔ p.holds (ops K) (env s ws js))
    (p : Sentence) :
    p.holds (ops F) (env r (List.ofFn a) is) ↔ p.holds (ops K) (env s (List.ofFn b) js) :=
  (table_ok is ha p).symm.trans ((agree _).trans (table_ok js hb p))

end EH26.Frame.Seed48
