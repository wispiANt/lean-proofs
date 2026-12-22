module

public import EH26.Raw50

/-! Tests on normalized inverse columns are field tests on
the table and fixed raw references. In particular every polynomial
coefficient has constant sign, including the zero case. -/

@[expose] public section
noncomputable section
namespace EH26.Frame.Coeff50
open Std Trajectory Gap45 Min47 Cell48 Place49 Seed48 Sweep49 Review49
open EH26.Sweep.Scalar EH26.Sweep.Scalar.Field.Uni
attribute [local instance] Model.field Model.le Model.lt Model.law Model.linear Model.ordered
variable {C K : Type} [Lean.Grind.Field K] [LT K] {n m : Nat}

structure Entry (L : Layout C n m) where
  b : C
  i : Fin n
  j : Fin (L.dim b)

variable {L : Layout C n m} (ref : C → Index) (names : List C) (all : ∀ b, b ∈ names)

def Entry.get (e : Entry L) (r : World C K) (a : Fin m → K) :=
  scaleCols (divisors (data r) L a ref e.b) (L.readB e.b a) e.i e.j

def Entry.term (e : Entry L) (k : Nat) :=
  Term.mul (Layout.entry (L.B e.b e.i e.j)) (L.U e.b k e.j)

theorem named (e : Entry L) (r : World C K) (a : Fin m → K) (k : Nat)
    (hk : names[k]? = some e.b) :
    (e.term k).eval (ops K) (env r (List.ofFn a) (names.map ref)) = e.get ref r a := by
  have h : (names.map ref)[k]? = some (ref e.b) := by simp [hk]
  change (Layout.entry _).eval (ops K) (env (world (data r) r.goals) (List.ofFn a) (names.map ref)) *
    (L.U e.b k e.j).eval (ops K) (env (world (data r) r.goals) (List.ofFn a) (names.map ref)) = _
  rw [Layout.entry_ok,L.U_ok _ _ _ _ _ _ _ h]
  rfl

def entries (p : Env (Entry L)) (r : World C K) (a : Fin m → K) : Env K :=
  fun u i j => (p u i j).get ref r a

include all in
theorem transfer {N : Model C} {E : Window} {f : Map N.F K}
    {a : Fin m → N.F} {a' : Fin m → K} (t : TableType N E f a a')
    (prev : ∀ b, ref b ≤ E.a) (p : Env (Entry L)) (q : Sentence) :
    q.holds (ops N.F) (entries ref p N.r a) ↔
      q.holds (ops K) (entries ref p (transport f N.r []) a') := by
  obtain ⟨k,h⟩ := Classical.axiomOfChoice (fun b => List.getElem?_of_mem (all b))
  let g : Env Term := fun u i j => (p u i j).term (k (p u i j).b)
  have earlier : ∀ i ∈ names.map ref, i ≤ E.a := by
    intro i hi
    obtain ⟨b,_,rfl⟩ := List.mem_map.mp hi
    exact prev b
  have src : Subst.Realizes g (env N.r (List.ofFn a) (names.map ref)) (entries ref p N.r a) :=
    fun u i j => named ref names (p u i j) _ _ _ (h _)
  have dst : Subst.Realizes g (env (transport f N.r []) (List.ofFn a') (names.map ref))
      (entries ref p (transport f N.r []) a') :=
    fun u i j => named ref names (p u i j) _ _ _ (h _)
  exact (Subst.holds src q).symm.trans ((t _ earlier _).trans (Subst.holds dst q))

variable {A B F : Type} [DecidableEq B] [Lean.Grind.Field F] [LT F] [LE F]
  [LawfulOrderLT F] [IsLinearOrder F] [Lean.Grind.OrderedRing F]
  {s : Schedule A} {l : Round A B} {c : Index → B} {v : Index → Tape F}
  {iv : P.IVT F} {J : Window} {deg : Nat} {P : Placed s l c v iv J deg}

theorem decoded (D : Ready P) (f : Map P.N.F K) (k : Option Index) (ys : List K)
    (dec : D.Decoded f k ys) :
    ∃ a : Fin P.m → K,
      (∀ i, Cells.Fiber.Unique (D.θ i) (env (transport f P.N.r []) ys []) (a i)) ∧
      ∀ (p : Env (Entry P.layout)) (q : Sentence),
        q.holds (ops P.N.F) (entries D.blocks.plan.ref p P.N.r D.a) ↔
        q.holds (ops K) (entries D.blocks.plan.ref p (transport f P.N.r []) a) := by
  obtain ⟨a,u,t,_⟩ := dec
  exact ⟨a,u,transfer D.blocks.plan.ref l.new l.allB t
    (fun b => Std.le_trans
      (Lean.Grind.Preorder.le_of_lt (front_ref D b).2) (front_before D k))⟩

end EH26.Frame.Coeff50
