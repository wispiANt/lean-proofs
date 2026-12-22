module

public import EH26.Decode49Table

/-! On the full interpretation of a copied cell, transfer
every ordered-field query in Y with completed rows before the reserve.
This applies to arbitrary new points in an extension. -/

@[expose] public section
noncomputable section
namespace EH26.Frame.Cell48
open Std Trajectory Gap45 Min47 Cells EH26.Sweep.Scalar EH26.Sweep.Scalar.Field.Uni
attribute [local instance] Model.field Model.le Model.lt Model.law Model.linear Model.ordered
variable {C F K : Type} [Lean.Grind.Field F] [LT F] [Lean.Grind.Field K] [LT K]

/-- Reconstitute the free row from the scalar binders of a cell query. -/
def freeRow (n : Nat) : Env Term
  | 0,_,j => if j < n then .var j 0 0 else .int 0
  | d+1,i,j => .var (n+(d+1)) i j

theorem freeRow_ok (r : World C F) (is : List Index) (ws : List F) :
    Subst.Realizes (freeRow ws.length) (binders (env r [] is) ws) (env r ws is) := by
  intro d i j
  cases d with
  | zero =>
    rw [freeRow]
    split
    · exact coord _ _ _ (by assumption)
    · rename_i h
      simp [Term.eval,Subst.zero,env,h]
  | succ d =>
    refine (shifted _ ws (d+1) i j).trans ?_
    match d with
    | 0 | 1 | 2 | _+3 => rfl

theorem map_empty (f : Map F K) (r : World C F) (is : List Index) :
    f.env (env r [] is) = env (transport f r []) [] is := by
  have z : f.map 0 = 0 := by simpa only [Subst.zero] using f.int 0
  funext d i j
  match d with
  | 0 => simp [Field.Embedding.env,env,z]
  | 1 | 2 => exact rows_map _ _ _ _ _
  | 3 => rfl
  | _+4 => exact z

variable {N : Model C} {E : Window} {s : Support} {p : Sentence} {bs : List (Band N.F)}
  (h : CopyAt N E s p bs) [LE K] [LawfulOrderLT K] [IsLinearOrder K]
  [Lean.Grind.OrderedRing K] (iv : P.IVT K) (f : Map N.F K)
  (ws : List K) (len : ws.length = N.vs.length) (point : test p (f.env (ctx N.r s)) ws)

include h iv len point

theorem CopyAt.transferQuery (is : List Index) (prev : ∀ i ∈ is, i ≤ E.a) (q : Sentence)
    (actual : q.holds (ops N.F) (env N.r N.vs is)) :
    q.holds (ops K) (env (transport f N.r []) ws is) := by
  let cut := fun i : Index => i ≤ E.a
  let u := env N.r [] is
  let v := Subst.apply (freeRow N.vs.length) q
  have zero : cutField N.r cut 0 := by
    simpa only [Subst.zero] using!
      (Field47.closed (Field47.raw N.r.X N.r.Z N.r.base cut)).int 0
  have all (d i j : Nat) : cutField N.r cut (u d i j) := by
    match d with
    | 0 => simpa [u,env] using zero
    | 1 =>
      simp only [u,env,Data.rows]
      split
      · exact Field47.mem (.inr (.inl ⟨_,j,rfl⟩))
      · exact zero
    | 2 =>
      simp only [u,env,Data.rows]
      split
      · rename_i a ha
        exact Field47.mem (.inr (.inr ⟨a,prev a (List.mem_of_getElem? ha),j,rfl⟩))
      · exact zero
    | 3 => exact Field47.mem (.inl ⟨i,j,rfl⟩)
    | _+4 => exact zero
  have truth : test v u N.vs := (Subst.holds (freeRow_ok _ _ _) q).mpr actual
  have imp : Imp N.vs.length p v (ctx N.r s) u := fun xs k t =>
    h.forces cut (fun _ a => a) _ (language_env _ u all v) truth xs ((h.rep.2.2 xs k).mpr t)
  have moved := (map_imp N.iv iv f _ _ _ _ _).mpr imp ws len point
  unfold u v at moved
  rw [map_empty,← len] at moved
  exact (Subst.holds (freeRow_ok _ _ _) q).mp moved

theorem CopyAt.agree (is : List Index) (prev : ∀ i ∈ is, i ≤ E.a) (q : Sentence) :
    q.holds (ops N.F) (env N.r N.vs is) ↔ q.holds (ops K) (env (transport f N.r []) ws is) := by
  refine ⟨h.transferQuery iv f ws len point is prev q,fun t => ?_⟩
  exact Classical.byContradiction fun u =>
    h.transferQuery iv f ws len point is prev (.neg q) u t

end EH26.Frame.Cell48
