module

public import EH26.Profile50Blocks

/-! One projection at the first selected active answer suffices to
compare *all* auxiliary tuples. Addresses refer only to raw positions
and fixed entries from the minimization. -/

@[expose] public section
noncomputable section
namespace EH26.Frame.Profile50
open Std Trajectory Gap45 Min47 Cells Place49 Sweep49 Cell48
open EH26.Sweep.Scalar EH26.Sweep.Scalar.Field.Uni
open EH25.SweepOnline (orient orient_map)
open Lean.Grind.Preorder (lt_trans)
open scoped Classical
attribute [local instance] Model.field Model.le Model.lt Model.law Model.linear Model.ordered
variable {A B F : Type} [Lean.Grind.Field F] [LT F] {s : Schedule A}
  {l : Round A B} {T : EndTest B} {c : Index → B} {v : Index → Tape F}


inductive Code where
  | base (i k : Nat)
  | left (i : Index) (z : Bool) (k : Nat)
  | right (i : Index) (k : Nat)
  | block (initial : Bool) (i : Index) (z : Bool) (k : Nat)

variable [DecidableEq B] [LE F] [LawfulOrderLT F] [IsLinearOrder F] [Lean.Grind.OrderedRing F]
  {iv : P.IVT F} {J : Window} {deg : Nat} {P : Placed s l c v iv J deg} (D : Ready P)

def atRow (i : Index) (z : Bool) (k : Nat) := if z then P.N.r.Z i k else P.N.r.X i k

def entry (a : Index) : Code → P.N.F
  | .base i k => P.N.r.base i k
  | .left i z k => atRow (P:=P) i z k
  | .right i k => P.N.r.X i k
  | .block init i z k =>
    atRow (P:=P) ((D.blocks.rename (if init then none else some a)).toFun i) z k

def Supported (L R : List Index) : Code → Prop
  | .base _ _ => True
  | .left i _ _ => i ∈ L
  | .right i _ => i ∈ R
  | .block _ i _ _ => i ∈ template D

def word (cs : List Code) (i : Index) : Tape P.N.F :=
  push (fun k => (cs.map (entry D i))[k]?.getD 0) (restore s (P.N.r.X (D.blocks.plan.visit i)))

theorem entry_visible {is js L R : List Index} (len : is.length = js.length)
    {i j : Index} (m : (i,j) ∈ is.zip js) {zs xs : List (Index × Index)}
    (pastMem : (past D L is).zip (past D L js) ⊆ zs) (rightMem : R.zip R ⊆ xs)
    {a : Code} (ha : Supported D L R a) : Visible P.N.r zs xs (entry D i a) (entry D j a) := by
  have lp : (blocks D is).length = (blocks D js).length :=
    by simpa using congrArg List.length (blocks_color D len)
  rw [past,past,List.zip_append (by simp [lp]),List.zip_append rfl] at pastMem
  have both {u v : Index} (h : (u,v) ∈ zs) (z : Bool) (k : Nat) :
      Visible P.N.r zs xs (atRow (P:=P) u z k) (atRow (P:=P) v z k) := by
    cases z
    · exact .X (List.mem_append_left _ h) k
    exact .Z h k
  cases a with
  | base u k => exact .base u k
  | left u z k =>
    exact both (pastMem (List.mem_append_left _ (List.mem_append_left _ (diag ha)))) z k
  | right u k => exact .X (List.mem_append_right _ (rightMem (diag ha))) k
  | block init u z k =>
    cases init
    · exact both (pastMem (List.mem_append_left _ (List.mem_append_right _
        (blocks_zip D len m ha)))) z k
    exact both (pastMem (List.mem_append_right _ (zipMap _ _ (diag ha)))) z k

theorem aligned {α : Type} {xs ys : List α} (len : xs.length = ys.length) (n : Nat) :
    (xs[n]? = none ∧ ys[n]? = none) ∨ ∃ i j, xs[n]? = some i ∧ ys[n]? = some j ∧
      (i,j) ∈ xs.zip ys := by
  by_cases h : n < xs.length
  · have v := List.getElem?_eq_getElem h
    have w := List.getElem?_eq_getElem (show n < ys.length by omega)
    exact .inr ⟨_,_,v,w,zipped v w⟩
  exact .inl ⟨List.getElem?_eq_none (by omega),List.getElem?_eq_none (by omega)⟩

theorem simultaneous (h : Profile (.play s l) T c v)
    {L R : List Index} (k : Legal D L R) (cs : List Code) (valid : ∀ a ∈ cs, Supported D L R a)
    {is js : List Index} (x : Increasing is) (y : Increasing js)
    (eq : is.map (l.prior ∘ P.N.r.color) = js.map (l.prior ∘ P.N.r.color)) :
    Same (read (is.map (word D cs))) (read (js.map (word D cs))) := by
  have len : is.length = js.length := by simpa using congrArg List.length eq
  cases is with
  | nil =>
    rw [List.length_eq_zero_iff.mp len.symm]
    exact fun _ => Iff.rfl
  | cons i is =>
    cases js with
    | nil => simp at len
    | cons j js =>
      let vs := D.blocks.plan.visit
      let ps := past D L (i::is)
      let qs := past D L (j::js)
      have le : is.length = js.length := Nat.succ.inj len
      have col : P.N.r.color ∘ vs = P.N.r.color := funext D.blocks.plan.label
      have z : (l.prior ∘ P.N.r.color) ∘ vs = l.prior ∘ P.N.r.color :=
        funext fun a => congrArg l.prior (D.blocks.plan.label a)
      have pastEq : ps.map P.N.r.color = qs.map P.N.r.color := by
        simp only [ps,qs,past,List.map_append,blocks_color D len]
      have pl : ps.length = qs.length := by simpa using congrArg List.length pastEq
      obtain ⟨now,later⟩ := List.cons.inj eq
      apply project h P ps (vs i) (is.map vs ++ R) qs (vs j) (js.map vs ++ R)
        (ordered_word D k x) (ordered_word D k y) pastEq
        (by rw [show P.N.r.color (vs i) = _ from D.blocks.plan.label i,
                show P.N.r.color (vs j) = _ from D.blocks.plan.label j]; exact now)
        (by simp only [List.map_append,List.map_map,z,later])
      intro d n r
      rw [List.zip_append pl,List.zip_append (by simpa using le)]
      rcases aligned len n with ⟨a,b⟩|⟨u,w,a,b,m⟩
      · simp only [Trajectory.read,List.getElem?_map,a,b,Option.map_none]
        exact .zero
      simp only [Trajectory.read,List.getElem?_map,a,b,Option.map_some]
      cases d with
      | zero =>
        simp only [word,push,List.getElem?_map]
        cases t : cs[r]? with
        | none => exact .zero
        | some q =>
          exact entry_visible D len m (fun _ => List.mem_append_left _)
            (fun _ => List.mem_append_right _) (valid q (List.mem_of_getElem? t))
      | succ d =>
        simp only [word,push,restore]
        split
        · apply Visible.X
          rcases List.mem_cons.mp m with m|m
          · cases m
            exact List.mem_append_left _ (List.mem_append_right _ (.head _))
          exact List.mem_append_right _ (List.mem_append_left _ (zipMap _ _ m))
        exact .zero

end EH26.Frame.Profile50
