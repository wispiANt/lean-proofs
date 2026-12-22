module

public import EH26.Logic51

/-! Fold the two interleaved field contexts back into a single
parameter environment behind the tuple of free variables. The tuple
length is fixed. All out-of-range coordinates still read zero. -/

@[expose] public section
noncomputable section
namespace EH26.Frame.Local51
open Std Cells Cell48 Natural Logic51 Trajectory
open EH26.Sweep.Scalar EH26.Sweep.Scalar.Field.Uni

abbrev Point (K : Type) (n : Nat) := {y : List K // y.length = n}

variable {K : Type} [Lean.Grind.Field K] [LT K] [LE K] [LawfulOrderLT K]
  [IsLinearOrder K] [Lean.Grind.OrderedRing K] {n : Nat} {C : Params K}

def context (y : Point K n) := binders (fun _ _ _ => 0) y.val

omit [LE K] [LawfulOrderLT K] [IsLinearOrder K] [Lean.Grind.OrderedRing K] in
theorem context_entry (y : Point K n) (j : Nat) :
    context y j 0 0 = y.val[j]?.getD 0 := by
  by_cases h : j < y.val.length
  · exact coord _ _ _ h
  have k := read_tail (fun _ _ _ => 0) y.val (j-y.val.length)
  rw [show y.val.length + (j-y.val.length) = j by omega] at k
  rw [context,k,List.getElem?_eq_none (Nat.le_of_not_gt h)]
  rfl

theorem input_tuple (C : Params K) (n : Nat) :
    Tuple C context (fun y : Point K n => y.val) n := by
  refine ⟨fun y => y.property,fun j => ?_⟩
  obtain ⟨p,k⟩ := Graph.term (context (K:=K) (n:=n)) (.var j 0 0)
  refine ⟨fun _ _ _ => 0,fun _ => 0,.pure (Valued.renameS left p),
    fun _ _ _ => C.zero,fun y => ?_⟩
  change y.2 = y.1.val[j]?.getD 0 ↔ _
  rw [← context_entry]
  exact (k _ _).symm.trans (Valued.renameS_iff
    (first (push context y) (fun _ _ _ => 0)) p).symm

theorem Def.fields {R : List K → Prop}
    (h : Def C context (fun y : Point K n => R y.val)) :
    ∃ (e : Env K) (u : Nat → Group K) (φ : Valued.Formula),
      (∀ d i j, C.ok (e d i j)) ∧
      ∀ y, y.length = n → (R y ↔ φ.holds (Natural.value K) (binders e y) u) := by
  obtain ⟨e,u,φ,a,b⟩ := h
  refine ⟨padding e,u,Valued.rename (unpack n) id φ,?_,?_⟩
  · intro d i j
    cases d with
    | zero => exact C.zero
    | succ d => exact a d i j
  intro y len
  have k := unpack_reads e y
  rw [len] at k
  exact (b ⟨y,len⟩).trans
    (Valued.rename_iff (Natural.value K) k (Valued.Reads.id u) φ).symm

open Gap45 Min47 Place49 Sweep49
attribute [local instance] Model.field Model.le Model.lt Model.law Model.linear Model.ordered
variable {A B F : Type} [DecidableEq B] [Lean.Grind.Field F] [LT F] [LE F]
  [LawfulOrderLT F] [IsLinearOrder F] [Lean.Grind.OrderedRing F]
  {s : Schedule A} {l : Round A B} {c : Index → B} {v : Index → Tape F}
  {iv : P.IVT F} {J : Window} {deg : Nat} {P : Placed s l c v iv J deg}

theorem Def.expressed (D : Ready P) (f : Map P.N.F K) (i : Index) {R : List K → Prop}
    (h : Def C context (fun y : Point K P.N.vs.length => R y.val))
    (inc : ∀ z, C.ok z → Cert50.available D f i z) : Cert50.Expressed D f i R := by
  obtain ⟨e,u,φ,m,k⟩ := h.fields
  exact ⟨e,u,φ,fun d j l => inc _ (m d j l),k⟩

end EH26.Frame.Local51
