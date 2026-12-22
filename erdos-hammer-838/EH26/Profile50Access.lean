module

public import EH26.Profile50Packet

/-! The coordinate names are uniform in the active visit. One and the
same slot of W reads the corresponding local parameter at every site.
Out-of-range coordinates use the zero padding of W. -/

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

variable [DecidableEq B] [LE F] [LawfulOrderLT F] [IsLinearOrder F] [Lean.Grind.OrderedRing F]
  {iv : P.IVT F} {J : Window} {deg : Nat} {P : Placed s l c v iv J deg} (D : Ready P)

variable (samples : List Index) (fixed : List (Nat × Nat))

def allowed (zone : Option Bool) : Option Code → Prop
  | some (.block b _ _ _) => zone = some b
  | _ => True

variable {zone : Option Bool}

def Stored (zone : Option Bool) (f : Index → P.N.F) :=
  ∃ k : Nat, allowed zone (packet D samples fixed)[k]? ∧ ∀ a, word D (packet D samples fixed) a 0 k = f a

theorem stored_code (c : Code) (m : c ∈ packet D samples fixed)
    (u : allowed zone (some c)) :
    Stored D samples fixed zone (fun i => entry D i c) := by
  obtain ⟨k,t⟩ := List.getElem?_of_mem m
  exact ⟨k,by rw [t]; exact u,fun i => by simp [word,push,t]⟩

theorem stored_common (c : Code) (m : c ∈ common D samples fixed) :
    Stored D samples fixed zone (fun i => entry D i c) := by
  apply stored_code D samples fixed c (List.mem_append_left _ (List.mem_append_left _ m))
  rcases List.mem_append.mp m with m|m
  · rcases List.mem_append.mp m with m|m
    · obtain ⟨_,_,rfl⟩ := List.mem_map.mp m
      trivial
    obtain ⟨_,_,u⟩ := List.mem_flatMap.mp m
    rcases List.mem_append.mp u with u|u <;> obtain ⟨_,_,rfl⟩ := List.mem_map.mp u <;> trivial
  obtain ⟨_,_,u⟩ := List.mem_flatMap.mp m
  obtain ⟨_,_,rfl⟩ := List.mem_map.mp u
  trivial

theorem stored_base {i k : Nat} (m : (i,k) ∈ fixed) :
    Stored D samples fixed zone (fun _ => P.N.r.base i k) :=
  stored_common D samples fixed (.base i k) (List.mem_append_left _ (List.mem_append_left _
    (List.mem_map.mpr ⟨_,m,rfl⟩)))

theorem stored_zero : Stored D samples fixed zone (fun _ => 0) :=
  ⟨(packet D samples fixed).length,by simp [allowed],fun _ => by simp [word,push]⟩

theorem padded (h : Profile (.play s l) T c v) (i : Index) (b : Bool) (k : Nat)
    (n : width (cells s).length l.width b ≤ k) : atRow (P:=P) i b k = 0 := by
  obtain ⟨j,t,_,x,z,_⟩ := Review49.Placed.source P
  cases b with
  | false =>
    change P.N.r.X i k = 0
    rw [x]
    change (cells s).length ≤ k at n
    simp [input,flat,List.getElem?_eq_none n,Review49.map_zero]
  | true =>
    change P.N.r.Z i k = 0
    rw [z]
    exact (congrArg j.map ((h.typed _).2 k n)).trans (Review49.map_zero j)

theorem stored_left (h : Profile (.play s l) T c v) {i : Index} (m : i ∈ left D samples)
    (z : Bool) (k : Nat) : Stored D samples fixed zone (fun _ => atRow (P:=P) i z k) := by
  by_cases r : k < width (cells s).length l.width z
  · exact stored_common D samples fixed (.left i z k) (List.mem_append_left _
      (List.mem_append_right _ (List.mem_flatMap.mpr ⟨_,m,row_mem _ _ _ _ _ r⟩)))
  simp only [padded (P:=P) h i z k (Nat.le_of_not_lt r)]
  exact stored_zero D samples fixed

theorem stored_sample (h : Profile (.play s l) T c v) {i : Index} (m : i ∈ samples)
    (z : Bool) (k : Nat) : Stored D samples fixed zone (fun _ => atRow (P:=P) i z k) :=
  stored_left D samples fixed h
    (tidy_mem.mpr (List.mem_append_left _ (List.mem_append_left _ m))) z k

theorem stored_ref (h : Profile (.play s l) T c v) (b : B) (z : Bool) (k : Nat) :
    Stored D samples fixed zone (fun _ => atRow (P:=P) (D.blocks.plan.ref b) z k) :=
  stored_left D samples fixed h (tidy_mem.mpr (List.mem_append_left _ (List.mem_append_right _
    (List.mem_map.mpr ⟨b,P.N.good.full b,rfl⟩)))) z k

theorem stored_basisX (h : Profile (.play s l) T c v) {i : Index} (m : i ∈ positions D.V.s)
    (k : Nat) : Stored D samples fixed zone (fun _ => P.N.r.X i k) := by
  rcases D.V.avoid _ m with e|e
  · exact stored_left D samples fixed h (i:=i) (tidy_mem.mpr (List.mem_append_right _
      (List.mem_filter.mpr ⟨m,decide_eq_true e⟩))) false k
  by_cases r : k < (cells s).length
  · have loc : i ∈ right D := tidy_mem.mpr (List.mem_filter.mpr ⟨m,decide_eq_true e⟩)
    exact stored_common D samples fixed (.right i k) (List.mem_append_right _
      (List.mem_flatMap.mpr ⟨_,loc,List.mem_map.mpr ⟨k,List.mem_range.mpr r,rfl⟩⟩))
  have pad : P.N.r.X i k = 0 := padded (P:=P) h i false k (Nat.le_of_not_lt r)
  rw [pad]
  exact stored_zero D samples fixed

theorem stored_basisZ (h : Profile (.play s l) T c v) {i : Index} (m : i ∈ D.V.s.zs)
    (k : Nat) : Stored D samples fixed zone (fun _ => P.N.r.Z i k) :=
  stored_left D samples fixed h (i:=i) (tidy_mem.mpr (List.mem_append_right _
    (List.mem_filter.mpr ⟨List.mem_append_right _ m,decide_eq_true (D.V.guard i m)⟩))) true k

theorem stored_block (h : Profile (.play s l) T c v) (init : Bool) {i : Index}
    (m : i ∈ positions D.blocks.template) (z : Bool) (k : Nat) :
    Stored D samples fixed (some init) (fun a =>
      atRow (P:=P) ((D.blocks.rename (if init then none else some a)).toFun i) z k) := by
  by_cases r : k < width (cells s).length l.width z
  · have block : Code.block init i z k ∈ store D init :=
      List.mem_flatMap.mpr ⟨i,tidy_mem.mpr m,row_mem _ _ _ _ _ r⟩
    refine stored_code D samples fixed (.block init i z k) ?_ rfl
    cases init
    · exact List.mem_append_right _ block
    exact List.mem_append_left _ (List.mem_append_right _ block)
  simp only [padded (P:=P) h _ z k (Nat.le_of_not_lt r)]
  exact stored_zero D samples fixed

end EH26.Frame.Profile50
