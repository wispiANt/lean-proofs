module

public import EH26.Profile50Coherent

/-! Concrete finite auxiliary tuple. The same order of addresses works
at every active site, with a separate copy of the initial cell. -/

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


def row (f : Bool → Nat → Code) (x z : Nat) : List Code :=
  (List.range x).map (f false) ++ (List.range z).map (f true)

def width (x z : Nat) (b : Bool) := if b then z else x

theorem row_mem (f : Bool → Nat → Code) (x z : Nat) (b : Bool) (k : Nat)
    (h : k < width x z b) : f b k ∈ row f x z := by
  cases b
  · exact List.mem_append_left _ (List.mem_map.mpr ⟨k,List.mem_range.mpr h,rfl⟩)
  exact List.mem_append_right _ (List.mem_map.mpr ⟨k,List.mem_range.mpr h,rfl⟩)

variable [DecidableEq B] [LE F] [LawfulOrderLT F] [IsLinearOrder F] [Lean.Grind.OrderedRing F]
  {iv : P.IVT F} {J : Window} {deg : Nat} {P : Placed s l c v iv J deg} (D : Ready P)


def left (samples : List Index) :=
  tidy (samples ++ P.N.r.colors.map D.blocks.plan.ref ++
    (positions D.V.s).filter (fun i => decide (D.V.start i)))

def right := tidy ((positions D.V.s).filter (fun i => decide (D.V.J.b < i)))

theorem legal (samples : List Index) (ok : ∀ i ∈ samples, D.blocks.plan.refs.In i) :
    Legal D (left D samples) (right D) := by
  refine ⟨tidy_inc _,tidy_inc _,?_,fun _ m =>
    of_decide_eq_true (List.mem_filter.mp (tidy_mem.mp m)).2⟩
  intro i m
  rcases List.mem_append.mp (tidy_mem.mp m) with a|a
  · apply Lean.Grind.Preorder.lt_trans _ D.blocks.plan.rb
    rcases List.mem_append.mp a with a|a
    · exact (ok i a).2
    obtain ⟨b,_,rfl⟩ := List.mem_map.mp a
    exact (D.blocks.plan.reference b).1.2
  exact Lean.Grind.Preorder.lt_trans (D.V.early i (of_decide_eq_true (List.mem_filter.mp a).2)) D.blocks.plan.bIn.1

def common (samples : List Index) (fixed : List (Nat × Nat)) :=
  fixed.map (fun a => Code.base a.1 a.2) ++
  (left D samples).flatMap (fun i => row (Code.left i) (cells s).length l.width) ++
  (right D).flatMap (fun i => (List.range (cells s).length).map (Code.right i))

def store (init : Bool) :=
  (template D).flatMap (fun i => row (Code.block init i) (cells s).length l.width)

def packet (samples : List Index) (fixed : List (Nat × Nat)) :=
  common D samples fixed ++ store D true ++ store D false

theorem packet_valid (samples : List Index) (fixed : List (Nat × Nat)) :
    ∀ a ∈ packet D samples fixed, Supported D (left D samples) (right D) a := by
  have blk (b : Bool) (a : Code) (m : a ∈ store D b) :
      Supported D (left D samples) (right D) a := by
    obtain ⟨i,hi,u⟩ := List.mem_flatMap.mp m
    rcases List.mem_append.mp u with u|u <;> obtain ⟨_,_,rfl⟩ := List.mem_map.mp u <;> exact hi
  intro a m
  rcases List.mem_append.mp m with m|m
  · rcases List.mem_append.mp m with m|m
    · rcases List.mem_append.mp m with m|m
      · rcases List.mem_append.mp m with m|m
        · obtain ⟨_,_,rfl⟩ := List.mem_map.mp m
          trivial
        obtain ⟨i,hi,u⟩ := List.mem_flatMap.mp m
        rcases List.mem_append.mp u with u|u <;> obtain ⟨_,_,rfl⟩ := List.mem_map.mp u <;> exact hi
      obtain ⟨i,hi,u⟩ := List.mem_flatMap.mp m
      obtain ⟨_,_,rfl⟩ := List.mem_map.mp u
      exact hi
    exact blk true a m
  exact blk false a m

theorem profile (h : Profile (.play s l) T c v) (samples : List Index)
    (ok : ∀ i ∈ samples, D.blocks.plan.refs.In i) (fixed : List (Nat × Nat)) :
    Profile (.play s (det l (packet D samples fixed).length)) (fun _ _ => False)
      (l.prior ∘ colors D) (tape D (packet D samples fixed)) :=
  coherent D h (legal D samples ok) _ (packet_valid D samples fixed)

end EH26.Frame.Profile50
