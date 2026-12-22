module

public import EH26.Cert50Extend
public import EH26.Option50Words

/-! The auxiliary profile carries identical observations under the
two embeddings witnessing a pivot comparison. This includes all local
blocks and the entire initial block. -/

@[expose] public section
noncomputable section
namespace EH26.Frame.Option50
open Std Trajectory Gap45 Min47 Cell48 Cells Place49 Sweep49
open EH26.Sweep.Scalar EH26.Sweep.Scalar.Field.Uni
open Lean.Grind.Preorder
attribute [local instance] Model.field Model.le Model.lt Model.law Model.linear Model.ordered
variable {A B F : Type} [DecidableEq B] [Lean.Grind.Field F] [LT F] [LE F]
  [LawfulOrderLT F] [IsLinearOrder F] [Lean.Grind.OrderedRing F]
  {s : Schedule A} {l : Round A B} {T : EndTest B} {c : Index → B} {v : Index → Tape F}
  {iv : P.IVT F} {J : Window} {deg : Nat} {P : Placed s l c v iv J deg}

variable {K : Type} [Lean.Grind.Field K] [LT K] [LE K] [LawfulOrderLT K]
  [IsLinearOrder K] [Lean.Grind.OrderedRing K]

variable {V : Type} [Lean.Grind.Field V] [LT V] [LE V] [LawfulOrderLT V]
  [IsLinearOrder V] [Lean.Grind.OrderedRing V]

open Cert50

structure Comparison (D : Ready P) (L R xs ys : List Index) (i : Index) (b : B)
    (f φ : Map P.N.F K) (g h : Map K V) : Prop where
  legal : Profile50.Legal D L R
  len : xs.length = ys.length
  shift : Shift D i b f φ
  paired : Align D (expanded D L R xs (altered D i b))
    (expanded D L R ys D.blocks.plan.visit) (chainMap φ g) (chainMap f h)

namespace Comparison
variable {D : Ready P} {L R xs ys : List Index} {i : Index} {b : B}
  {f φ : Map P.N.F K} {g h : Map K V} (m : Comparison D L R xs ys i b f φ g h)
include m
omit [LE K] [LawfulOrderLT K] [IsLinearOrder K] [Lean.Grind.OrderedRing K]
  [LE V] [LawfulOrderLT V] [IsLinearOrder V] [Lean.Grind.OrderedRing V]

theorem fixed {x y : P.N.F}
    (a : Profile50.Visible P.N.r ((Profile50.past D L xs).zip (Profile50.past D L ys))
      (R.zip R) x y) : g.map (f.map x) = h.map (f.map y) := by
  have prev {u v} (z : (u,v) ∈ (Profile50.past D L xs).zip (Profile50.past D L ys)) :
      u ≤ (D.blocks.plan.slot i).a := by
    obtain ⟨_,w,_⟩ := Profile50.lookup z
    exact Std.le_of_lt (Lean.Grind.Preorder.lt_trans (left D m.legal xs (List.mem_of_getElem? w))
      (D.blocks.plan.localSlot i).1)
  cases a with
  | zero => simp only [Review49.map_zero]
  | base t k => exact (congrArg g.map (m.shift.base t k).symm).trans (m.paired.base t k)
  | X z k =>
    rcases List.mem_append.mp z with z|z
    · rw [← m.shift.X _ (.inl (prev z))]
      exact m.paired.X _ _ (by rw [past_zip D m.len]; exact List.mem_append_left _ z) k
    obtain ⟨_,w,_⟩ := Profile50.lookup z
    have r := m.legal.2.2.2 _ (List.mem_of_getElem? w)
    rw [← m.shift.X _ (.inr (Std.le_of_lt (Lean.Grind.Preorder.lt_trans
      ((D.blocks.plan.localSlot i).trans D.blocks.plan.aIn).2 r)))]
    exact m.paired.X _ _ (by rw [past_zip D m.len]
                             exact List.mem_append_right _ (List.mem_append_right _ z)) k
  | Z z k =>
    rw [← m.shift.Z _ (prev z)]
    exact m.paired.Z _ _ (by rw [past_zip D m.len]; exact List.mem_append_left _ z) k

theorem active {x y : Index} (a : (x,y) ∈ xs.zip ys) (k : Nat) :
    g.map (f.map (P.N.r.X (D.blocks.plan.visit x) k)) =
    h.map (f.map (P.N.r.X (D.blocks.plan.visit y) k)) := by
  have e : φ.map (P.N.r.X (altered D i b x) k) = f.map (P.N.r.X (D.blocks.plan.visit x) k) := by
    by_cases z : x = i
    · subst x
      rw [altered,if_pos rfl]
      exact m.shift.moveX _
    rw [altered,if_neg z]
    apply m.shift.X
    rcases Lean.Grind.LinearOrder.trichotomy x i with w|w|w
    · exact .inl (Std.le_of_lt (Lean.Grind.Preorder.lt_trans (D.blocks.plan.room x).2 (D.blocks.plan.forward x i w)))
    · contradiction
    exact .inr (Std.le_of_lt (Lean.Grind.Preorder.lt_trans (D.blocks.plan.forward i x w) (D.blocks.plan.room x).1))
  rw [← e]
  exact m.paired.X _ _ (by rw [past_zip D m.len]
                           exact List.mem_append_right _ (List.mem_append_left _
                             (Profile50.zipMap _ _ a))) k

theorem tapes (cs : List Profile50.Code) (valid : ∀ a ∈ cs, Profile50.Supported D L R a) :
    xs.map (copyTape g ∘ copyTape f ∘ Profile50.word D cs) =
    ys.map (copyTape h ∘ copyTape f ∘ Profile50.word D cs) := by
  apply List.ext_getElem
  · simp [m.len]
  intro n u v
  have z := Profile50.zipped (List.getElem?_eq_getElem (show n < xs.length by simpa using u))
    (List.getElem?_eq_getElem (show n < ys.length by simpa using v))
  rw [List.getElem_map,List.getElem_map]
  funext d k
  cases d with
  | zero =>
    simp only [Function.comp_apply,copyTape,Profile50.word,push,List.getElem?_map]
    cases e : cs[k]? with
    | none => simp [Review49.map_zero]
    | some a =>
      exact m.fixed (Profile50.entry_visible D m.len z (fun _ t => t) (fun _ t => t)
        (valid a (List.mem_of_getElem? e)))
  | succ d =>
    simp only [Function.comp_apply,copyTape,Profile50.word,push,Profile50.restore]
    split
    · exact m.active z _
    simp only [Review49.map_zero]

end Comparison

end EH26.Frame.Option50
