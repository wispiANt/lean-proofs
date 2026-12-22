module

public import EH26.ComputeExtract
public import EH26.TrajectoryTree

/-! Realizers written by hand: naturals and the recursors of propositions.
All others come from the extractor. -/

@[expose] public section
set_option linter.unusedVariables false
open EH26.ComputeMachine EH26.ComputeRelation EH26.ComputeExtract
namespace EH26

def RelOf.Nat : Val → Nat → Prop := RNat

def CodeOf.Nat.zero : Code := .leaf
theorem ProofOf.Nat.zero : ∀ e, Rz e CodeOf.Nat.zero (rel% _root_.Nat.zero) _root_.Nat.zero :=
  fun _ => ⟨_,.leaf,rfl⟩

def CodeOf.Nat.succ : Code := .lam (.node (.var 0) .leaf)
theorem ProofOf.Nat.succ : ∀ e, Rz e CodeOf.Nat.succ (rel% _root_.Nat.succ) _root_.Nat.succ := by
  intro e
  refine Rz.lam fun s a x h => ⟨_,.node (.var 0) .leaf,?_⟩
  cases h
  rfl

def CodeOf.Nat.rec : Code := .lam (.lam (.lam (.lam (.cse (.var 0) (.var 4)
  (.app (.app (.var 4) (.var 0)) (.app (.var 3) (.var 0)))))))
theorem ProofOf.Nat.rec : ∀ e, Rz e CodeOf.Nat.rec (rel% @_root_.Nat.rec.{u}) @_root_.Nat.rec.{u} := by
  intro e
  refine Rz.lamK fun s1 a1 M RM => ?_
  refine Rz.lam fun s2 a2 z hz => ?_
  refine Rz.lam fun s3 a3 f hf => ?_
  refine Rz.fix ?_
  intro a n h
  cases h
  induction n with
  | zero => exact ⟨a2,.onLeaf (.var 0) (.var 4),hz⟩
  | succ n ih =>
    obtain ⟨w,hw,rw⟩ := ih
    refine Rz.app (Ra:=RM n) (Rb:=fun _ => RM (n+1)) (f:=f n) (cf:=.app (.var 4) (.var 0)) ?_
      ⟨w,?_,rw⟩ |>.elim fun v ev r => ⟨v,.onNode (.var 0) ev,r⟩
    · exact Rz.app (Ra:=RNat) (Rb:=fun n => Fn (RM n) fun _ => RM (n+1)) (Rz.var 4 hf) (Rz.var 0 rfl)
    · exact .app (.var 3) (.var 0) hw

def CodeOf.Eq.rec : Code := .lam (.lam (.lam (.lam (.lam (.lam (.var 4))))))
theorem ProofOf.Eq.rec.{u,v} : ∀ e, Rz e CodeOf.Eq.rec (rel% @_root_.Eq.rec.{u,v}) @_root_.Eq.rec.{u,v} := by
  intro e
  refine Rz.lamK fun s1 a1 A RA => Rz.lam fun s2 a2 a ha => Rz.lamK fun s3 a3 M RM =>
    Rz.lam fun s4 a4 m hm => Rz.lam fun s5 a5 b hb => Rz.lam fun s6 a6 t ht => ?_
  cases t
  exact Rz.var 4 hm

def CodeOf.False.rec : Code := .lam (.lam .leaf)
theorem ProofOf.False.rec : ∀ e, Rz e CodeOf.False.rec (rel% @_root_.False.rec.{u}) @_root_.False.rec.{u} :=
  fun e => Rz.lamK fun s1 a1 M RM => Rz.lam fun s2 a2 t ht => t.elim

def CodeOf.WellFounded.fix : Code := .lam (.lam (.lam (.lam (.lam (.lam
  (.app (.app (.var 2) (.var 0)) (.lam (.lam (.app (.var 5) (.var 2))))))))))
theorem ProofOf.WellFounded.fix.{u,v} : ∀ e, Rz e CodeOf.WellFounded.fix
    (rel% @_root_.WellFounded.fix.{u,v}) @_root_.WellFounded.fix.{u,v} := by
  intro e
  refine Rz.lamK fun s1 a1 A RA => Rz.lamK fun s2 a2 C RC => Rz.lam fun s3 a3 r _ =>
    Rz.lam fun s4 a4 hwf _ => Rz.lam fun s5 a5 F hF => Rz.fix ?_
  intro a x h
  induction x using hwf.induction generalizing a with
  | _ x ih =>
    rw [_root_.WellFounded.fix_eq]
    refine Rz.app (Ra:=Fn RA fun y => Fn (Any (r y x)) fun _ => RC y) (Rb:=fun _ => RC x) (f:=F x)
      (cf:=.app (.var 2) (.var 0)) (Rz.app (Ra:=RA) (Rb:=fun x => Fn (Fn RA fun y =>
        Fn (Any (r y x)) fun _ => RC y) fun _ => RC x) (Rz.var 2 hF) (Rz.var 0 h)) ?_
    refine Rz.lam fun s7 a7 y hy => Rz.lam fun s8 a8 p _ => ?_
    exact Rz.self (.var 5) (Rz.var 2 hy) fun b hb => ih y p b hb

/-! Types defined by recursion on a natural number. -/
extract PUnit.unit Prod.mk Sum.inl Empty.rec

def RelOf.EH25.SweepOrder.Reply (B : Type) (RB : Val → B → Prop) (n : _root_.Nat) :
    Val → _root_.EH25.SweepOrder.Reply B n → Prop :=
  _root_.Nat.rec (motive:=fun n => Val → _root_.EH25.SweepOrder.Reply B n → Prop) RelOf.PUnit.{1}
    (fun n ih => RelOf.Prod.{0,0} B RB (_root_.EH25.SweepOrder.Reply B n) ih) n

def RelOf.EH26.Trajectory.VisitTree.node (B : Type) (RB : Val → B → Prop) (n : _root_.Nat) :
    Val → _root_.EH26.Trajectory.VisitTree.node B n → Prop :=
  _root_.Nat.rec (motive:=fun n => Val → _root_.EH26.Trajectory.VisitTree.node B n → Prop) RelOf.Empty
    (fun n ih => RelOf.Sum.{0,0} _root_.Unit RelOf.PUnit.{1} (B × _root_.EH26.Trajectory.VisitTree.node B n)
      (RelOf.Prod.{0,0} B RB (_root_.EH26.Trajectory.VisitTree.node B n) ih)) n

end EH26
