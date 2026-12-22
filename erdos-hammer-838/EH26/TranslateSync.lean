module

public import EH26.TranslatePull

/-! Use the legal path chosen by the receiving compiler as a raw answer
in the sending compiler. This synchronizes the saved symbolic expressions
even when the two compilers choose different fallback paths. -/

@[expose] public section
noncomputable section
namespace EH26.Geo.Words.Game.Translate.Script
open EH26.Trajectory EH26.Sweep EH26.Sweep.Scalar
open EH25.SweepOrder EH25.SweepCodes EH25.Opt
open Trajectory.VisitTree (node paths cells)
open Field.Uni (R)
variable {u : Family}

variable {L K F : Type} [Lean.Grind.Field F] [LT F]
    {m : Machine u L} {d : VisitTree.Board (rendering u) K}

structure Sync (F : Type) [Lean.Grind.Field F] [LT F] (m : Machine u L)
    (d : VisitTree.Board (rendering u) K) where
  f : L → K
  g : K → L
  pull : Pull F m.sched d.sched f
  push : Pull F d.sched m.sched g
  f_label : ∀ x, d.label (f x) = m.label x
  g_label : ∀ y, m.label (g y) = d.label y
  f_text : ∀ x z, d.text (f x) z = m.text x z
  g_text : ∀ y z, m.text (g y) z = d.text y z

def start (u : Family) (l : Label u) (F : Type) [Lean.Grind.Field F] [LT F] :
    Sync F (initial u) (VisitTree.first (rendering u) l) :=
  ⟨id,id,⟨fun _ h => h,fun _ _ _ => trivial⟩,⟨fun _ h => h,fun _ _ _ => trivial⟩,
    fun _ => rfl,fun _ => rfl,fun _ _ => rfl,fun _ _ => rfl⟩

namespace Sync
variable (s : Sync F m d) (l : Label u) (xs : List (Node u)) (back : Bool)

def toOld (b : Out L xs) : Out K xs := (s.f b.1,m.used l xs b)
def toNew (b : Out K xs) : Out L xs := (s.g b.1,d.path l xs b)

theorem f_path (b : Out L xs) : d.path l xs (s.toOld l xs b) = m.used l xs b := by
  unfold VisitTree.Board.path
  apply VisitTree.legal_eq
  change ((localGame u).game l).allowed xs (d.label (s.f b.1)) (m.used l xs b)
  rw [s.f_label]
  exact norm_ok _ _ _ _

theorem g_path (b : Out K xs) : m.used l xs (s.toNew l xs b) = d.path l xs b := by
  unfold Machine.used
  apply norm_eq
  change ((localGame u).game l).allowed xs (m.label (s.g b.1)) (d.path l xs b)
  rw [s.g_label]
  exact VisitTree.allowed _ _ _ _ _

def after : Sync F (m.after l xs back) (d.after l xs back) where
  f := s.toOld l xs
  g := s.toNew l xs
  pull := s.pull.step _ (fun _ => rfl) rfl rfl
  push := s.push.step _ (fun _ => rfl) rfl rfl
  f_label b := by
    change VisitTree.advance ((localGame u).game l) xs (d.label (s.f b.1))
      (d.path l xs (s.toOld l xs b)) = advance l xs (m.label b.1) (m.used l xs b)
    rw [s.f_path,s.f_label,advance_eq]
  g_label b := by
    change advance l xs (m.label (s.g b.1)) (m.used l xs (s.toNew l xs b)) =
      VisitTree.advance ((localGame u).game l) xs (d.label b.1) (d.path l xs b)
    rw [s.g_path,s.g_label,advance_eq]
  f_text b z := by
    change VisitTree.symbolic (rendering u) l xs (d.label (s.f b.1))
      (d.text (s.f b.1) (tail z)) (VisitTree.Board.table (alphabet u) xs.length (dim u) (z 0))
      (d.path l xs (s.toOld l xs b)) =
      symbolic xs (m.text b.1 (tail z)) (atNode xs.length (z 0)) (m.used l xs b)
    rw [s.f_path,s.f_text,atNode_eq,symbolic_eq l xs (d.label (s.f b.1))]
  g_text b z := by
    change symbolic xs (m.text (s.g b.1) (tail z)) (atNode xs.length (z 0))
      (m.used l xs (s.toNew l xs b)) =
      VisitTree.symbolic (rendering u) l xs (d.label b.1) (d.text b.1 (tail z))
        (VisitTree.Board.table (alphabet u) xs.length (dim u) (z 0)) (d.path l xs b)
    rw [s.g_path,s.g_text,atNode_eq,symbolic_eq l xs (d.label b.1)]

variable (t : OptionTable u)
theorem f_test (w : List L) (p : Sentence) (h : m.Test t w p) : d.Test t (w.map s.f) p := by
  cases h with
  | one x =>
    have e : d.single t (s.f x) = m.one t x := by
      rw [VisitTree.Board.single,VisitTree.Board.slot,s.f_label,s.f_text]
      rfl
    rw [← e]
    exact .one _
  | two x y => exact .two _ _

theorem g_test (w : List K) (p : Sentence) (h : d.Test t w p) : m.Test t (w.map s.g) p := by
  cases h with
  | one y =>
    have e : m.one t (s.g y) = d.single t y := by
      rw [Machine.one,s.g_label,s.g_text]
      rfl
    rw [← e]
    exact .one _
  | two x y => exact .two _ _

end Sync
end EH26.Geo.Words.Game.Translate.Script
