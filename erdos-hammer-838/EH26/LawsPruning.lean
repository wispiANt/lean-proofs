module

public import EH26.LawsStop
public import EH26.ParamPrune

/-! Old and new pruning on the very same empirical population.
Path and tree tests are the remaining deletion inputs. -/

@[expose] public section
namespace EH26.Laws.Source
open Erdos838.Core Erdos838.Extraction EH25.Geo Registers Registers.Process Cells.Grid
open EH25.Opt (cap)
variable {X : Type} {k d K S C : Nat} {ρ : Rat}
    (s : Source X k d) (w : s.Sample)

structure Checks (K S C : Nat) where
  path : Tests (Grid X)
  single : path.Valid (empirical (s.mixed w).ys (s.mixed w).pos)
  budget : path.budget ≤ Param.trunc (cap k) s.F.q d + (C:Rat)/logL d
  discard : Tests (Law (Grid X))
  failures : discard.Valid (s.tree w (s.mixed w) true).trees
  small : discard.budget ≤ (C:Rat)/logL d +
    (C:Rat)*(vectors (cap k) d*Geo.Words.Game.Marker.precision (scale K (cap k) S d))

variable (l : Tape X k d K S) (p : 0 < ρ) (b : s.Checks w K S C)

def pruning (p : 0 < ρ) : Pruning (Grid X) where
  xs := (s.mixed w).ys
  pos := (s.mixed w).pos
  old := s.questions w (s.mixed w) false
  fresh := s.questions w (s.mixed w) true
  B := cap k
  fewOld := s.few w _ false
  fewFresh := s.few w _ true
  ρ := ρ
  δ := (logL d:Rat)⁻¹
  new_nn := Rat.le_of_lt p
  old_nn := Rat.le_of_lt (Rat.inv_pos.mpr (Param.lpos d))
  segments := (List.range S).map (s.segment w l)
  chronological := by
    intro u hu
    obtain ⟨t,_,rfl⟩ := List.mem_map.mp hu
    exact nested ..
  covered := by
    intro u hu z _
    obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hu
    exact List.mem_range.mpr (l.bound (List.mem_range.mp ht) z.1.1)
  paths := b.path
  single := b.single
  discard := b.discard
  failures := b.failures

theorem cheap : Param.Cheap (s.pruning w l b p) (cap k) S C K s.F.q d ρ where
  leaves := Nat.le_refl _
  threshold := Rat.le_refl
  old := by
    change (logL d:Rat)⁻¹*logL d ≤ 1
    rw [Rat.inv_mul_cancel _ (Rat.ne_of_gt (Param.lpos d))]
    exact Rat.le_refl
  stopped := s.segment_bound w l
  paths := b.budget
  discards := b.small

def space : Space (s.ledger w) (s.pruning w l b p) s.F.q where
  positive := s.positive w
  many := s.F.many
  grid_eq := rfl
  shared := by
    apply (s.script w (s.mixed w) true).separates
    intro i hi x hx y hy e _
    have u := ((s.names w _ true i hy hx).mp e).2
    have a : x.1 ∈ w.xs := ((s.mixed w).valid _ hx).1
    have g : y.1 ∈ w.xs := ((s.mixed w).valid _ hy).1
    apply Subtype.ext
    change (s.cls w x.1).val = (s.cls w y.1).val
    rw [s.class_eq w a,s.class_eq w g]
    exact s.entry_eq w true hi a g u.symm

end EH26.Laws.Source
