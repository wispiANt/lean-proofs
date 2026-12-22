module

public import EH26.TranslateMachine

/-! Table66.checked requires each new alphabet to be listed without repetition.
The compiler fixes these lists, so no choice of packet could repair a failure.
They never repeat a letter. -/

@[expose] public section
namespace EH26.Geo.Words.Game.Translate.Script
open EH26.Trajectory EH26.Sweep EH25.SweepOrder EH25.SweepCodes EH25.Opt
open Trajectory.VisitTree (paths)

def Distinct : {A : Type} → Schedule A → Prop
  | _, .start => True
  | _, .play s l => Distinct s ∧ l.new.Nodup

theorem product_nodup {X Y : Type} {l : List X} {m : List Y} (h : l.Nodup) (k : m.Nodup) :
    (EH25.SweepCodes.product l m).Nodup := by
  refine List.pairwise_flatMap.mpr ⟨fun a _ => List.pairwise_map.mpr ?_,?_⟩
  · exact k.imp fun ne eq => ne (congrArg Prod.snd eq)
  · refine h.imp fun ne x hx y hy eq => ?_
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp hx
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp hy
    exact ne (congrArg Prod.fst eq)

theorem finRange_nodup (n : Nat) : (List.finRange n).Nodup :=
  List.pairwise_iff_getElem.mpr fun i j hi hj lt eq => by
    simp [Fin.ext_iff] at eq
    omega

theorem paths_nodup {B : Type} (e : Enum B) (h : e.list.Nodup) :
    ∀ n, (paths e n).list.Nodup
  | 0 => by change [()].Nodup; simp
  | n+1 => product_nodup h (paths_nodup e h n)

variable {u : Family} (t : OptionTable u)

theorem finish_distinct (ks : List Nat) : ∀ {L : Type} (m : Machine u L),
    m.letters.list.Nodup → Distinct m.sched →
    (finish t m ks).machine.letters.list.Nodup ∧ Distinct (finish t m ks).machine.sched := by
  induction ks with
  | nil => exact fun _ h k => ⟨h,k⟩
  | cons k ks ih =>
    intro L m h d
    have next := product_nodup h (paths_nodup (alphabet u) (finRange_nodup _)
      (members (nodes u) (chrono t) k).length)
    exact ih (m.step t k) next ⟨d,next⟩

theorem distinct : Distinct (compile t).machine.schedule := by
  obtain ⟨h,d⟩ := finish_distinct t (List.range (nodes u).length) (initial u)
    (by simp [initial]) trivial
  exact ⟨d,h⟩

end EH26.Geo.Words.Game.Translate.Script
