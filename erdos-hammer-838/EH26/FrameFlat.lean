module

public import EH26.FrameJoint

/-! Option lifting with only length and joint-cone hypotheses on the
public mixed test. No projection witness occurs in those hypotheses. -/

@[expose] public section
namespace EH26.Frame.Linear
open Lean.Grind Std
variable {G M C : Type} [IntModule G] [IntModule M]

theorem Project.collect {xs : List G} {ys : List M} (cs : List C)
    (f : C → List G) (g : C → List M) (atEach : ∀ c ∈ cs, Project xs ys (f c) (g c)) :
    Project xs ys (cs.flatMap f) (cs.flatMap g) := by
  induction cs with
  | nil => exact ⟨rfl,fun p => ⟨[],(empty p).symm,(empty p).symm⟩⟩
  | cons c cs ih =>
    rw [List.flatMap_cons,List.flatMap_cons]
    exact (atEach c (by simp)).append (ih fun a ha => atEach a (List.mem_cons_of_mem _ ha))

theorem Bundle.flatten [LT G] [LT M] {xs zs : List G} {ys : List M}
    {cs : List C} {a b : C → List M} (B : Bundle cs a b zs)
    (len : zs.length = (cs.flatMap (fun c => a c ++ b c)).length)
    (all : cone (zs ++ xs) = cone (cs.flatMap (fun c => a c ++ b c) ++ ys))
    (base : xs.length = ys.length) :
    cone (cs.flatMap (fun c => B.col c ++ B.common c) ++ xs) =
      cone (cs.flatMap (fun c => a c ++ b c) ++ ys) := by
  have family := Project.collect cs (fun c => B.col c ++ B.common c) (fun c => a c ++ b c)
    (fun c h => (B.first c h).append (B.second c h))
  exact (((Project.head len).trans family).append (Project.tail len base)).same all

end EH26.Frame.Linear
