module

public import EH26.TranslateMachine

/-! A map of response alphabets that commutes with forgetting the
most recent answer pulls profiles back. It need not be onto. -/

@[expose] public section
noncomputable section
namespace EH26.Geo.Words.Game.Translate.Script
open EH26.Trajectory EH26.Sweep EH26.Sweep.Scalar
open EH25.SweepOrder EH25.SweepCodes EH25.Opt
open Trajectory.VisitTree (node paths cells)
open Field.Uni (R)
variable {u : Family}

open Field.Uni (ops)
variable {A B C D F : Type} [Lean.Grind.Field F] [LT F]

def rename (f : A → B) (x : LogEntry A F) : LogEntry B F := (f x.1,x.2)

omit [LT F] in
theorem snapshot_eq (f : A → B) (ps : List (LogEntry A F)) (x : LogEntry A F)
    (fs : List (LogEntry A F)) :
    snapshot (ps.map (rename f)) (rename f x) (fs.map (rename f)) = snapshot ps x fs := by
  rw [snapshot,List.map_map,List.map_map]
  rfl

theorem current {l : Round A B} {k : Round C D} (f : A → C) (g : B → D)
    (prior : ∀ x, k.prior (g x) = f (l.prior x)) (dir : k.back = l.back)
    (a : Fragment) (xs : List (LogEntry B F)) (h : Current a k (xs.map (rename g))) :
    Current a l xs := by
  intro ps x fs qs y gs sub sub' hp hf same p m
  have both (us : List (LogEntry B F)) (b : LogEntry B F) (vs : List (LogEntry B F))
      (e : (us ++ b::vs).Sublist (EH25.SweepOnline.orient l.back xs)) :
      (us.map (rename g) ++ rename g b::vs.map (rename g)).Sublist
        (EH25.SweepOnline.orient k.back (xs.map (rename g))) := by
    rw [dir,← EH25.SweepOnline.orient_map]
    simpa only [List.map_append,List.map_cons] using e.map (rename g)
  have b (zs : List (LogEntry B F)) :
      (zs.map (rename g)).map (fun x => k.prior x.1) =
        (zs.map (fun x => l.prior x.1)).map f := by
    simp only [List.map_map,Function.comp_def,rename,prior]
  have c (zs : List (LogEntry B F)) :
      (zs.map (rename g)).map Prod.fst = (zs.map Prod.fst).map g := by
    rw [List.map_map,List.map_map]; rfl
  have ok : Match k (ps.map (rename g)) (rename g x) (fs.map (rename g))
      (qs.map (rename g)) (rename g y) (gs.map (rename g)) :=
    ⟨by rw [c,c,same.1],(prior x.1).trans ((congrArg f same.2.1).trans (prior y.1).symm),
      by rw [b,b,same.2.2]⟩
  simpa only [snapshot_eq] using h _ _ _ _ _ _ (both _ _ _ sub) (both _ _ _ sub')
    (by simpa using hp) (by simpa using hf) ok p m

structure Pull (F : Type) [Lean.Grind.Field F] [LT F]
    (s : Trajectory.Schedule A) (t : Trajectory.Schedule B) (f : A → B) : Prop where
  typed : ∀ v : Tape F, Typed t v → Typed s v
  coherent : ∀ d (xs : List (LogEntry A F)), Coherent d t (xs.map (rename f)) → Coherent d s xs

theorem Pull.step {s : Trajectory.Schedule A} {t : Trajectory.Schedule C}
    {l : Round A B} {k : Round C D} {f : A → C} (p : Pull F s t f) (g : B → D)
    (prior : ∀ x, k.prior (g x) = f (l.prior x)) (dir : k.back = l.back)
    (width : k.width = l.width) : Pull F (.play s l) (.play t k) g := by
  refine ⟨fun v h => ⟨p.typed _ h.1,by rw [← width]; exact h.2⟩,?_⟩
  intro d xs h
  refine ⟨p.coherent d _ ?_,current f g prior dir d xs h.2⟩
  have eq : (xs.map l.lower).map (rename f) = (xs.map (rename g)).map k.lower := by
    simp only [List.map_map,Function.comp_def,Round.lower,rename,prior]
  rw [eq]; exact h.1

theorem Pull.profile {s : Trajectory.Schedule A} {t : Trajectory.Schedule B}
    {f : A → B} {T : EndTest A} {U : EndTest B} {c : Index → A} {v : Index → Tape F}
    (p : Pull F s t f) (tests : ∀ xs q, T xs q → U (xs.map f) q)
    (h : Profile t U (f ∘ c) v) : Profile s T c v := by
  refine ⟨fun i => p.typed _ (h.typed i),?_,?_⟩
  · intro xs inc q a
    exact h.tests xs inc q (by rw [← List.map_map]; exact tests _ _ a)
  · intro xs inc d
    apply p.coherent
    rw [List.map_map]
    exact h.coherent _ inc _

end EH26.Geo.Words.Game.Translate.Script
