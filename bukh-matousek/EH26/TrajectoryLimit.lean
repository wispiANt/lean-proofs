module

public import EH26.TrajectorySlots

@[expose] public section

/-! Reading a finite tuple, masking future entries and truncating
histories commute with passage to the ultrapower. -/
noncomputable section
namespace EH26.Trajectory.Ultra
open EH25.SweepOnline EH26.Sweep.Scalar EH26.Sweep.Scalar.Field.Uni
variable {I J F A B : Type} (U : Ultra J) [Lean.Grind.Field F] [LT F]

def collect (v : J → Tape F) : Tape (U.Power F) := fun d j => U.pack (fun t => v t d j)
def gather (v : J → I → Tape F) (x : I) := U.collect (fun t => v t x)

omit [LT F] in
theorem read_eq (ys : List (J → Tape F)) :
    read (ys.map U.collect) = U.assign (fun t => read (ys.map (fun v => v t))) := by
  funext d i j
  simp only [read,List.getElem?_map,assign]
  cases ys[i]? <;> rfl

omit [LT F] in
theorem hidden (v : J → Tape F) :
    hide (U.collect v) = U.collect (fun t => hide (v t)) := by
  funext d j
  cases d <;> rfl

omit [LT F] in
theorem snapshot_eq (v : J → I → Tape F) (c : I → A) (us : List I) (x : I) (vs : List I) :
    let f := logged c (U.gather v)
    snapshot (us.map f) (f x) (vs.map f) =
      U.assign (fun t => snapshot (us.map (logged c (v t))) (logged c (v t) x)
        (vs.map (logged c (v t)))) := by
  intro f
  have e := U.read_eq (us.map (fun y t => v t y) ++
    (fun t => v t x) :: vs.map (fun y t => hide (v t y)))
  simp only [List.map_append,List.map_cons,List.map_map,Function.comp_def] at e
  simp only [f,snapshot,List.map_map,Function.comp_def,logged,gather,U.hidden]
  exact e

omit [LT F] in
theorem typed (s : Schedule A) (v : J → Tape F)
    (h : U.large (fun t => Typed s (v t))) : Typed s (U.collect v) := by
  induction s generalizing v with
  | start =>
    intro d j
    exact pack_eq.mpr (U.mono h fun _ p => p d j)
  | play s l ih =>
    exact ⟨ih (fun t => tail (v t)) (U.mono h fun _ p => p.1),
      fun j k => pack_eq.mpr (U.mono h fun _ p => p.2 j k)⟩

theorem accept (T : EndTest A) (xs : List I) (c : I → A) (v : J → I → Tape F)
    (h : U.large (fun t => Accept T (xs.map (logged c (v t))))) :
    Accept T (xs.map (logged c (U.gather v))) := by
  intro ys sub p m
  obtain ⟨us,k,rfl⟩ := List.sublist_map_iff.mp sub
  rw [List.map_map] at m ⊢
  change p.holds _ (read (us.map (U.gather v)))
  have e := U.read_eq (us.map fun x t => v t x)
  simp only [List.map_map] at e
  change read (us.map (U.gather v)) = U.assign (fun t => read (us.map (v t))) at e
  rw [e,U.los]
  apply U.mono h
  intro t ok
  have a : T ((us.map (logged c (v t))).map Prod.fst) p := by rw [List.map_map]; exact m
  have b := ok _ (k.map _) p a
  rw [List.map_map] at b
  exact b

theorem current (D : Fragment) (l : Round A B) (xs : List I) (c : I → B) (v : J → I → Tape F)
    (h : U.large (fun t => Current D l (xs.map (logged c (v t))))) :
    Current D l (xs.map (logged c (U.gather v))) := by
  intro ps a fs qs b gs y z hp hf m p mem
  rw [← orient_map] at y z
  obtain ⟨us,x,vs,k,rfl,rfl,rfl⟩ := map_split y
  obtain ⟨ws,b,zs,r,rfl,rfl,rfl⟩ := map_split z
  rw [U.snapshot_eq,U.snapshot_eq,U.los,U.los]
  apply U.congr
  apply U.mono h
  intro t ok
  let f := logged c (v t)
  have mk (ss : List I) (i : I) (ts : List I)
      (u : (ss ++ i::ts).Sublist (orient l.back xs)) :
      (ss.map f ++ f i::ts.map f).Sublist (orient l.back (xs.map f)) := by
    rw [← orient_map]
    simpa using u.map f
  apply ok _ _ _ _ _ _ (mk _ _ _ k) (mk _ _ _ r) (by simpa using hp) (by simpa using hf) _ p mem
  simpa only [Match,List.map_map,f,Function.comp_def,logged] using m

theorem coherent (D : Fragment) (s : Schedule A) (xs : List I) (c : I → A) (v : J → I → Tape F)
    (h : U.large (fun t => Coherent D s (xs.map (logged c (v t))))) :
    Coherent D s (xs.map (logged c (U.gather v))) := by
  induction s generalizing v with
  | start => trivial
  | play s l ih =>
    refine ⟨?_,U.current D l xs c v (U.mono h (fun _ b => b.2))⟩
    rw [List.map_map]
    apply ih (l.prior ∘ c) (fun t i => tail (v t i))
    apply U.mono h
    intro t b
    obtain ⟨q,_⟩ := b
    rw [List.map_map] at q
    exact q

end EH26.Trajectory.Ultra
