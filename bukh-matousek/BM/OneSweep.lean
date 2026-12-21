module

public import BM.Finite
public import EH26.TrajectoryTypes

@[expose] public section

/-! A single forward sweep with a singleton reply alphabet. -/
namespace BM.Deterministic
open EH26.Trajectory EH26.Sweep.Scalar EH26.Sweep.Scalar.Field.Uni
noncomputable section
variable {d k : Nat}

def round (d : Nat) : Round Unit Unit :=
  ⟨[()],[()],by simp,by simp,id,id,fun _ => rfl,(),false,d⟩

def schedule (d : Nat) := Schedule.play .start (round d)

def point (d : Nat) (t : Tape R) : Point d := fun j => t 0 j.val

theorem poly_read (xs : List (Tape R)) (l : xs.length = k) (p : Poly k d) :
    (p.code (List.finRange k)).eval (ops R) (read xs) =
      p.eval (xs.map (point d)) := by
  induction p with
  | coord i j =>
    have h : i.val < xs.length := l.symm ▸ i.isLt
    simp [Poly.code,Poly.eval,Term.eval,EH26.Trajectory.read,point,i.isLt,h]
  | _ => simp_all [Poly.code,Poly.eval,Term.eval]

theorem formula_read (xs : List (Tape R)) (l : xs.length = k) (p : Formula k d) :
    (p.code (List.finRange k)).holds (ops R) (read xs) ↔
      p.eval (xs.map (point d)) := by
  induction p <;> simp_all [Formula.code,Formula.eval,Sentence.holds,poly_read xs l] <;> rfl

def atom (p : Predicate d) := Sentence.neg (p.body.code (List.finRange p.arity))

def required (a : Input) : EndTest Unit := fun w q =>
  ∃ p ∈ a.family, w.length = p.arity ∧ atom p = q

def checklist (a : Input) : Checklist (required a) where
  checks w := (a.family.filter fun p => w.length == p.arity).map atom
  covers w q := by simp [required,and_assoc]

def points (d : Nat) (xs : List (LogEntry Unit R)) := xs.map (fun e => point d e.2)

theorem accept_iff (a : Input) (xs : List (LogEntry Unit R)) :
    Accept (required a) xs ↔ Avoids Predicate.arity Predicate.holds a.family (points a.dim xs) := by
  constructor
  · intro h p hp t u l
    obtain ⟨ys,s,rfl⟩ := List.sublist_map_iff.mp u
    rw [List.length_map] at l
    have w := h ys s _ ⟨p,hp,by rw [List.length_map,l],rfl⟩
    erw [atom,Sentence.holds,formula_read (ys.map Prod.snd) (k:=p.arity) (by rw [List.length_map]; exact l) p.body,List.map_map] at w
    exact w
  · rintro h ys s _ ⟨p,hp,l,rfl⟩
    rw [List.length_map] at l
    erw [atom,Sentence.holds,formula_read (ys.map Prod.snd) (k:=p.arity) (by rw [List.length_map]; exact l) p.body,List.map_map]
    exact h p hp _ (s.map _) (by rw [List.length_map,l])

def policy (x : Nat → Point d) : (round d).Policy R := ⟨[],fun _ => x,fun h _ _ _ => h⟩

theorem writes (x : Nat → Point d) {ts h : (round d).Trace R} {is : List Nat}
    (p : ((round d).field (fun _ => ()) (policy x)).Played h is ts) :
    ∀ t ∈ ts, t.move = x t.pos := by
  induction p with
  | done => simp
  | visit _ _ ih =>
    intro t m
    rcases List.mem_cons.mp m with rfl|m
    · rfl
    exact ih t m

theorem wins_iff (a : Input) (n : Nat) :
    Wins (F:=R) (List.range n) (schedule a.dim) (terminal (required a) (List.range n)) ↔
      a.feasible n := by
  constructor
  · rintro ⟨pol,h⟩
    obtain ⟨ts,run⟩ := ((round a.dim).field (fun _ => ()) pol).fill pol.start (List.range n)
    have z := (accept_iff a _).mp (h ts run)
    exact ⟨_,by simp [points],z⟩
  · rintro ⟨xs,rfl,avoid⟩
    let x : Nat → Point a.dim := fun i => xs[i]?.getD (fun _ => 0)
    refine ⟨policy x,fun ts run => ?_⟩
    apply (accept_iff a _).mpr
    have visit (i : Nat) (hi : i ∈ List.range xs.length) : (round a.dim).moves ts i = x i :=
      writes x run _ ((round a.dim).at_position _ run List.nodup_range i hi)
    suffices ∀ r : Nat → Unit,
        points a.dim ((List.range xs.length).map
          (logged r ((round a.dim).update (fun _ _ _ => 0) ts))) = xs by
      rw [this]; exact avoid
    intro r
    apply List.ext_getElem
    · simp [points]
    intro i hi hj
    have e := visit i (List.mem_range.mpr hj)
    funext j
    unfold points
    erw [List.getElem_map,List.getElem_map,List.getElem_range]
    simp [logged,point,Round.update,push,pad,e,x,List.getElem?_eq_getElem hj,
      show j.val < (round a.dim).width from j.isLt]
    rfl

theorem unbounded_iff (a : Input) :
    Unbounded (schedule a.dim) R (required a) ↔ ¬ a.isES := by
  rw [all_lengths (checklist a),a.failure]
  exact forall_congr' (wins_iff a)

end
end BM.Deterministic
