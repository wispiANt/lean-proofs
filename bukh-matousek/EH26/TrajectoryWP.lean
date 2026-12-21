module

public import EH26.TrajectorySubst

@[expose] public section

/-! A first-order formula for a suffix of a single sweep. Its free
entries are exactly the data visible at the boundary of the suffix. -/
noncomputable section
namespace EH26.Trajectory
open EH25.SweepOnline EH26.Sweep.Scalar EH26.Sweep.Scalar.Field.Uni
open scoped Classical

abbrev Rule (A : Type) := List A → Sentence
variable {A B F : Type} [Lean.Grind.Field F] [LT F]

def interpret (p : Rule A) (is : List Nat) : Goal A F :=
  fun r v => (p (is.map r)).holds (ops F) (read (is.map v))

namespace Round
variable (l : Round A B) (g : Rule B)

def run (ps : List B) : List A → Sentence
  | [] => Subst.apply (Subst.flip l.back ps.length) (g (orient l.back ps))
  | a::fs => .ex 1 l.width (.all l.new fun b =>
    if l.prior b = a then
      Subst.apply (Subst.change ps.length) (run (ps ++ [b]) fs)
    else .truth true)

def wp : Rule A := fun xs =>
  Subst.apply (Subst.flip l.back xs.length)
    (Subst.apply Subst.shift (l.run g [] (orient l.back xs)))

theorem run_nil (ps : List B) (xs : List (Tape F)) (len : ps.length = xs.length) :
    (l.run g ps []).holds (ops F) (read xs) ↔
      (g (orient l.back ps)).holds (ops F) (read (orient l.back xs)) := by
  rw [run,len,Subst.holds (Subst.orient_ok _ _)]

theorem run_cons (ps : List B) (a : A) (fs : List A)
    (xs : List (Tape F)) (v : Tape F) (ys : List (Tape F)) (len : ps.length = xs.length) :
    (l.run g ps (a::fs)).holds (ops F) (read (xs ++ push (fun _ => 0) v :: ys)) ↔
      ∃ z : Vec F l.width, ∀ b, l.prior b = a →
        (l.run g (ps ++ [b]) fs).holds (ops F) (read (xs ++ push (pad z) v :: ys)) := by
  rw [run,Sentence.one_row]
  apply exists_congr
  intro z
  rw [Sentence.all_iff]
  constructor
  · intro h b e
    have k := h b (l.allB b)
    rw [ite_eq_left e,len,Subst.holds (Subst.update_ok _ _ _ _)] at k
    exact k
  · intro h b _
    split
    next e => rw [len,Subst.holds (Subst.update_ok _ _ _ _)]; exact h b e
    rfl

theorem run_wp (xs : List A) (vs : List (Tape F)) (len : xs.length = vs.length) :
    (l.wp g xs).holds (ops F) (read vs) ↔
      (l.run g [] (orient l.back xs)).holds (ops F)
        (read ((orient l.back vs).map (push (fun _ => 0)))) := by
  rw [wp,len,Subst.holds (Subst.orient_ok _ _),Subst.holds (Subst.shift_ok _)]

variable (r : Nat → A) (v : Nat → Tape F)

def listMoves (ts : l.Trace F) : List (Tape F) :=
  ts.map (fun x => push (pad x.move) (v x.pos))

theorem run_iff (is : List Nat) (ps : List B) (xs : List (Tape F)) (len : ps.length = xs.length) :
    (l.run g ps (is.map r)).holds (ops F)
      (read (xs ++ (is.map v).map (push (fun _ => 0)))) ↔
    l.Traverse r is (fun ts => (g (orient l.back (ps ++ ts.map EH25.SweepPhysical.Visit.reply))).holds
      (ops F) (read (orient l.back (xs ++ l.listMoves v ts)))) := by
  induction is generalizing ps xs with
  | nil => simpa [listMoves,Traverse] using l.run_nil g ps xs len
  | cons i is ih =>
    rw [List.map_cons,List.map_cons,List.map_cons,l.run_cons g _ _ _ _ _ _ len,Traverse]
    apply exists_congr
    intro z
    apply forall_congr'
    intro b
    apply forall_congr'
    intro _
    simpa only [listMoves,List.map_cons,List.append_assoc,List.singleton_append] using
      ih (ps ++ [b]) (xs ++ [push (pad z) (v i)]) (by simp [len])

theorem run_played {pol : l.Policy F} {is : List Nat} {ts : l.Trace F}
    (nd : is.Nodup) (h : (l.field r pol).Played pol.start (orient l.back is) ts) :
    (g (orient l.back (ts.map EH25.SweepPhysical.Visit.reply))).holds (ops F)
      (read (orient l.back (l.listMoves v ts))) ↔
    interpret g is (l.records ts) (l.update v ts) := by
  have eq := (l.field r pol).positions h
  have dist : (ts.map EH25.SweepPhysical.Visit.pos).Nodup := by
    rw [eq]
    cases l.back
    · exact nd
    exact List.pairwise_reverse.mpr (nd.imp (fun h => Ne.symm h))
  have a : ts.map EH25.SweepPhysical.Visit.reply = (orient l.back is).map (l.records ts) := by
    rw [← eq,List.map_map]
    exact List.map_congr_left fun t ht => (l.record_at ts dist t ht).symm
  have b : l.listMoves v ts = (orient l.back is).map (l.update v ts) := by
    rw [← eq,List.map_map]
    apply List.map_congr_left
    intro t ht
    simp only [Function.comp_def,update,l.moves_at ts dist t ht]
  rw [a,b,orient_map,orient_map,orient_twice,orient_twice]
  rfl

theorem wp_eq (is : List Nat) (nd : is.Nodup) :
    interpret (F:=F) (l.wp g) is = l.predecessor is (interpret g is) := by
  funext r v
  apply propext
  unfold interpret
  rw [l.run_wp _ _ _ (by simp),← orient_map,← orient_map]
  have e := l.run_iff g r v (orient l.back is) [] [] rfl
  simp only [List.nil_append] at e
  rw [e]
  constructor
  · intro h
    obtain ⟨pol,k⟩ := l.policy r _ _ h
    exact ⟨pol,fun ts run => (l.run_played g r v nd run).mp (k ts run)⟩
  · rintro ⟨pol,k⟩
    exact l.traverse r pol pol.start _ _ (fun ts run => (l.run_played g r v nd run).mpr (k ts run))

end Round
end EH26.Trajectory
