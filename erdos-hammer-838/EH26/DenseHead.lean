module

public import EH26.DenseFits

/-! At the first instant in each slot the compiler draws a common
history and register before it may fork. Read these from the actual
leaf records, even though the entrance block omits that draw. -/

@[expose] public section
namespace EH26.Laws.Source.Cohort
open Erdos838.Core Erdos838.Extraction EH25.Geo Registers Registers.Process Dense
variable {X : Type} {k d K S : Nat} {s : Source X k d} {w : s.Sample}
  (z : s.Cohort w) (i : s.Class w) (p : Pruning (Grid X)) (t : z.u.T i)

theorem rep_mixed {u : Nat} (hu : u ≤ z.last i p t) :
    z.rep i p t u ∈ (s.mixed w).ys :=
  support (z.generated i t) (z.rep_occurs i p t hu)

theorem history {u : Nat} (hu : u ≤ z.last i p t) :
    Occurs s.L (z.rep i p t u).1.1 :=
  (w.support _ ((s.mixed w).valid _ (z.rep_mixed i p t hu)).1).1

theorem entry_class {u : Nat} (hu : u ≤ z.last i p t) :
    s.first (z.rep i p t u).1.1 = i.val :=
  (s.class_eq w ((s.mixed w).valid _ (z.rep_mixed i p t hu)).1).symm.trans
    (congrArg Subtype.val (z.read i t _ (z.rep_occurs i p t hu)))

theorem first_agree {a j : Nat} (ha : a ∈ s.slots)
    {js : List Nat} (head : s.inst a = j::js)
    {u v : Nat} (lt : u < v) (hv : v ≤ z.last i p t)
    (e : z.name i a t (z.rep i p t u) = z.name i a t (z.rep i p t v)) :
    s.hist j (z.rep i p t u).1.1 = s.hist j (z.rep i p t v).1.1 ∧
    s.reg j (z.rep i p t u).1.1 = s.reg j (z.rep i p t v).1.1 := by
  let x := z.rep i p t u
  let y := z.rep i p t v
  have hu : u ≤ z.last i p t := by omega
  have m : Divides (s.questions w (s.mixed w) true) x y :=
    z.rep_pair i p t lt hv (ordered_leaves _ (z.generated i t))
  obtain ⟨r,h⟩ := s.clock w ha
  have h' : s.questions w (s.mixed w) true =
      s.pre w a ++ ((s.fresh w).ask j ++
        ((s.fresh w).split j ++ ((s.fresh w).run js ++ r))) := by
    rw [h,mid,head,Script.run,List.flatMap_cons,Script.step]
    simp only [List.append_assoc]; rfl
  rw [h'] at m
  rcases divides_append m with b|⟨_,c⟩
  · exact False.elim (Dense.distinct b ((z.inlet i _ t _ (z.rep_row i p t hu) _
      (z.rep_row i p t hv)).mp e.symm))
  rcases divides_append c with b|⟨d,_⟩
  · exact False.elim (Bool.false_ne_true (Laws.ordered b).1)
  have hx := z.rep_mixed i p t hu
  have hy := z.rep_mixed i p t hv
  have key := ((Laws.reads _ _ _ hx hy).mp d).symm
  have record := ((s.names w _ true j hx hy).mp key).2
  have h := (s.record_eq w true j _ ((s.mixed w).valid _ hx).1
    ((s.mixed w).valid _ hy).1).mp record
  exact ⟨h.2.1,h.2.2.1⟩

theorem common_head {a j : Nat} (ha : a ∈ s.slots)
    {js : List Nat} (head : s.inst a = j::js)
    {u v : Nat} (hu : u ≤ z.last i p t) (hv : v ≤ z.last i p t)
    (e : z.name i a t (z.rep i p t u) = z.name i a t (z.rep i p t v)) :
    s.hist j (z.rep i p t u).1.1 = s.hist j (z.rep i p t v).1.1 ∧
    s.reg j (z.rep i p t u).1.1 = s.reg j (z.rep i p t v).1.1 := by
  rcases Nat.lt_trichotomy u v with h|rfl|h
  · exact z.first_agree i p t ha head h hv e
  · exact ⟨rfl,rfl⟩
  · have u := z.first_agree i p t ha head h hu e.symm
    exact ⟨u.1.symm,u.2.symm⟩

variable (l : Tape X k d K S) (spell : s.Spelling l)
    (hours : s.slots = List.range S)

include spell hours in
theorem shared {a j : Nat} (ha : a < S)
    {js : List Nat} (head : s.inst a = j::js)
    {u v : Nat} (hu : u ≤ z.last i p t) (hv : v ≤ z.last i p t)
    (e : z.name i a t (z.rep i p t u) = z.name i a t (z.rep i p t v)) :
    s.hist j (z.rep i p t u).1.1 = s.hist j (z.rep i p t v).1.1 ∧
    l.letter (z.rep i p t u).1.1 a = l.letter (z.rep i p t v).1.1 a := by
  have ma : a ∈ s.slots := by rw [hours]; exact List.mem_range.mpr ha
  have mj : j ∈ s.inst a := by rw [head]; exact List.mem_cons_self
  obtain ⟨r,w⟩ := z.common_head i p t ma head hu hv e
  rw [spell.reg a ma j mj _ (z.history i p t hu),
    spell.reg a ma j mj _ (z.history i p t hv)] at w
  exact ⟨r,l.read ha w _ (Nat.lt_succ_self a)⟩

end EH26.Laws.Source.Cohort
