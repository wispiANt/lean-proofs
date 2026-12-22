module

public import EH26.Coeff55
public import EH26.Model56
public import EH26.Rivals53

/-! Instantiate the shared rows on the stored scheme. Include even zero
coefficient codes in the sign list. Only live codes are read by a row. -/

@[expose] public section
noncomputable section
namespace EH26.Frame.Coeff55
open Std Trajectory Gap45 Min47 Cell48 Cells Place49 Sweep49 Natural
open EH26.Sweep.Scalar EH26.Sweep.Scalar.Field.Uni
open Lean.Grind.Preorder (lt_trans)
attribute [local instance] Model.field Model.le Model.lt Model.law Model.linear Model.ordered
variable {A B F : Type} [DecidableEq B] [Lean.Grind.Field F] [LT F] [LE F]
  [LawfulOrderLT F] [IsLinearOrder F] [Lean.Grind.OrderedRing F]
  {s : Schedule A} {l : Round A B} {c : Index → B} {v : Index → Tape F}
  {iv : P.IVT F} {J : Window} {deg : Nat} {P : Placed s l c v iv J deg}
  {D : Ready P} (w : Sweep50.Witnesses D) (cs : List B)
open Cert50 Linear Sweep51 Option50
open Lead52 Dominance53

variable (ps : Polys P) (a : Entries (Group (w.U.Power P.N.F))) (m : Nat)

abbrev width := (scheme w ps).store l.back a |>.common.length

abbrev selectedAt (x : Selection D cs) (ts : Tests) :=
  selected ts (Profile50.colors D) w.lifted ((scheme w ps).store l.back a) x.val

def address (r : Fin cs.length) (j : Fin (P.layout.dim (cs.get r))) :=
  let G := scheme w ps
  r.val * (m + G.maxWidth + G.widths G.colors) + (m + j.val)

theorem local_slot (size : ∀ i, (a.site i).length = m)
    (x : Selection D cs) (ts : Tests) (r : Fin cs.length) (j : Fin (P.layout.dim (cs.get r))) :
    ((selectedAt w cs ps a x ts).sites.flatMap Prod.snd)[address w cs ps m r j]? =
      some ((embedded (diagonal w.U)).apply (val (U D cs.get (pick cs x) r j))) := by
  let G := scheme w ps
  let e := G.store l.back a
  let len := m + G.maxWidth + G.widths G.colors
  have lenQ (i : Index) (b : B) : (G.optionQ i b).length = G.q.length := by
    change (qValues D ps (w.φ i b)).length = (qValues D ps (diagonal w.U)).length
    simp [qValues]
  have const : ∀ i, (e.site i).length = len := G.store_width l.back a lenQ size
  have atR : x.val[r.val]? = some (atRole cs x r) := by
    simp [atRole,show r.val < x.val.length by rw [Lead52.len]; exact r.isLt]
  simp only [selectedAt,Cert50.selected,List.flatMap_map]
  apply flat_read e.site len const _ atR
  have h := col_eq w cs x r j
  dsimp only at h
  let i := atRole cs x r
  change (a.site i ++ Cert50.vector (localU D (diagonal w.U) (direction l.back i)) ++ _ ++ _)[m+j.val]? = _
  rw [List.append_assoc,List.append_assoc,List.getElem?_append_right (by rw [size]; omega),
      size,Nat.add_sub_cancel_left]
  exact (List.getElem?_append_left (List.getElem?_eq_some_iff.mp h).choose).trans h

def offset (i : Nat) := a.common.length + (D.V.es.length + i)

theorem common_slot (p : Code P) (i : Nat) (hp : ps[i]? = some p) :
    ((scheme w ps).store l.back a).common[offset w a i]? =
      some ((embedded (diagonal w.U)).apply (val (poly D p))) := by
  rw [map_weight]
  change (a.common ++ qValues D ps (diagonal w.U))[_]? = _
  rw [offset,List.getElem?_append_right (Nat.le_add_right _ _),Nat.add_sub_cancel_left]
  simp only [qValues,Option50.slots,List.getElem?_map]
  rw [List.getElem?_append_right (by rw [List.length_map]; omega),List.length_map,
    Nat.add_sub_cancel_left,List.getElem?_map,hp]
  rfl

abbrev Chart (P : Placed s l c v iv J deg) (cs : List B) :=
  Coeff55.Data (fun r => P.layout.dim (cs.get r))

def chart (p : Roles P cs → Code P) (start : Roles P cs) (idx : Roles P cs → Nat) :
    Chart P cs where
  keys := enumerate (List.finRange cs.length) start
  unique := enumerate_unique _ rows_distinct _
  full j := all_keys _ _ _ fun r h => False.elim (h (by simp [List.finRange]))
  label j := sign (poly D (p j))
  slot j := offset w a (idx j)
  coord := address w cs ps m

theorem reads (size : ∀ i, (a.site i).length = m)
    (p : Roles P cs → Code P) (start : Roles P cs) (idx : Roles P cs → Nat)
    (cover : ∀ j, ps[idx j]? = some (p j)) (x : Selection D cs) (ts : Tests) :
    ReadsAt (chart w cs ps a m p start idx) (width w ps a) (Natural.value P.N.F)
      (embedded (diagonal w.U)) (poly D ∘ p) (U D cs.get (pick cs x)) (selectedAt w cs ps a x ts) :=
  ⟨rfl,fun _ => rfl,fun j _ => common_slot w ps a _ _ (cover j),local_slot w cs ps a m size x ts⟩

end EH26.Frame.Coeff55
