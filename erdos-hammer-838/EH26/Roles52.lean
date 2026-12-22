module

public import EH26.Sweep51

/-! Roles are in physical order.
Only the list used for type agreement is reversed on a backward pass. -/

@[expose] public section
noncomputable section
namespace EH26.Frame.Lead52
open Std Trajectory Gap45 Min47 Cell48 Cells Place49 Sweep49 Natural
open EH26.Sweep.Scalar EH26.Sweep.Scalar.Field.Uni
open Lean.Grind.Preorder (lt_trans)
attribute [local instance] Model.field Model.le Model.lt Model.law Model.linear Model.ordered
variable {A B F : Type} [DecidableEq B] [Lean.Grind.Field F] [LT F] [LE F]
  [LawfulOrderLT F] [IsLinearOrder F] [Lean.Grind.OrderedRing F]
  {s : Schedule A} {l : Round A B} {c : Index → B} {v : Index → Tape F}
  {iv : P.IVT F} {J : Window} {deg : Nat} {P : Placed s l c v iv J deg}
  (D : Ready P) {n : Nat} (b : Fin n → B)

def roles (back : Bool) (n : Nat) :=
  EH25.SweepOnline.orient back (List.finRange n)

theorem full (back : Bool) (r : Fin n) : r ∈ roles back n := by
  cases back <;> simp [roles,EH25.SweepOnline.orient,List.finRange]

structure Pick where
  site : Fin n → Index
  inside : ∀ r, D.blocks.plan.active.In (site r)
  label : ∀ r, P.N.r.color (site r) = b r
  inc : (roles l.back n).Pairwise (fun r t => site r < site t)


def U (x : Pick D b) : Columns P.N.F (fun r => P.layout.dim (b r)) :=
  fun r => applyMat (divideRows (divisors (data P.N.r) P.layout D.a D.blocks.plan.ref (b r))
    (P.layout.readD (b r) D.a)) (P.layout.vector (data P.N.r) (x.site r))

def C : Inverse P.N.F (fun r => P.layout.dim (b r)) (fun _ => width (.play s l) deg) :=
  fun r j i => scaleCols (divisors (data P.N.r) P.layout D.a D.blocks.plan.ref (b r))
    (P.layout.readB (b r) D.a) i j

theorem column (x : Pick D b) (r : Fin n) :
    applyMat (fun i j => C D b r j i) (U D b x r) =
      P.layout.vector (data P.N.r) (x.site r) ∧ ∀ j, 0 < U D b x r j := by
  have t := D.normalized.2.column _ (D.blocks.plan.aIn.incl (x.inside r))
  have e : (data P.N.r).color (x.site r) = b r := x.label r
  dsimp only at t
  rw [e] at t
  exact t

theorem assembled (x : Pick D b) :
    assemble (C D b) (U D b x) =
      fun r => P.layout.vector (data P.N.r) (x.site r) := by
  funext r i
  rw [← (column D b x r).1]
  unfold assemble applyMat
  simp only [Lean.Grind.CommSemiring.mul_comm]

def visit (xs : List Index) (len : xs.length = n) (inc : Increasing xs)
    (lab : ∀ r : Fin n, Profile50.colors D (xs.get (r.cast len.symm)) = b r) : Pick D b where
  site r := D.blocks.plan.visit (direction l.back (xs.get (r.cast len.symm)))
  inside r := (D.blocks.plan.localSlot _).incl (D.blocks.plan.room _)
  label r := (D.blocks.plan.label _).trans (lab r)
  inc := by
    have eq : (List.finRange n).map (fun r => xs.get (r.cast len.symm)) = xs := by
      apply List.ext_getElem <;> simp [len]
    have h := Place49.ordered inc l.back
    rw [← eq,List.map_map,← EH25.SweepOnline.orient_map] at h
    exact (List.pairwise_map.mp h).imp (fun t => D.blocks.plan.ordered _ _ t _ _)

theorem seed (x : Pick D b) : Nonempty (Key fun r => P.layout.dim (b r)) := by
  have h (r : Fin n) : Nonempty (Fin (P.layout.dim (b r))) := by
    obtain ⟨j,hj⟩ := Place49.unit s l deg
    have e := congrFun (assembled D b x) r
    have eq := congrFun e j
    by_cases k : P.layout.dim (b r) = 0
    · have z : List.finRange (P.layout.dim (b r)) = [] := List.length_eq_zero_iff.mp (List.length_finRange.trans k)
      simp only [assemble,z,total_nil,Seed48.Layout.vector,P.code,hj,Term.eval,ops,
        Lean.Grind.Ring.intCast_one] at eq
      exact False.elim (Lean.Grind.Field.zero_ne_one eq)
    exact ⟨⟨0,by omega⟩⟩
  exact ⟨fun r => Classical.choice (h r)⟩

def replace (x : Pick D b) (r : Fin n) (z : Index)
    (m : (D.blocks.plan.slot (x.site r)).In z) (e : P.N.r.color z = b r) : Pick D b := by
  let f (j : Fin n) := if j = r then z else D.blocks.plan.alt (x.site j) (b j)
  have ok (j : Fin n) : (D.blocks.plan.slot (x.site j)).In (f j) ∧ P.N.r.color (f j) = b j := by
    by_cases h : j = r
    · subst j; exact ⟨by simpa [f] using m,by simpa [f] using e⟩
    simpa [f,h] using D.blocks.plan.choice (x.site j) (b j)
  exact ⟨f,fun j => (D.blocks.plan.localSlot _).incl (ok j).1,fun j => (ok j).2,
    x.inc.imp fun {a b} h => Lean.Grind.Preorder.lt_trans (ok a).1.2
      (Lean.Grind.Preorder.lt_trans (D.blocks.plan.forward _ _ h) (ok b).1.1)⟩

theorem varies (x : Pick D b) : Natural.Varies (U D b) := by
  intro r
  let W := D.blocks.plan.slot (x.site r)
  let I := Seed48.Slice (data P.N.r) W (b r)
  let q (i : I) := replace D b x r i.val i.property.1 i.property.2
  have at_r (i : I) : (q i).site r = i.val := by simp [q,replace]
  obtain ⟨a,la,ra,ca⟩ := P.N.good.paint.1 _ _ W.lt (b r)
  obtain ⟨z,az,rz,cz⟩ := P.N.good.paint.1 _ _ ra (b r)
  let y : I := ⟨a,⟨la,ra⟩,ca⟩
  let t : I := ⟨z,⟨Lean.Grind.Preorder.lt_trans la az,rz⟩,cz⟩
  refine ⟨q y,q t,?_,?_⟩
  · intro j ne
    simp [U,q,replace,ne]
  intro j k jk
  apply Seed48.amplify (Seed48.dense (data P.N.r) W P.N.good.paint (b r))
    (fun i => U D b (q i) r j) (fun i => U D b (q i) r k)
    (fun i => (column D b (q i) r).2 j) (fun i => (column D b (q i) r).2 k) _ y t az
  intro p u pu
  have inside (i : I) := D.blocks.plan.aIn.incl ((D.blocks.plan.localSlot (x.site r)).incl i.property.1)
  have g := D.normalized.2.pair _ _ (inside p) (inside u) pu (p.property.2.trans u.property.2.symm)
  rw [p.property.2] at g
  unfold U
  simp only [at_r]
  exact g j k (by omega)

end EH26.Frame.Lead52
