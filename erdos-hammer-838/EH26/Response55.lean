module

public import EH26.Dispatch55
public import EH26.Move55Base

/-! Split the semantic move into one finite response and a family
of separate witnessed options. Read the incoming values at one rank. -/

@[expose] public section
noncomputable section
namespace EH26.Frame.Response55
open Std Trajectory Gap45 Min47 Cell48 Cells Place49 Sweep49 Natural
open EH26.Sweep.Scalar EH26.Sweep.Scalar.Field.Uni
open Cert50 Linear Sweep51 Option50 Sweep50 Rank54 Dispatch55
open Valued.Indexed hiding Index Source
open scoped Classical
attribute [local instance] Model.field Model.le Model.lt Model.law Model.linear Model.ordered
variable {A B F : Type} [DecidableEq B] [Lean.Grind.Field F] [LT F] [LE F]
  [LawfulOrderLT F] [IsLinearOrder F] [Lean.Grind.OrderedRing F]
  {s : Schedule A} {l : Round A B} {c : Index → B} {v : Index → Tape F}
  {iv : P.IVT F} {J : Window} {deg : Nat} {P : Placed s l c v iv J deg}
  {D : Ready P} (w : Witnesses D) (ps : Polys P)
local notation "K" => w.U.Power P.N.F
local notation "d" => P.N.vs.length
local notation "M" => Sweep51.scheme w ps
local notation "ν" => Natural.value K
variable (a : Entries (Group (w.U.Power P.N.F)))
local notation "E" => Cert50.Scheme.store M l.back a
local notation "emb55" => diagonal w.U (F:=P.N.F)

def Offered (i : Index) (z : Fin l.width → K) (b : B) (out : List K) :=
  (M).cell (some i) out ∧ (M).readQ out = (M).optionQ i b ∧
    (M).column ν i b (Move55.extendZ z) out ((M).optionCol i b)

def Safe (y out : List K) (h : Index) :=
  Protects ν ((M).change ((M).color h) y out) ((M).u h)

theorem split (i : Index) (hs : List Index) (y : List K) :
    (M).Move ν i y hs ↔ ∃ z : Fin l.width → K, ∀ b, (M).allowed i b →
      ∃ out : List K, out.length = d ∧ Offered w ps i z b out ∧
        ∀ h ∈ hs, Safe w ps y out h := by
  constructor
  · rintro ⟨x,out,h,k⟩
    let z := fun r : Fin l.width => x r.val
    refine ⟨z,fun b ok => ⟨out b,(h b ok).1.1,?_,fun j hj => k j hj b ok⟩⟩
    refine ⟨(h b ok).1,(h b ok).2.1,?_⟩
    have e : ∀ j < l.width, x j = Move55.extendZ z j := fun j hj => by simp [Move55.extendZ,hj,z]
    exact (Move51.column_congr D (diagonal w.U) w.ivK w.samples ps w.φ i b (out b) e).mp
      (h b ok).2.2
  rintro ⟨z,h⟩
  have ex (b : B) : ∃ out, (M).allowed i b →
      Offered w ps i z b out ∧ ∀ j ∈ hs, Safe w ps y out j := by
    by_cases ok : (M).allowed i b
    · obtain ⟨out,_,k⟩ := h b ok
      exact ⟨out,fun _ => k⟩
    exact ⟨[],fun e => False.elim (ok e)⟩
  obtain ⟨out,hout⟩ := Classical.axiomOfChoice ex
  exact ⟨Move55.extendZ z,out,fun b ok => (hout b ok).1,fun j hj b ok => (hout b ok).2 j hj⟩

def worldAt (xs : List Index) := world (Word53.data xs w.lifted E)


theorem incoming (xs : List Index) (r : Fin xs.length) (init : Bool) (ys : List K)
    (len : ys.length = d) :
    let state := Sweep53.bindWorld (worldAt w ps a xs) ys (.base ()) [r]
    Valued.eval ν state (Initial54.pointTest w ps init a.common.length) ↔
      (M).cell (if init then none else some (atRank l.back xs r)) ys ∧ (M).readQ ys = (M).q := by
  have size : (M).q.length = D.V.es.length + ps.length := by
    change (qValues D ps emb55).length = _
    simp [qValues,Option50.slots]
  have eq := Initial54.pointTest_iff w ps init emb55 w.ivK (atRank l.back xs r) ys len
    a.common (M).q ((E).site (xs.get r)) size
  simp only [worldAt,Sweep53.bindWorld,world,Word53.data,List.map_cons,List.map_nil,
    List.flatMap_cons,List.flatMap_nil,List.append_nil,Sweep53.physical_eq]
  exact eq

end EH26.Frame.Response55
