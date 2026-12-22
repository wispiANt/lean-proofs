module

public import EH26.Response62Atoms

@[expose] public section
set_option maxHeartbeats 2000000
noncomputable section
namespace EH26.Frame.Response62
open Std Trajectory Gap45 Min47 Cells Place49 Sweep49
open Cell48 hiding join
open EH26.Sweep.Scalar EH26.Sweep.Scalar.Field.Uni
open Cert50 Linear Rank54 Dispatch55
open Valued.Indexed hiding Index Source
open Seed48 hiding dot join
open Seed48 (dot)
open scoped Classical
open Syntax60 Erdos838.Sweep
open Matrix54 (slot slot_ok)
open Initial54 (skipN matchQ existsTuple atSlots)
open Start61 (graph graph_iff factorTerm factor_ok graphFor graphFor_iff terms setup specs Good Valid Common Regular)
open Move55 (join joined skip_ok raised_ok Xterm extendZ sub allRows quotient positive small)
open Transition56 (sub_iff all_iff quotient_iff positive_iff small_iff)
variable {A B : Type} (C : Cert A B) {I : Type} (U : Ultra I)
local notation "K" => Scalar U
local notation "G" => Gamma U
local notation "ν" => valuation U
variable {wd : Nat}
open Support56 (same same_iff project projections)
open Start61 (refEnv rawRef)

def refTerm (b : B) (j : Fin C.n) :=
  Subst.term (fun d _ k => .var 0 0 (C.ref b (decide (d ≠ 0)) k)) (C.layout.terms j)

theorem ref_ok (e : Env K) (b : B) (j : Fin C.n) :
    (refTerm C b j).eval (ops K) e = rawRef C U b e j :=
  Subst.eval (e':=refEnv C U b e) (fun _ _ _ => rfl) _

def shift (i : Nat) := raise (raise (raise (project i) C.d) C.m) C.k

def pair : Sentence :=
  .both (every C.m fun i => same (C.d+1) (C.matrix i))
    (.both (every C.k fun i => same 1 (C.basis i))
      (.both (Sentence.all C.l.new fun b => every C.n fun j =>
        .equal (Subst.term (project 0) (refTerm C b j))
          (Subst.term (project 1) (refTerm C b j)))
        (Cell48.all C.d (Cell48.all C.m (Cell48.all C.k
          (Sentence.all C.terms fun t => .equal (Subst.term (shift C 0) t)
            (Subst.term (shift C 1) t)))))))

def source : Word53.Source B :=
  .neg (.block 1 (.neg (.atom () [1,0] (.pure (pair C)))))

structure Agree (e e' : Env K) : Prop where
  matrix : ∀ i ys, List.length ys = C.d → ∀ z,
    test (C.matrix i) e (z::ys) ↔ test (C.matrix i) e' (z::ys)
  basis : ∀ b z, Fiber.Eval (C.basis b) e z ↔ Fiber.Eval (C.basis b) e' z
  refEq : ∀ b, rawRef C U b e = rawRef C U b e'
  terms : ∀ ys : List K, ys.length = C.d → ∀ t b x, x ∈ C.terms →
    x.eval (ops K) (setup C U e ys t b) = x.eval (ops K) (setup C U e' ys t b)

theorem pair_ok (a b : Tape K) (h : (pair C).holds (ops K) (read [a,b])) :
    Agree C U (read [a]) (read [b]) := by
  simp only [pair,Sentence.holds,same_iff,every_ok,Sentence.all_iff,
    C.l.allB,true_implies,Subst.eval (projections a b).1,Subst.eval (projections a b).2,ref_ok] at h
  obtain ⟨m,u,r,v⟩ := h
  refine ⟨fun i ys len z => m i (z::ys) (by simp [len]),fun i z => u i [z] rfl,
    fun i => funext (r i),?_⟩
  intro ys len t β x hx
  rw [Cell48.all_iff] at v
  have h := v ys len
  rw [test,Matrix54Span.allTuple] at h
  specialize h t
  rw [test,Matrix54Span.allTuple] at h
  specialize h β
  rw [test,Sentence.all_iff] at h
  specialize h x hx
  unfold shift at h
  have h₀ := raised (raised (raised (projections a b).1 ys) (List.ofFn t)) (List.ofFn β)
  have h₁ := raised (raised (raised (projections a b).2 ys) (List.ofFn t)) (List.ofFn β)
  simp only [List.length_ofFn,len] at h₀ h₁
  rw [Sentence.holds,Subst.eval h₀,Subst.eval h₁] at h
  exact h

theorem sites (paint : Index → B) (r : Index → Tape K) (a : Entries G) (xs : List Index)
    (h : Value55.holds ν (source C) paint r a xs) (i j : Fin xs.length) :
    Agree C U (read [r (xs.get i)]) (read [r (xs.get j)]) := by
  simp only [Value55.holds,source,Valued.Indexed.Source.holds,Valued.Indexed.world,
    Valued.Indexed.stack,Value55.data,Valued.eval,Valued.Formula.holds,
    List.map_cons,List.map_nil,not_exists,Classical.not_not] at h
  exact pair_ok C U _ _ (h i (fun _ => j))

namespace Agree
variable {C U} {e e' : Env (Scalar U)} (h : Agree C U e e')
include h

theorem scale (t : Fin C.m → K) (b : B) : rowScale C U e t b = rowScale C U e' t b :=
  congrArg (applyMat (C.layout.readD b t)) (h.refEq b)

theorem write (t : Fin C.m → K) (b : B) : writeMat C U e t b = writeMat C U e' t b := by
  rw [writeMat,writeMat,h.scale]

theorem forward (t : Fin C.m → K) (b : B) : readMat C U e t b = readMat C U e' t b := by
  rw [readMat,readMat,h.scale]

theorem value_eq (ys : List K) (len : ys.length = C.d) (t : Fin C.m → K) (b : Fin C.k → K) :
    Start61.values C U e ys t b = Start61.values C U e' ys t b := by
  simp only [Start61.values,Forward56.valuesOf,evalPoly,h.write]
  congr 1
  apply List.map_congr_left
  intro x hx
  rw [h.terms ys len t b x hx]

theorem transport {ys : List K} {t : Fin C.m → K} {base : Fin C.m → K}
    (fr : frameAt C U base e ys t) : frameAt C U base e' ys t := by
  unfold frameAt at *
  simp only [← h.write,← h.scale,evalPoly,← h.matrix _ ys fr.1] at *
  exact fr

theorem named {ys : List K} (len : ys.length = C.d) {t : Fin C.m → K}
    (rd : ReadAt C U e ys t) : ReadAt C U e' ys t := by
  intro a
  rw [← rd a,graph_iff,graph_iff]
  exact forall_congr' (fun i => (h.matrix i ys len _).symm)

end Agree

end EH26.Frame.Response62
