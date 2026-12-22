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
open Response55 (Atoms)
open Visit56 (visit_at guard_at)
def answer (t : Atoms B) (bs : List B) (n : Nat) (b : B) : Program B :=
  Sweep53.fields C.d (.both
    (dispatch bs (n+1) (fun c => .atom () [n+1] (t.offer c b)))
    (allOf (fun j => dispatch bs (j+1) (fun c =>
      .atom () [j+1] (t.protect c))) (List.range n)))

def reply (t : Atoms B) (n : Nat) : Program B :=
  Sweep53.fields C.l.width (allOf (fun b => whenAt (n+1)
    (fun c => C.l.prior b = C.l.prior c) (answer C t C.l.new n b)) C.l.new)

def program (t : Atoms B) (pred : Bool) (n : Nat) : Program B :=
  universal C.d (implies (.atom () [if pred then 0 else n+1]
    (pointTest C (!pred) C.recipe.oldCommon)) (reply C t n))

def atoms : Atoms B where
  offer c b := optionTest C b (C.alt c b)
  protect b := safeTest C b C.offset

def transitions := moves C.l.back (bound C.layout.dim C.l.new) (program C (atoms C))

theorem pointTest_iff (init : Bool) (e : Env K) (ys : List K)
    (len : ys.length = C.d) (pre qs post : List G)
    (size : qs.length = C.size) :
    (pointTest C init pre.length).holds ν (binders e ys)
      (Valued.coordinate (pre ++ qs ++ post)) ↔
    ∃ (t : Fin C.m → K) (b : Fin C.k → K),
      test (C.region init) e ys ∧
      (∀ j, test (C.matrix j) e (t j::ys)) ∧
      (∀ j, Fiber.Eval (C.basis j) e (b j)) ∧ Start61.values C U e ys t b = qs := by
  rw [pointTest,Forward56.existsTuple_iff]
  apply exists_congr
  intro t
  rw [Forward56.existsTuple_iff]
  apply exists_congr
  intro b
  change (pointBody C init pre.length).holds ν (setup C U e ys t b) _ ↔ _
  rw [pointBody,Valued.Formula.holds,Valued.Formula.holds,graphFor_iff C U init e ys len,
    Forward56.matchQ_iff,Start61.values_eq C U e ys len,Forward56.atSlots_iff]
  · simp only [and_assoc]
  simp [Start61.values,Cert.size,Forward56.valuesOf,size]

variable (paint : Index → B) (tape : Index → Tape (Scalar U)) (g : Entries (Gamma U)) (xs : List Index)
local notation "W" => world (Value55.data xs tape g)
local notation "paintFn" => paint ∘ xs.get
theorem decode
    (pass : Value55.rankHolds ν (transitions C) paint tape g xs)
    (i : Fin xs.length) (pred : Bool) (n : Nat) (le : n ≤ bound C.layout.dim C.l.new)
    (z : Nat → Fin xs.length) (hz : legal C.l.back pred n i z)
    (y : List K) (hy : y.length = C.d)
    (hin : Valued.eval ν (Forward56.bindWorld W y (.base ()) [if pred then z 0 else i])
      (pointTest C (!pred) C.recipe.oldCommon)) :
    ∃ u : Fin C.l.width → K, ∀ b, C.l.prior b = C.l.prior (paint (xs.get i)) →
      ∃ out : List K, out.length = C.d ∧
        let C' := Forward56.bindWorld (Forward56.bindWorld (Forward56.bindWorld W y)
          (List.ofFn u)) out
        Valued.eval ν (C' (.base ()) [i]) ((atoms C).offer (paint (xs.get i)) b) ∧
        ∀ j < n, Valued.eval ν (C' (.base ()) [z (j+1)])
          ((atoms C).protect (paint (xs.get (z (j+1))))) := by
  let ρ := Valued.Indexed.stack (n+1) z (fun _ => i)
  have now : ρ (n+1) = i := by simp [ρ,Valued.Indexed.stack]
  have prev : ρ 0 = z 0 := by simp [ρ,Valued.Indexed.stack]
  have h := visit_at ν W paintFn (fun _ => i) C.l.back _ (program C (atoms C)) (pass i) pred n le z hz
  change (program C (atoms C) pred n).holds ν W (guards paintFn) ρ at h
  simp only [program,Dispatch55.universal,Valued.Indexed.Source.holds,Forward56.fields_iff,
    not_exists,not_and,Classical.not_not,Dispatch55.implies,List.map_cons,List.map_nil] at h
  have h' := h y hy
  rw [apply_ite ρ,now,prev] at h'
  have resp := h' hin
  rw [reply,Forward56.fields_iff] at resp
  obtain ⟨u,len,answers⟩ := resp
  let f : Fin C.l.width → K := fun j => u.get (j.cast len.symm)
  have eq : List.ofFn f = u := by
    apply List.ext_getElem
    · simp [len]
    · intros; simp [f]
  refine ⟨f,fun b hb => ?_⟩
  rw [eq]
  have ans := (guard_at _ _ _ _ _ _ _).mp ((Visit56.all _ _ _ _ _ _).mp answers b (C.l.allB b))
    (by simpa only [now,Function.comp_apply] using hb)
  rw [answer,Forward56.fields_iff] at ans
  obtain ⟨out,sz,both⟩ := ans
  rw [Valued.Indexed.Source.holds] at both
  refine ⟨out,sz,?_,fun j hj => ?_⟩
  · have offer := Visit56.choose _ _ _ _ _ C.l.allB _ _ both.1
    simpa only [Valued.Indexed.Source.holds,List.map_cons,List.map_nil,now,Function.comp_apply] using offer
  · have safe := Visit56.choose _ _ _ _ _ C.l.allB _ _ ((Visit56.all _ _ _ _ _ _).mp both.2 j (List.mem_range.mpr hj))
    have earlier : ρ (j+1) = z (j+1) := by simp [ρ,Valued.Indexed.stack,hj]
    simpa only [Valued.Indexed.Source.holds,List.map_cons,List.map_nil,earlier,Function.comp_apply] using safe

end EH26.Frame.Response62
