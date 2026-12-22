module

public import EH26.Start61Base

@[expose] public section
set_option maxHeartbeats 1000000
set_option Elab.async false
noncomputable section
set_option linter.unusedSectionVars false
namespace EH26.Frame.Start61
open Std Trajectory Gap45 Min47 Cell48 Cells Place49 Sweep49 Natural
open EH26.Sweep.Scalar EH26.Sweep.Scalar.Field.Uni
open Cert50 Linear Sweep51 Option50 Sweep50 Rank54
open Seed48 hiding sign
open Valued.Indexed hiding Index Source
open Matrix54 Matrix54Span Initial54 Support56 AtlasVisit56
open scoped Classical
open Syntax60 Erdos838.Sweep
variable {A B : Type} (C : Cert A B) {I : Type} (U : Ultra I)
local notation "K" => Scalar U
local notation "V" => valuation U

def graphFor (init : Bool) : Sentence :=
  .both (Subst.apply (skipN (C.k+C.m)) (C.region init))
    (.both (Subst.apply (skipN C.k) (graph C))
      (every C.k fun i => Subst.apply (selectName (C.k+(C.m+C.d)) i.val)
        (C.basis i)))

def terms :=
  C.terms ++ C.polys.map (fun p => Subst.term (skipN C.k) (coeff C p))

def localTest (n : Nat) : Valued.Formula :=
  .both (.pure (graphFor C true)) (matchQ (terms C) n)

def source (n : Nat) : Word53.Source B :=
  Sweep53.fields C.d (Sweep53.fields C.m (Sweep53.fields C.k
    (.neg (.block 1 (.neg (.atom () [0] (localTest C n)))))))

def setup (e : Env K) (ys : List K) (t : Fin C.m → K) (b : Fin C.k → K) :=
  binders (binders (binders e ys) (List.ofFn t)) (List.ofFn b)

theorem graphFor_iff (init : Bool) (e : Env K) (ys : List K) (len : ys.length = C.d)
    (t : Fin C.m → K) (b : Fin C.k → K) :
    (graphFor C init).holds (ops K) (setup C U e ys t b) ↔
      test (C.region init) e ys ∧
      (∀ i, test (C.matrix i) e (t i::ys)) ∧
      ∀ i, Fiber.Eval (C.basis i) e (b i) := by
  let u := binders (binders e ys) (List.ofFn t)
  have z : Subst.Realizes (skipN C.k) (setup C U e ys t b) u := by
    simpa only [List.length_ofFn] using! shifted u (List.ofFn b)
  have k : Subst.Realizes (skipN C.m) u (binders e ys) := by
    simpa only [List.length_ofFn] using! shifted (binders e ys) (List.ofFn t)
  have g : Subst.Realizes (skipN (C.k+(C.m+C.d))) (setup C U e ys t b) e := by
    intro a i j
    have h := shifted e ys a i j
    rw [len] at h
    simp only [skipN,Nat.add_assoc]
    exact (z (C.m+(C.d+a)) i j).trans ((k (C.d+a) i j).trans h)
  rw [graphFor,Sentence.holds,Sentence.holds,Subst.holds z,graph_iff,every_ok]
  apply and_congr _ (and_congr Iff.rfl (forall_congr' _))
  · apply Subst.holds
    intro a i j
    simp only [skipN,Nat.add_assoc]
    exact (z _ _ _).trans (k _ _ _)
  intro i
  apply Subst.holds
  intro a j r
  cases a with
  | succ a => exact g a j r
  | zero =>
    simp only [selectName,Fiber.push,extend]
    split
    · obtain ⟨rfl,rfl⟩ := ‹j = 0 ∧ r = 0›
      exact Matrix54.slot_ok u b i
    split
    · split
      · omega
      rfl
    rfl

def spanSource : Word53.Source B :=
  Sweep53.fields C.m (.neg (.block 1 (.neg (.atom () [0] (.pure (blockTest C))))))

def joint (width : Nat) (n : Nat) : Word53.Source B :=
  .both (specs C width).source (.both (.atom () [0] (.pure (site C)))
    (.both (spanSource C) (source C n)))

theorem span_iff (c' : Index → B) (v' : Index → Tape K)
    (a : Entries (Gamma U)) (xs : List Index) :
    Value55.holds V (spanSource C) c' v' a xs ↔
      ∃ z, ∀ i : Fin xs.length, Common C U (read [v' (xs.get i)]) z := by
  unfold spanSource Value55.holds
  simp only [Forward56.tuple_iff,Valued.Indexed.Source.holds,not_exists,Classical.not_not]
  constructor
  · intro h
    by_cases empty : xs.length = 0
    · exact ⟨fun _ => 0,fun i => False.elim (by have u := i.isLt; omega)⟩
    obtain ⟨z,p⟩ := h ⟨0,Nat.pos_of_ne_zero empty⟩
    exact ⟨z,fun i => (block_iff C U _ _).mp (p (fun _ => i))⟩
  rintro ⟨z,h⟩ _
  exact ⟨z,fun ρ => (block_iff C U _ z).mpr (h (ρ 0))⟩

def values (e : Env K) (ys : List K) (t : Fin C.m → K) (b : Fin C.k → K) :=
  Forward56.valuesOf V (setup C U e ys t b) C.terms ++
    C.polys.map (fun p => Valued.value V (evalPoly C U e t p))

theorem values_eq (e : Env K) (ys : List K) (len : ys.length = C.d)
    (t : Fin C.m → K) (b : Fin C.k → K) :
    Forward56.valuesOf V (setup C U e ys t b) (terms C) = values C U e ys t b := by
  have z : Subst.Realizes (skipN C.k) (setup C U e ys t b)
      (binders (binders e ys) (List.ofFn t)) := by
    simpa only [List.length_ofFn] using! shifted (binders (binders e ys) (List.ofFn t))
      (List.ofFn b)
  simp only [Forward56.valuesOf,terms,values,List.map_append,List.map_map,Function.comp_def,
    Subst.eval z,coeff_ok C U e ys len]


/-- The extra word and ranked response program are left for the transition
decoder. The whole initial block is generated from the certificate. -/
def Shape (width : Nat) (extra : Word53.Source B) (resp : Rank54.Program B) :=
  C.program = Combined55.combine (.both (joint C width C.recipe.oldCommon) extra) resp

def Regular (width : Nat) (tape : Index → Tape K) (xs : List Index) :=
  (specs C width).valid tape xs ∧
  (∀ i : Fin xs.length, Valid C U (read [tape (xs.get i)])) ∧
  (∃ z, ∀ i : Fin xs.length, Common C U (read [tape (xs.get i)]) z)

def Start (tape : Index → Tape K) (xs : List Index) (qs : List (Gamma U)) :=
  ∃ ys : List K, ys.length = C.d ∧
    ∃ (t : Fin C.m → K) (b : Fin C.k → K), ∀ i : Fin xs.length,
      let e := read [tape (xs.get i)]
      test (C.region true) e ys ∧ (∀ j, test (C.matrix j) e (t j::ys)) ∧
      (∀ j, Fiber.Eval (C.basis j) e (b j)) ∧ values C U e ys t b = qs

variable {width : Nat} {extra : Word53.Source B} {resp : Rank54.Program B}

theorem decode (shape : Shape C width extra resp) (law : Valued.Laws V)
    (paint : Index → B) (tape : Index → Tape K) (xs : List Index) (i₀ : Fin xs.length)
    (g : Entries (Gamma U)) (sz : g.common.length = C.recipe.oldCommon + C.size)
    (pass : Rank54.word C.tests C.program (Value55.selected V C.tests paint tape g xs).report) :
    Regular C U width tape xs ∧ Start C U tape xs (g.common.drop C.recipe.oldCommon) ∧
    Value55.holds V extra paint tape g xs ∧ Value55.rankHolds V resp paint tape g xs := by
  unfold Shape at shape
  rw [shape] at pass
  have h := (Combined55.iff_both V law _ _ C.tests (by rw [← shape]; exact List.Subset.refl _)
    paint tape g xs).mp pass
  rw [Forward56.both,joint,Forward56.both,Forward56.both,Forward56.both,
    Forward56.specs_iff,span_iff] at h
  obtain ⟨⟨⟨reg,mat,span,init⟩,aux⟩,tr⟩ := h
  refine ⟨⟨reg,fun i => (site_iff C U _).mp (mat i),span⟩,?_,aux,tr⟩
  specialize init i₀
  rw [source,Forward56.fields_iff] at init
  obtain ⟨ys,len,init⟩ := init
  simp only [Forward56.tuple_iff,Valued.Indexed.Source.holds,not_exists,Classical.not_not] at init
  obtain ⟨t,b,all⟩ := init
  refine ⟨ys,len,t,b,fun i => ?_⟩
  have k := all (fun _ => i)
  change (localTest C C.recipe.oldCommon).holds V
    (setup C U (read [tape (xs.get i)]) ys t b)
    (Valued.coordinate (g.common ++ (g.site (xs.get i) ++ []))) at k
  rw [List.append_nil,localTest,Valued.Formula.holds,Valued.Formula.holds,
    graphFor_iff C U _ _ ys len,Forward56.matchQ_iff,values_eq C U _ ys len] at k
  let pre := g.common.take C.recipe.oldCommon
  let qs := g.common.drop C.recipe.oldCommon
  have old : pre.length = C.recipe.oldCommon := by simp [pre,sz]
  have packet : g.common = pre ++ qs := (List.take_append_drop _ _).symm
  rw [packet,← old,Forward56.atSlots_iff] at k
  · exact ⟨k.1.1,k.1.2.1,k.1.2.2,k.2⟩
  simp [qs,sz,values,Forward56.valuesOf,Cert.size]

end EH26.Frame.Start61
