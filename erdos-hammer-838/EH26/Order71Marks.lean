module

public import EH26.Order71Slots

/-! Lower observations on traversal tuples agree with the ordered marks
on physical tuples, including the zero signs restored by recombination. -/

@[expose] public section
namespace EH26.Frame.Order71
open Std Cert50 Pass62 Describe60
open Report68 (physical)
open Marks68 (observe observations roles_eq colors atVisit signList lookup physical_indices recombine)
open EH25.SweepOnline (orient)
open Sweep.Scalar Sweep.Scalar.Field.Uni R.Enum
section
variable {k d a n A : Nat} {B : Type} [DecidableEq B]
  (o : Sweep.Pivot.OrderTable (Order69.Label a))
  (l : Block k d) (u : Truth67.Menu B a) (T : Tests)
  (back : Bool) (decode : Fin A → B) (f : Nat → B)
variable (x : Matrix R k d) (h : Independent x l)
theorem signs (n : Nat) :
    (marks o l x h u T back n f).map Prod.fst = signList u T (physical back n f) := by
  have e : physical back n f = (List.finRange n).map (f ∘ atVisit back n) := by
    apply List.ext_getElem <;> simp [physical,atVisit]
  unfold signList
  rw [e,parts_map,List.flatMap_map]
  simp only [marks,Word53.labels,List.map_flatMap,List.map_map,Function.comp_def,
    Truth70.mark,lookup,Report68.length,observations,Lead52.termsAt,List.length_map]

variable (val : Truth64.Column (J:=Truth67.Key a) l → Formal Nat R)
  (evaluates : ∀ (is : List (Fin n)) (e : Truth67.Expr a), val (Truth67.column l is e) =
    Truth70.eval o l x h n (is.map Fin.val) e)
  (code : B → Fin A) (inverse : ∀ b, decode (code b) = b)

include evaluates inverse in
theorem onTuple (is : List (Fin n)) :
    let js := orient back (is.map (atVisit back n))
    (observe l u T back decode n js (js.map (code ∘ f))).map val =
      (Cert50.nonzero (((T.filter (fun p => p.1 == is.length)).map fun p => (is,p.2)).map
        (Truth70.mark o l x h u (physical back n f)))) := by
  dsimp only
  simp only [observe,roles_eq,colors _ _ _ _ inverse]
  simp only [observations,Lead52.termsAt,List.length_map,
    List.map_map,Function.comp_def,evaluates,Truth70.mark,lookup,Report68.length]
  generalize T.filter (fun p => p.1 == is.length) = ts
  induction ts with
  | nil => rfl
  | cons p ps ih =>
    simp only [Cert50.nonzero,List.map_cons,List.filterMap_cons] at *
    by_cases h0 : (Truth67.observe u (is.map (fun i => f (atVisit back n i))) p.2).1 = .zero <;> simp [h0] at ih ⊢ <;> exact ih

variable {D L : Type} {r : Nat} (m : Pivot57.Menu A r D L (Fin l.length))

include evaluates inverse in
theorem nonzero_eq (dir : m.back = back) :
    ((m.tuples n).flatMap fun xs =>
      observe l u T back decode n xs (xs.map (code ∘ f))).map val =
    Cert50.nonzero (marks o l x h u T back n f) := by
  rw [marks,Word53.labels,Pivot57.Menu.tuples,dir,physical_indices,parts_map]
  simp only [List.flatMap_map,List.map_flatMap,Cert50.nonzero,List.filterMap_flatMap]
  apply congrArg (fun g => (parts (List.finRange n)).flatMap g)
  funext is
  exact onTuple o l u T back decode f x h val evaluates code inverse is

end

section
open scoped Classical
set_option quotPrecheck false
variable {k d a n A r : Nat} {X B D : Type} [DecidableEq B]
  (o : Sweep.Pivot.OrderTable (Order69.Label a))
  (C : Syntax60.Cert X B) (l : Block k d) (x : Matrix R k d) (h : Independent x l)
  (u : Truth67.Menu B a) (decode : Fin A → B) (code : B → Fin A)
  (m : Pivot57.Menu A r D (Fin a ⊕ Fin a) (Fin l.length))
  (b : Symbols61.Blocks A (Truth67.Key a) (Fin l.length))
  (inverse : ∀ c, decode (code c) = c)
  (dir : m.back = C.l.back)
  (obs : b.observe = observe l u C.tests C.l.back decode n)
  (P : List X → Marks (Formal Nat R)) (f : Nat → B)
local notation "low" => Symbols61.lower m (Fit70.keysFor C.l.back o n) b (basis x l h) n (code ∘ f)
local notation "out" => marks o l x h u C.tests C.l.back n f
local notation "ss" => Incoming64.signs C n P f

include inverse dir obs in
theorem lower_eq : low = Cert50.nonzero out := by
  rw [Symbols61.lower,obs]
  exact nonzero_eq o l u C.tests C.l.back decode f x h _
    (value_column o l x h C.l.back) code inverse m dir

variable (signEq : Incoming64.signs C n P f =
  signList u C.tests (physical C.l.back n f))

include signEq in
theorem signs_eq : ss = (out).map Prod.fst := by
  rw [signEq,← signs o l u C.tests C.l.back f x h n]

include inverse dir obs signEq in
theorem counts : Word53.countNZ ss = (low).length := by
  rw [lower_eq o C l x h u decode code m b inverse dir obs f,
    signs_eq o C l x h u P f signEq,Word53.count_ok]

include inverse dir obs signEq in
theorem mark_eq : Symbols62.mark ss low = out := by
  rw [lower_eq o C l x h u decode code m b inverse dir obs f,
    signs_eq o C l x h u P f signEq]
  apply recombine
  intro q hq
  obtain ⟨p,_,rfl⟩ := List.mem_map.mp hq
  intro hz
  exact Truth70.zero o l x h u _ p hz

end
end EH26.Frame.Order71
