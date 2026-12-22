module

public import EH26.Initial54Base
public import EH26.Matrix54Terms

/-! A shared initial point, matrix tuple and basis constants
must realize the common q slots at every choice of lookup position. -/

@[expose] public section
noncomputable section
namespace EH26.Frame.Initial54
open Std Trajectory Gap45 Min47 Cell48 Cells Place49 Sweep49 Natural
open EH26.Sweep.Scalar EH26.Sweep.Scalar.Field.Uni
open Cert50 Linear Sweep51 Option50 Sweep50 Seed48
open scoped Classical
attribute [local instance] Model.field Model.le Model.lt Model.law Model.linear Model.ordered
variable {A B F : Type} [DecidableEq B] [Lean.Grind.Field F] [LT F] [LE F]
  [LawfulOrderLT F] [IsLinearOrder F] [Lean.Grind.OrderedRing F]
  {s : Schedule A} {l : Round A B} {c : Index → B} {v : Index → Tape F}
  {iv : P.IVT F} {J : Window} {deg : Nat} {P : Placed s l c v iv J deg}
  {D : Ready P} (w : Witnesses D)
variable {K : Type} [Lean.Grind.Field K] [LT K] [LE K]
  [LawfulOrderLT K] [IsLinearOrder K] [Lean.Grind.OrderedRing K]

open Valued.Indexed hiding Index

omit [DecidableEq B] in
theorem tuple_iff {I : Type} (u : World Unit I K (Group K)) (g : (List B → Prop) → List I → Prop)
    (ρ : Nat → I) (p : Word53.Source B) (n : Nat) :
    (Sweep53.fields n p).holds (Natural.value K) u g ρ ↔
      ∃ t : Fin n → K, p.holds (Natural.value K) (Sweep53.bindWorld u (List.ofFn t)) g ρ := by
  rw [Sweep53.fields_iff]
  constructor
  · rintro ⟨ys,rfl,h⟩
    have hlist : List.ofFn ys.get = ys := by apply List.ext_getElem <;> simp
    exact ⟨ys.get,by rwa [hlist]⟩
  exact fun ⟨t,h⟩ => ⟨_,List.length_ofFn,h⟩

local notation "cs" => Profile50.coeffs D
local notation "m" => P.m
local notation "d" => P.N.vs.length

def basisName (i : Fin (cs).length) := w.auxiliary.basis ⟨(cs).get i,List.get_mem _ _⟩

def skipN (n : Nat) : Env Term := fun k i j => .var (n+k) i j

def graphFor (init : Bool) : Sentence :=
  .both (Subst.apply (skipN ((cs).length+m)) (w.auxiliary.cell init))
    (.both (Subst.apply (skipN (cs).length) (Matrix54.graph w))
      (every (cs).length fun i => Subst.apply (selectName ((cs).length+(m+d)) i.val)
        (basisName w i)))

def terms (ps : Polys P) :=
  D.V.es.map (expr cs m d) ++ ps.map (fun p => Subst.term (skipN (cs).length) (Matrix54.coeff w p))

def localTest (ps : Polys P) (n : Nat) : Valued.Formula :=
  .both (.pure (graphFor w true)) (matchQ (terms w ps) n)

def source (ps : Polys P) (n : Nat) : Word53.Source B :=
  Sweep53.fields d (Sweep53.fields m (Sweep53.fields (cs).length
    (.neg (.block 1 (.neg (.atom () [0] (localTest w ps n)))))))

def setup (e : Env K) (ys : List K) (t : Fin m → K) (b : Fin (cs).length → K) :=
  binders (binders (binders e ys) (List.ofFn t)) (List.ofFn b)

omit [LE K] [LawfulOrderLT K] [IsLinearOrder K] [Lean.Grind.OrderedRing K] in
theorem graphFor_iff (init : Bool) (e : Env K) (ys : List K) (len : ys.length = d)
    (t : Fin m → K) (b : Fin (cs).length → K) :
    (graphFor w init).holds (ops K) (setup (D:=D) e ys t b) ↔
      test (w.auxiliary.cell init) e ys ∧
      (∀ i, test (w.auxiliary.matrix i) e (t i::ys)) ∧
      ∀ i, Fiber.Eval (basisName w i) e (b i) := by
  let u := binders (binders e ys) (List.ofFn t)
  have z : Subst.Realizes (skipN (cs).length) (setup (D:=D) e ys t b) u := by
    simpa only [List.length_ofFn] using! shifted u (List.ofFn b)
  have k : Subst.Realizes (skipN m) u (binders e ys) := by
    simpa only [List.length_ofFn] using! shifted (binders e ys) (List.ofFn t)
  have g : Subst.Realizes (skipN ((cs).length+(m+d))) (setup (D:=D) e ys t b) e := by
    intro a i j
    have h := shifted e ys a i j
    rw [len] at h
    simp only [skipN,Nat.add_assoc]
    exact (z (m+(d+a)) i j).trans ((k (d+a) i j).trans h)
  rw [graphFor,Sentence.holds,Sentence.holds,Subst.holds z,Matrix54.graph_iff,every_ok]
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

def realized (ps : Polys P) (n : Nat) (r : Index → Tape K)
    (a : Entries (Group K)) (xs : List Index) :=
  ∀ _ : Fin xs.length, ∃ ys : List K, ys.length = d ∧
    ∃ (t : Fin m → K) (b : Fin (cs).length → K), ∀ i : Fin xs.length,
      let x := xs.get i
      let e := read [r x]
      test (w.auxiliary.cell true) e ys ∧
      (∀ j, test (w.auxiliary.matrix j) e (t j::ys)) ∧
      (∀ j, Fiber.Eval (basisName w j) e (b j)) ∧
      atSlots (Valued.coordinate (a.common ++ a.site x)) n
        (valuesOf (setup (D:=D) e ys t b) (terms w ps))

theorem source_iff (ps : Polys P) (n : Nat) (paint : Index → B) (r : Index → Tape K)
    (a : Entries (Group K)) (xs : List Index) :
    Word53.holds (source w ps n) paint r a xs ↔ realized w ps n r a xs := by
  unfold Word53.holds source realized
  apply forall_congr'
  intro _
  rw [Sweep53.fields_iff]
  apply exists_congr
  intro ys
  apply and_congr_right
  intro len
  simp only [tuple_iff,Source.holds,not_exists,Classical.not_not]
  apply exists_congr
  intro t
  apply exists_congr
  intro b
  have z (i : Fin xs.length) :=
    graphFor_iff w true (read [r (xs.get i)]) ys len t b
  unfold setup at z
  simp only [Sweep53.bindWorld,Valued.Indexed.world,Word53.data,List.map_cons,List.map_nil,
    List.flatMap_cons,List.flatMap_nil,List.append_nil,Valued.eval,localTest,
    Valued.Formula.holds,matchQ_iff,setup,z,and_assoc]
  exact ⟨fun h i => h (fun _ => i),fun h ρ => h (ρ 0)⟩

def constants (f : Map P.N.F K) := fun i => f.map ((cs).get i)

theorem values_eq (ps : Polys P) (f : Map P.N.F K) (i : Index)
    (ys : List K) (len : ys.length = d) :
    let e := Profile50.physical D w.samples.positions f i
    valuesOf (setup (D:=D) e ys (Chart50.read D f ys) (constants (D:=D) f)) (terms w ps) =
      readQ D f ps ys := by
  intro e
  have eq : List.ofFn (constants (D:=D) f) = (cs).map f.map := by
    apply List.ext_getElem <;> simp [constants]
  let ts := List.ofFn (Chart50.read D f ys)
  simp only [valuesOf,terms,readQ,List.map_append,List.map_map,Function.comp_def,setup]
  congr 1
  · apply List.map_congr_left
    intro x h
    rw [eq]
    have k := expr_ok f cs e ys ts x (fun _ j => List.mem_flatMap.mpr ⟨x,h,j⟩)
    rw [len,show ts.length = m from List.length_ofFn] at k
    exact congrArg val k
  apply List.map_congr_left
  intro p _
  have z : Subst.Realizes (skipN (cs).length)
      (binders (binders (binders e ys) ts) (List.ofFn (constants (D:=D) f)))
      (binders (binders e ys) ts) := by
    simpa only [List.length_ofFn] using! shifted (binders (binders e ys) ts)
      (List.ofFn (constants (D:=D) f))
  exact congrArg val ((Subst.eval z _).trans (Matrix54.coeff_eq w f i ys len p))

theorem holds (ps : Polys P) (a : Entries (Group (w.U.Power P.N.F))) (xs : List Index) :
    Word53.holds (source w ps a.common.length) (Profile50.colors D) w.lifted
      ((scheme w ps).store l.back a) xs := by
  let f := diagonal w.U (F:=P.N.F)
  let ys := P.N.vs.map f.map
  have len : ys.length = d := List.length_map _
  apply (source_iff w ps _ _ _ _ _).mpr
  intro _
  refine ⟨ys,len,Chart50.read D f ys,constants (D:=D) f,fun i => ?_⟩
  dsimp only
  rw [Sweep53.physical_eq]
  let j := direction l.back (xs.get i)
  obtain ⟨bs,h⟩ := Profile50.Auxiliary.cells D w.samples.positions f w.auxiliary w.ivK
  obtain ⟨rep,hit,basis,dec⟩ := h true j
  refine ⟨(rep.2.2 ys len).mp hit,?_,fun k => (basis _ _).mpr rfl,?_⟩
  · exact (Matrix54.graph_iff w _ _ _).mp
      (Matrix54.graph_actual w f j ys len (dec ys hit).1)
  rw [values_eq w ps f j ys len,Option50.start D f ps w.ivK]
  exact stored a.common (qValues D ps f) _

theorem atSlots_iff (pre qs post zs : List (Group K)) (len : zs.length = qs.length) :
    atSlots (Valued.coordinate (pre ++ qs ++ post)) pre.length zs ↔ zs = qs := by
  constructor
  · intro h
    apply List.ext_getElem len
    intro i a b
    exact (h ⟨i,a⟩).trans ((stored pre qs post ⟨i,b⟩).symm)
  rintro rfl
  exact stored _ _ _

end EH26.Frame.Initial54
