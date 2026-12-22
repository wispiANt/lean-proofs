module

public import EH26.Finish61

@[expose] public section
set_option maxHeartbeats 1000000
set_option Elab.async false
noncomputable section
set_option linter.unusedSectionVars false
namespace EH26.Frame.Fill62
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

/-! Coefficient certificates without a placed profile. The algebraic
identities quantify over arbitrary fields and matrix entries. Race and
recipe rows are both computed from the same coefficient choice. -/
variable (cs : List B)
abbrev Code := Env (Coeff50.Entry C.layout) × Term
abbrev Role := Key (fun i => C.layout.dim (cs.get i))
def block := C.recipe.oldLocal + (C.l.new.map C.layout.dim).sum + C.widths C.l.new
def address (i : Fin cs.length) (j : Fin (C.layout.dim (cs.get i))) :=
  i.val * block C + (C.recipe.oldLocal + j.val)

def chart (code : Role C cs → Code C) (start : Role C cs) (idx : Role C cs → Nat) :
    Coeff55.Data (fun i => C.layout.dim (cs.get i)) where
  keys := enumerate (List.finRange cs.length) start
  unique := enumerate_unique _ rows_distinct _
  full j := all_keys _ _ _ fun r h => False.elim (h (by simp [List.finRange]))
  label j := C.target (code j)
  slot j := C.recipe.oldCommon + (C.terms.length + idx j)
  coord := address C cs

def columns {F : Type} (E : Coeff50.Entry C.layout → F) :
    Inverse F (fun i => C.layout.dim (cs.get i)) (fun _ => C.n) :=
  fun i j k => E ⟨cs.get i,k,j⟩

def evalCode {F : Type} [Lean.Grind.Field F] [LT F] (E : Coeff50.Entry C.layout → F)
    (p : Code C) := p.2.eval (ops F) (fun d i j => E (p.1 d i j))

def Valid (t : Term) (code : Role C cs → Code C) :=
  ∀ (F : Type) [Lean.Grind.Field F] [LT F],
    ∃ T, Multilinear T ∧
      (∀ E : Coeff50.Entry C.layout → F, evalCode C E ∘ code = coefficient T (columns C cs E)) ∧
      ∀ tape : Fin cs.length → Tape F, (∀ i, Typed (.play C.s C.l) (tape i)) →
        T (fun i j => (C.layout.terms j).eval (ops F) (Place49.row C.s (tape i))) =
          t.eval (ops F) (Trajectory.read (List.ofFn tape))

structure Line where
  term : Term
  code : Role C cs → Code C
  valid : Valid C cs term code
  start : Role C cs
  idx : Role C cs → Nat
  cover : ∀ j, C.polys[idx j]? = some (code j)
  choice : Coeff55.Choice (chart C cs code start idx)

variable {C cs}
def Line.recipe (line : Line C cs) :=
  Coeff55.entry _ (List.finRange cs.length) (C.recipe.oldCommon + C.size) line.choice

def Line.races (line : Line C cs) :=
  Coeff55.races _ (List.finRange cs.length) (C.recipe.oldCommon + C.size) line.choice

variable (C cs)

def Table := ∀ cs : List B, ∃ rows : List (Line C cs),
  rows.map Line.term = C.names cs ∧ rows.map Line.recipe = C.recipe.table cs ∧
  rows.map Line.races = C.races cs

variable (tp : Nat → Tape (Scalar U)) (base : Fin C.m → Scalar U) (y : State C U)
local notation "E" => read [tp 0]
local notation "G" => Gamma U
local notation "dim" => fun i => C.layout.dim (cs.get i)

theorem candidate (line : Line C cs)
    (good : frameAt C U base E y.1.1 y.1.2)
    (pre : List G) (old : pre.length = C.recipe.oldCommon)
    (r : Slate B G) (packed : r.common = pre ++ proposed C U tp y)
    (u : Columns K dim)
    (coord : ∀ i j, (r.sites.flatMap Prod.snd)[address C cs i j]? =
        some ((V).val (u i j))) :
    Coeff55.ReadsAt (chart C cs line.code line.start line.idx) (C.recipe.oldCommon + C.size)
      V (Forward56.identityHom G) (evalPoly C U E y.1.2 ∘ line.code) u r := by
  refine ⟨?_,fun j => (good.2.1.2.2 _ (List.mem_of_getElem? (line.cover j))).symm,?_,coord⟩
  · simp [packed,Syntax60.proposed,Forward56.valuesOf,old,Cert.size]
  intro j nz
  have ne : evalPoly C U E y.1.2 (line.code j) ≠ 0 := by
    intro h
    exact nz ((good.2.1.2.2 _ (List.mem_of_getElem? (line.cover j))).symm.trans
      ((Coeff55.sign_zero _).mpr h))
  change r.common[C.recipe.oldCommon + (C.terms.length + line.idx j)]? =
    some ((V).val (evalPoly C U E y.1.2 (line.code j)))
  rw [packed,← old,List.getElem?_append_right (Nat.le_add_right _ _),Nat.add_sub_cancel_left]
  unfold Syntax60.proposed Forward56.valuesOf
  rw [List.getElem?_append_right (by simp),List.length_map,
    Nat.add_sub_cancel_left,List.getElem?_map,line.cover]
  simp [Valued.value,ne]

theorem decode (table : Table C)
    (good : frameAt C U base E y.1.1 y.1.2)
    (pre : List G) (old : pre.length = C.recipe.oldCommon)
    (r : Slate B G) (packed : r.common = pre ++ Syntax60.proposed C U tp y)
    (colors : cs = r.report.colors) (ok : C.check r.report)
    (u : Columns K dim) (pos : ∀ i j, 0 < u i j)
    (coord : ∀ i j, (r.sites.flatMap Prod.snd)[address C cs i j]? =
        some ((V).val (u i j)))
    (tape : Fin cs.length → Tape K) (typed : ∀ i, Typed (.play C.s C.l) (tape i))
    (recon : ∀ i, applyMat (writeMat C U E y.1.2 (cs.get i)) (u i) =
      fun j => (C.layout.terms j).eval (ops K) (Place49.row C.s (tape i))) :
    C.recipe.fill (Linear.divisible U) r.common r.sites =
      (C.names cs).map (fun p =>
        let z := p.eval (ops K) (Trajectory.read (List.ofFn tape))
        (sign z,Valued.value V z)) := by
  obtain ⟨rows,names,recipe,races⟩ := table cs
  change cs = r.sites.map Prod.fst at colors
  simp only [Recipe.fill,← colors,← recipe,← names,List.map_map,Function.comp_def]
  apply List.map_congr_left
  intro line mem
  have link := candidate C U cs tp base y line good pre old r packed u coord
  have pass := ok cs colors line.races (races ▸ List.mem_map_of_mem mem)
  have eq := Coeff55.sound (List.finRange cs.length) link pos line.choice pass (Linear.divisible U)
  let mat := fun x : Coeff50.Entry C.layout => writeMat C U E y.1.2 x.b x.i x.j
  obtain ⟨T,lin,coeff,actual⟩ := line.valid K
  have identity : assemble (columns C cs mat) u =
      fun i j => (C.layout.terms j).eval (ops K) (Place49.row C.s (tape i)) := by
    funext i j
    rw [← congrFun (recon i) j]
    unfold assemble applyMat columns mat
    simp only [Lean.Grind.CommSemiring.mul_comm]
  have evaluate := actual tape typed
  rw [← identity,lin.expansion _ _ _ rows_distinct (fun i => by simp [List.finRange]) line.start,
    ← coeff mat] at evaluate
  rw [← evaluate]
  exact eq

end EH26.Frame.Fill62
