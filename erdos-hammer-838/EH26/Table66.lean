module

public import EH26.Rank65
public import EH26.Table65

/-! Executable reconstruction on a schedule with decidable alphabets.
The ordinal and alphabet prefix are computation parameters so the same
code specializes to the semantic definitions. -/

@[expose] public section
set_option maxHeartbeats 3000000
set_option Elab.async false
namespace EH26.Frame.Table66
open Trajectory Cert50 Linear Place49 Lead52
open Sweep.Scalar Sweep.Scalar.Field.Uni
open Cert64
open Table65 (target bound)
variable {A B : Type} (s : Schedule A) (l : Round A B) (a : Answer) (p : Step) (T : Tests)
    (name : B → Nat) (pre : B → List B)

def color (b : B) := a.colors[name b]?.getD ({} : Color)

def layout : Seed48.Layout B (width (.play s l) (Table65.bound T)) (a.matrix.length+1) where
  dim b := (color a name b).extra+1
  D b i j := Cert64.bounded _ ((color a name b).inverse[i.val * width (.play s l) (Table65.bound T) + j.val]?.getD 0)
  B b i j := Cert64.bounded _ ((color a name b).forward[i.val * ((color a name b).extra+1) + j.val]?.getD 0)
  terms := Place49.terms s l (Table65.bound T)

def source : Syntax60.Cert A B where
  s := s
  l := l
  n := width (.play s l) (Table65.bound T)
  m := a.matrix.length+1
  d := a.dimension
  k := a.basis.length
  layout := layout s l a T name
  ref b shared i :=
    (if shared then (color a name b).sharedRef else (color a name b).localRef)[i]?.getD 0
  matrix := (a.scalar :: a.matrix).get
  basis := a.basis.get
  region first := if first then a.first else a.region
  terms := a.terms
  polys := []
  target _ := .zero
  program := .literal true
  priorTests := T
  slots := ⟨fun _ _ _ _ => [],fun _ _ _ => []⟩
  rules := .check (fun _ => True) (fun _ _ => True)
  recipe := ⟨p.oldCommon,p.oldLocal,fun _ => []⟩
  names _ := []
  races _ := []

def basis : Table64.Basis (source s l a p T name) where
  degree := Table65.bound T
  pos := by
    obtain ⟨j,_⟩ := Place49.unit s l (Table65.bound T)
    exact Nat.lt_of_le_of_lt (Nat.zero_le _) j.isLt
  dim _ := Nat.zero_lt_succ _
  size := rfl
  terms _ := rfl

def polys := Table64.polys (source s l a p T name) (basis s l a p T name)

def proposal (cs : List B) (t : Term) : Nat :=
  let row := readAt a.proposals (cs.map name) []
  row[(termsAt T cs.length).idxOf t]?.getD 0

def count (cs : List B) := Word53.countNZ ((parts (EH25.SweepOnline.orient l.back cs)).flatMap
    fun us => readAt a.incoming (us.map name) [])

def offsets (C : Syntax60.Cert A B) (n : List B → Nat) : Offsets B where
  count := n
  common := C.recipe.oldCommon + C.size
  initial := C.recipe.oldCommon
  width _ := Fill62.block C
  col _ := C.recipe.oldLocal
  alt c b := C.recipe.oldLocal + C.layout.dim c +
    C.widths (pre b)

def slots (C : Syntax60.Cert A B) (n : List B → Nat) :=
  (offsets pre C n).slots C.l.back C.layout.dim C.size

def prepared := Table64.prepare (source s l a p T name) (basis s l a p T name)
def selected : Syntax60.Cert A B :=
  let D := prepared s l a p T name
  let S := slots pre D (count l a name)
  { D with
    slots := S
    rules := .check (fun _ => True) (S.check l.prior l.back)
    target := target (source s l a p T name) name (polys s l a p T name) a.coefficientSigns }

def finalBasis : Table64.Basis (selected s l a p T name pre) :=
  let L := basis s l a p T name
  ⟨L.degree,L.pos,L.dim,L.size,L.terms⟩

def rawFrom [DecidableEq B] := Table64.generate (selected s l a p T name pre) (finalBasis s l a p T name pre) (proposal a T name)

def prefixOf [DecidableEq B] (bs : List B) (b : B) := bs.take (bs.idxOf b)

def raw [DecidableEq B] := rawFrom s l a p T l.new.idxOf (prefixOf l.new)

def atoms [DecidableEq B] (C : Syntax60.Cert A B) : Response55.Atoms B where
  offer c b := Response62.optionTest C b (C.offset + C.layout.dim c + C.widths (prefixOf C.l.new b))
  protect b := Response62.safeTest C b C.offset

def input [DecidableEq A] [DecidableEq B] (C : Syntax60.Cert A B) (w : Nat) : Search58.Input B where
  common := .both (Start61.joint C w C.recipe.oldCommon) (Response62.source C)
  back := C.l.back
  cap := bound C.layout.dim C.l.new
  dim := C.d
  width := C.l.width
  colors := C.l.new
  compatible b t := decide (C.l.prior b = C.l.prior t)
  incoming init := Response62.pointTest C init C.recipe.oldCommon
  tests := atoms C

def program [DecidableEq A] [DecidableEq B] := (input (raw s l a p T) a.width).compile

theorem prefix_eq [DecidableEq B] (nd : l.new.Nodup) (b : B) :
    prefixOf l.new b = (List.append_of_mem (l.allB b)).choose := by
  obtain ⟨tail,h⟩ := (List.append_of_mem (l.allB b)).choose_spec
  generalize (List.append_of_mem (l.allB b)).choose = xs at *
  rw [h] at nd ⊢
  have miss : b ∉ xs := fun m => (List.nodup_append.mp nd).2.2 b m b (.head _) rfl
  simp only [prefixOf,List.idxOf_append,if_neg miss,List.idxOf_cons_self,Nat.zero_add,List.take_left]

theorem raw_eq [inst : DecidableEq B] (nd : l.new.Nodup) :
    raw s l a p T = Table65.raw s l a p T := by
  unfold raw
  rw [show prefixOf l.new = _ from funext (prefix_eq l nd)]
  have eq : inst = Classical.typeDecidableEq B := Subsingleton.elim _ _
  cases eq
  rfl

theorem input_eq [DecidableEq A] [DecidableEq B] (C : Syntax60.Cert A B) (w : Nat)
    (nd : C.l.new.Nodup) : input C w = Rank65.input C w := by
  unfold input Rank65.input
  have he : atoms C = Response62.atoms C := by
    simp only [atoms,Response62.atoms,prefix_eq C.l nd,Syntax60.Cert.alt]
  rw [he]

theorem program_eq [DecidableEq A] [DecidableEq B] (nd : l.new.Nodup) :
    program s l a p T = Rank65.program (Table65.raw s l a p T) a.width := by
  rw [program,raw_eq _ _ _ _ _ nd,input_eq _ _ nd]
  rfl

def compile [DecidableEq B] (C : Syntax60.Cert A B) (w : Nat) : Syntax60.Cert A B :=
  { C with program := Combined55.combine
              (.both (Start61.joint C w C.recipe.oldCommon) (Response62.source C))
              (Rank54.moves C.l.back (bound C.layout.dim C.l.new) (Response62.program C (atoms C))) }

def pass [DecidableEq B] := compile (raw s l a p T) a.width

theorem compile_eq [DecidableEq B] (C : Syntax60.Cert A B) (w : Nat) (nd : C.l.new.Nodup) :
    compile C w = Round62.compile C w := by
  have he : atoms C = Response62.atoms C := by
    simp only [atoms,Response62.atoms,prefix_eq C.l nd,Syntax60.Cert.alt]
  unfold compile
  rw [he]
  rfl

theorem pass_eq [DecidableEq B] (nd : l.new.Nodup) :
    pass s l a p T = Table65.pass s l a p T := by
  rw [pass,raw_eq _ _ _ _ _ nd,compile_eq _ _ nd]
  rfl

end EH26.Frame.Table66
