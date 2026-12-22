module

public import EH26.Cert64Compile
public import EH26.Table65Signs

/-! Answer pass with the whole coefficient table generated. The alphabet and
schedule are semantic. Test degrees, word columns and coefficient slots
are computed from the actual prior tests. -/

@[expose] public section
set_option maxHeartbeats 2000000
set_option Elab.async false
noncomputable section
namespace EH26.Frame.Table65
open Trajectory Cert50 Linear Place49 Lead52
open Sweep.Scalar Sweep.Scalar.Field.Uni
open Cert64
open scoped Classical
variable {A B : Type} (s : Schedule A) (l : Round A B) (a : Answer) (p : Step) (T : Tests)

def bound (ts : Tests) := ts.foldr (fun t n => max (degree t.2) n) 0

theorem bounded : ∀ t ∈ T, degree t.2 ≤ bound T := by
  induction T with
  | nil => simp
  | cons t ts ih =>
    intro u hu
    rcases List.mem_cons.mp hu with rfl | m
    · exact Nat.le_max_left _ _
    exact Nat.le_trans (ih _ m) (Nat.le_max_right _ _)

def layout : Seed48.Layout B (width (.play s l) (bound T)) (a.matrix.length+1) where
  dim b := (a.color l b).extra+1
  D b i j := Cert64.bounded _ ((a.color l b).inverse[i.val * width (.play s l) (bound T) + j.val]?.getD 0)
  B b i j := Cert64.bounded _ ((a.color l b).forward[i.val * ((a.color l b).extra+1) + j.val]?.getD 0)
  terms := Place49.terms s l (bound T)

def source : Syntax60.Cert A B where
  s := s
  l := l
  n := width (.play s l) (bound T)
  m := a.matrix.length+1
  d := a.dimension
  k := a.basis.length
  layout := layout s l a T
  ref b shared i :=
    (if shared then (a.color l b).sharedRef else (a.color l b).localRef)[i]?.getD 0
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

def basis : Table64.Basis (source s l a p T) where
  degree := bound T
  pos := by
    obtain ⟨j,_⟩ := Place49.unit s l (bound T)
    exact Nat.lt_of_le_of_lt (Nat.zero_le _) j.isLt
  dim _ := Nat.zero_lt_succ _
  size := rfl
  terms _ := rfl

def polys := Table64.polys (source s l a p T) (basis s l a p T)

def proposal (cs : List B) (t : Term) : Nat :=
  let row := readAt a.proposals (cs.map (ordinal l)) []
  row[(termsAt T cs.length).idxOf t]?.getD 0

def count (cs : List B) := Word53.countNZ ((parts (EH25.SweepOnline.orient l.back cs)).flatMap
    fun us => readAt a.incoming (us.map (ordinal l)) [])

def offsets (C : Syntax60.Cert A B) (n : List B → Nat) : Offsets B where
  count := n
  common := C.recipe.oldCommon + C.size
  initial := C.recipe.oldCommon
  width _ := Fill62.block C
  col _ := C.recipe.oldLocal
  alt c b := C.recipe.oldLocal + C.layout.dim c +
    C.widths (List.append_of_mem (C.l.allB b)).choose

def slots (C : Syntax60.Cert A B) (n : List B → Nat) :=
  (offsets C n).slots C.l.back C.layout.dim C.size

def prepared := Table64.prepare (source s l a p T) (basis s l a p T)
def selected : Syntax60.Cert A B :=
  let D := prepared s l a p T
  let S := slots D (count l a)
  { D with
    slots := S
    rules := .check (fun _ => True) (S.check l.prior l.back)
    target := target (source s l a p T) (ordinal l) (polys s l a p T) a.coefficientSigns }

def finalBasis : Table64.Basis (selected s l a p T) :=
  let L := basis s l a p T
  ⟨L.degree,L.pos,L.dim,L.size,L.terms⟩

def raw := Table64.generate (selected s l a p T) (finalBasis s l a p T) (proposal l a T)

def pass := Round62.compile (raw s l a p T) a.width

theorem generated : Round62.Generated (pass s l a p T) a.width :=
  Round62.generated _ _ (Table64.generated _ _ _ (bounded T))

end EH26.Frame.Table65
