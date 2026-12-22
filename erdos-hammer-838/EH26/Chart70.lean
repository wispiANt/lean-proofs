module

public import EH26.Truth70

/-! A finite table of slot expressions and observations. Reading at physical
ranks and generating local charts use the same table, including fallback
on missing observations and suppression of the zero sign. -/

@[expose] public section
namespace EH26.Frame.Truth70
open Std Lean.Grind Cert50 Describe60 Valued.Indexed.Flat
open Sweep.Scalar Sweep.Scalar.Field.Uni R.Enum
open Sweep.Scalar.Field (Sign Tree)
variable {k d a n : Nat} {C : Type} [DecidableEq C]

open Truth67 (Menu column observe)
variable (o : Sweep.Pivot.OrderTable (Order69.Label a))
variable (l : Block k d) (x : Matrix R k d) (h : Independent x l)
  (u : Menu C a) (cs : List C)

def charts (b : Pattern C) : Truth66.Chart l (Truth67.Key a) b where
  keys := Order70.keys o b.r
  common := u.common.map (column l (n:=b.r) [])
  site i := (Truth67.slots u b.colors[i.val]?).map (column l [i])
  mark t :=
    let is := Word53.cover b.order
    let v := observe u (Truth66.colors b is) t
    (v.1,column l is v.2)

open scoped Classical

noncomputable def mark (p : Word53.Label n) : Sign × Formal Nat R :=
  let v := observe u (p.1.filterMap fun i => cs[i.val]?) p.2
  (v.1,eval o l x h cs.length (p.1.map Fin.val) v.2)

noncomputable def slate (T : Tests) : Slate C (Formal Nat R) where
  common := u.common.map (eval o l x h cs.length [])
  sites := cs.zipIdx.map fun v => (v.1,(Truth67.slots u (some v.1)).map (eval o l x h cs.length [v.2]))
  tests := (Word53.labels T cs.length).map (mark o l x h u cs)

variable (T : Tests)
local notation "w" => slate o l x h u cs T

theorem colors : (w).report.colors = cs := by
  simp [slate,Slate.report,Function.comp_def]

theorem marks : (w).tests = (Word53.labels T (w).report.colors.length).map (mark o l x h u cs) := by
  rw [colors]
  rfl

theorem zero (p : Word53.Label n) : (mark o l x h u cs p).1 = .zero →
    (mark o l x h u cs p).2 = 0 := by
  simp only [mark,observe]
  split
  · exact fun _ => rfl
  split
  · exact fun _ => rfl
  · exact fun eq => False.elim (by contradiction)

theorem sites (i : Fin (w).report.colors.length) :
    (((w).sites.map Prod.snd)[i.val]?).getD [] =
      (Truth67.slots u (some ((w).report.colors.get i))).map (eval o l x h cs.length [i.val]) := by
  have hi : i.val < cs.length := Nat.lt_of_lt_of_eq i.isLt (congrArg List.length (colors o l x h u cs T))
  simp [slate,Slate.report,Function.comp_def,hi]
  congr 3
  erw [List.get_eq_getElem]; simp

theorem realizes (ord : Valid o) (b : Pattern C) (f : Fin b.r → Fin (w).report.colors.length)
    (inc : ∀ i j, i < j → f i < f j)
    (col : ∀ i, b.colors[i.val]? = some ((w).report.colors.get (f i))) :
    Truth66.Realizes l x h T (charts o l u) (w) (mark o l x h u cs) b f := by
  have len := congrArg List.length (colors o l x h u cs T)
  refine ⟨Order70.rankAt o f,Order70.ordered o Sweep.Flags.rational ord f inc,?_,?_,?_⟩
  · simp only [charts,List.map_map,Function.comp_def,restrict o l x h ord f inc]
    simp [slate,Slate.report,Function.comp_def]
  · intro i
    rw [sites]
    simp only [charts,col,List.map_map,Function.comp_def,restrict o l x h ord f inc,
      List.map_cons,List.map_nil,len]
  · intro t _
    have eq (i : Fin b.r) : b.colors[i.val]? = cs[(f i).val]? := by
      rw [col]
      have e := congrArg (fun xs => xs[(f i).val]?) (colors o l x h u cs T)
      simp only [List.getElem?_eq_getElem (f i).isLt] at e
      exact e
    simp only [charts,mark,Truth66.colors,List.filterMap_map,List.map_map,Function.comp_def,
      eq,restrict o l x h ord f inc,len]

end EH26.Frame.Truth70

/-! An accepted job for this generated physical slate needs no additional
occurrence, sign or alignment premises beyond validity of the physical order. -/
namespace EH26.Frame.Truth70
open Std Trajectory Cert50 Cert64 Describe60
open Sweep.Scalar Sweep.Scalar.Field.Uni R.Enum
open Valued.Indexed Valued.Indexed.Flat

open Truth67 (Menu)
variable {A B : Type} [DecidableEq A] [DecidableEq B] {a : Nat}
  (o : Sweep.Pivot.OrderTable (Order69.Label a))
  (s : Schedule A) (l : Round A B) (ans : Answer) (p : Step) (T : Tests)
  (b : Base) (block : Block b.rows b.cols)
  (u : Menu B a) (cs : List B) (x : b.pattern.Data)
  (ts : List Step) (endTests : Tests) (jobs : List (Truth65.Job b.alphabet))
local notation "P" => Table65.pass s l ans p T

def job := Join66.job s l ans p T b block (charts o block u)

theorem validate (ord : Valid o)
    (check : Table66.checked s l ans p T = true) (size : p.alphabet ≤ b.alphabet)
    (ok : (Truth65.assemble b ts endTests jobs).description.Accepts x)
    (included : job o s l ans p T b block u ∈ jobs)
    (mem : block ∈ b.lists) :
    Round62.Generated (P) ans.width ∧
      Rank54.word (P).tests (P).program
        (slate o block x (ok.1.2.1 block mem) u cs (P).tests).report := by
  let h := ok.1.2.1 block mem
  apply Join66.validate s l ans p T b block (charts o block u) x ts endTests jobs
    _ (mark o block x h u cs) check size ok included mem
    (marks o block x h u cs (P).tests) (zero o block x h u cs)
  generalize Join65.ranked s l ans p T = prog
  induction prog with
  | literal | guard => trivial
  | both _ _ ih jh => exact ⟨ih,jh⟩
  | neg _ ih | block _ _ ih => exact ih
  | atom => exact fun z _ f inc col => realizes o block x h u cs (P).tests ord z f inc col

end EH26.Frame.Truth70
