module

public import EH26.Race69
public import EH26.Truth70

/-! Dominance is local to the selected roles. Read a short list of columns
at the ranks of any increasing occurrence, and compare it with the columns
at those same positions in the full word. The corresponding scalar signs
agree even though the lists of symbol coefficients need not have equal
lengths. -/

@[expose] public section
namespace EH26.Frame.Race71
open Std Lean.Grind Cert50 Describe60 Pass62 Truth67
open Sweep.Scalar Sweep.Scalar.Field.Uni R.Enum
open scoped Classical
variable {A B : Type} [DecidableEq B] {k d a n m : Nat}
  (o : Sweep.Pivot.OrderTable (Order69.Label a)) (valid : Truth70.Valid o)
  (l : Block k d) (x : Matrix R k d) (h : Independent x l)
  (u : Menu B a) (cs : Fin n → B)
  (f : Fin m → Fin n) (inc : ∀ i j, i < j → f i < f j)

def rows (is : List (Fin n)) (r : Dominance53.Race) : List (List Term) :=
  r.others.map fun p => Truth64.terms l (Order70.keys o n)
    (Pivot54.combine (Race68.cols l u cs is) (Linear.sum p (Linear.times (-1) r.top)))

def tests (races : List B → List (List Dominance53.Race)) (is : List (Fin n)) :=
  (races (is.map cs)).flatten.flatMap (rows o l u cs is)

def allTests (races : List B → List (List Dominance53.Race)) :=
  (parts (List.finRange n)).flatMap (tests o l u cs races)

theorem columns (is : List (Fin m)) :
    (Race68.cols l u (cs ∘ f) is).map
        (symbols (basis x l h) (Order70.rankAt o f) (Order70.keys o m) (Order70.ordered o Sweep.Flags.rational valid f inc)).value =
      (Race68.cols l u cs (is.map f)).map
        (symbols (basis x l h) (Order70.rankAt o id) (Order70.keys o n)
          (Order70.ordered o Sweep.Flags.rational valid id fun _ _ lt => lt)).value := by
  simp only [Race68.cols,List.map_append,List.map_flatMap,List.flatMap_map,List.map_map,
    Function.comp_def,Truth70.restrict o l x h valid f inc,
    Truth70.restrict o l x h valid (id : Fin n → Fin n) (fun _ _ lt => lt),
    List.map_nil,List.map_cons,id_eq]

include valid h inc in
theorem sign (is : List (Fin m)) (p : Linear.Row) :
    Search57.below ((Truth64.terms l (Order70.keys o m)
      (Pivot54.combine (Race68.cols l u (cs ∘ f) is) p)).map (Term.eval (ops R) (envM x))) ↔
    Search57.below ((Truth64.terms l (Order70.keys o n)
      (Pivot54.combine (Race68.cols l u cs (is.map f)) p)).map (Term.eval (ops R) (envM x))) := by
  rw [Truth64.row_iff l x h _ (Order70.rankAt o f) (Order70.ordered o Sweep.Flags.rational valid f inc),
    Truth64.row_iff l x h _ (Order70.rankAt o id) (Order70.ordered o Sweep.Flags.rational valid id fun _ _ lt => lt),columns o valid l x h u cs f inc]

variable (C : Syntax60.Cert A B)

include valid h inc in
theorem restrict (is : List (Fin m)) :
    Race68.holds x (tests o l u (cs ∘ f) C.races is) ↔
    Race68.holds x (tests o l u cs C.races (is.map f)) := by
  simp only [Race68.holds,tests,List.map_map,List.forall_mem_flatMap,rows,
    List.forall_mem_map]
  exact forall_congr' fun r => forall_congr' fun _ => forall_congr' fun p =>
    forall_congr' fun _ => sign o valid l x h u cs f inc is _

open Race69 (atColor Supported generated)

def scalar : Sentence :=
  .all (C.priorTests.map Prod.fst) fun m =>
    .all (Lead52.patterns C.l.new m) fun bs =>
      .all (tests o l u (atColor C m bs) C.races (List.finRange m)) Search57.negative

theorem scalar_iff :
    (scalar o l u C).holds (ops R) (envM x) ↔
      ∀ m ∈ C.priorTests.map Prod.fst, ∀ bs ∈ Lead52.patterns C.l.new m,
      Race68.holds x (tests o l u (atColor C m bs) C.races (List.finRange m)) := by
  simp only [scalar,Sentence.all_iff,Search57.negative_iff,Race68.holds]

include valid h in
theorem all (supp : Supported C) (ok : (scalar o l u C).holds (ops R) (envM x)) :
    Race68.holds x (allTests o l u cs C.races) := by
  unfold Race68.holds allTests
  rw [List.forall_mem_flatMap]
  intro is mem
  by_cases ar : is.length ∈ C.priorTests.map Prod.fst
  · have ord : is.Pairwise (· < ·) := by
      apply List.Pairwise.sublist (parts_mem.mp mem)
      exact List.pairwise_iff_getElem.mpr fun i j hi hj lt => by simp [lt]
    have lt (i j : Fin is.length) (ij : i < j) : is.get i < is.get j :=
      List.pairwise_iff_getElem.mp ord i.val j.val i.isLt j.isLt ij
    have listed : is.map cs ∈ Lead52.patterns C.l.new is.length := by
      simpa only [List.length_map] using Lead52.listed (is.map cs) C.l.new C.l.allB
    have b := (scalar_iff o l x u C).mp ok is.length ar _ listed
    have col : atColor C is.length (is.map cs) = cs ∘ is.get := by
      funext i
      simp [atColor,i.isLt]
    rw [col] at b
    have a := (restrict o valid l x h u cs is.get lt C (List.finRange is.length)).mp b
    have e : (List.finRange is.length).map is.get = is := by
      apply List.ext_getElem <;> simp
    rw [e] at a
    exact a
  · have e := supp (is.map cs) (by simpa only [List.length_map] using ar)
    simp [tests,e]

section
variable (s : Trajectory.Schedule A) (z : Trajectory.Round A B)
  (ans : Cert64.Answer) (step : Cert64.Step) (T : Tests)
local notation "P" => Table65.pass s z ans step T

include valid h in
theorem sound (ok : (scalar o l u (P)).holds (ops R) (envM x)) (n : Nat) (f : Nat → B) :
    Race68.holds x (allTests (n:=n) o l u
      (fun i => f (pos (P).l.back n i.val)) (P).races) :=
  all o valid l x h u _ _ (generated s z ans step T) ok

end
end EH26.Frame.Race71
