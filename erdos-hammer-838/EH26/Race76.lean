module

public import EH26.Race71Exact
public import EH26.Race71Physical

/-! Dominance on every word of the formal coordinates is the
same statement as dominance on the formal slate of every word. It therefore
follows from dominance on any actual slates whose integer rows have the same
negative signs. The word length may be zero. -/

@[expose] public section
namespace EH26.Frame.Race76
open Std Lean.Grind Linear Cert50 Describe60 Pass62 Truth67
open Sweep.Scalar Sweep.Scalar.Field.Uni R.Enum
open Race71 (Tested tests allTests view)
open scoped Classical
variable {A B : Type} [DecidableEq B] {k d a n : Nat}
  (o : Sweep.Pivot.OrderTable (Order69.Label a)) (valid : Truth70.Valid o)
  (l : Block k d) (x : Matrix R k d) (h : Independent x l)
  (u : Menu B a) (C : Syntax60.Cert A B)

/-- All coordinates read by a row at the selected roles of a word. -/
noncomputable def coords (cs : Fin n → B) (is : List (Fin n)) : List (Formal Nat R) :=
  (view o l x h u cs is []).common ++ (view o l x h u cs is []).sites.flatMap Prod.snd

include valid in
theorem read (cs : Fin n → B) (is : List (Fin n)) :
    (Race68.cols l u cs is).map (symbols (basis x l h) (Order70.rankAt o id) (Order70.keys o n)
      (Order70.ordered o Sweep.Flags.rational valid id fun _ _ h => h)).value =
      coords o l x h u cs is := by
  have he (js : List (Fin n)) (z : Expr a) :
      (symbols (basis x l h) (Order70.rankAt o id) (Order70.keys o n)
        (Order70.ordered o Sweep.Flags.rational valid id fun _ _ h => h)).value (column l js z) =
      Truth70.eval o l x h n (js.map Fin.val) z :=
    Truth70.restrict o l x h valid id (fun _ _ h => h) js z
  simp [coords,Race68.cols,view,List.map_flatMap,List.flatMap_map,Function.comp_def,he]

private theorem neg {G : Type} [IntModule G] [LE G] [LT G] [LawfulOrderLT G]
    [IsLinearOrder G] [OrderedAdd G] {p q : G} : p + -q < 0 ↔ p < q := by grind

include valid in
/-- The scalar tests are exactly the comparisons on formal coordinates. -/
theorem holds_iff (cs : Fin n → B) (is : List (Fin n)) :
    Race68.holds x (tests o l u cs C.races is) ↔
    ∀ row ∈ C.races (is.map cs), ∀ r ∈ row, ∀ p ∈ r.others,
      dot p (coords o l x h u cs is) < dot r.top (coords o l x h u cs is) := by
  have ord := Order70.ordered o Sweep.Flags.rational valid (id : Fin n → Fin n) (fun _ _ h => h)
  have each (r : Dominance53.Race) (p : Row) :=
    Truth64.row_iff l x h (Order70.keys o n) (Order70.rankAt o id) ord (Race68.cols l u cs is)
      (sum p (times (-1) r.top))
  simp only [read o valid l x h u cs is,dot_sum,dot_neg,neg] at each
  simp only [Race68.holds,tests,List.forall_mem_flatMap,List.forall_mem_map,Race71.rows,each,
    List.mem_flatten]
  constructor
  · exact fun g row hr r mem => g r ⟨row,hr,mem⟩
  · rintro g r ⟨row,hr,mem⟩
    exact g row hr r mem

include valid h in
/-- Dominance only on full words, including the empty word. -/
theorem tested_iff :
    Tested o l x u C ↔ ∀ (n : Nat) (cs : Fin n → B),
      Race68.holds x (tests o l u cs C.races (List.finRange n)) := by
  constructor
  · intro ok n cs
    let f := fun i => if q : pos C.l.back (n+1) i < n then cs ⟨_,q⟩ else C.l.dummy
    let ds := fun i : Fin (n+1) => f (pos C.l.back (n+1) i.val)
    have eq : cs = ds ∘ Fin.castSucc := by
      funext i
      simp only [Function.comp_apply,ds,f,inv _ i.castSucc.isLt]
      simp
    rw [eq,Race71.restrict o valid l x h u ds Fin.castSucc (fun _ _ lt => lt) C]
    have sub : (List.finRange n).map Fin.castSucc ∈ parts (List.finRange (n+1)) := by
      rw [parts_mem,List.finRange_succ_last]
      exact List.sublist_append_left ..
    exact fun ts mem => ok (n+1) (Nat.succ_pos _) f ts (List.mem_flatMap.mpr ⟨_,sub,mem⟩)
  · intro ok n _ f
    unfold Race68.holds allTests
    rw [List.forall_mem_flatMap]
    intro is mem
    have ord : is.Pairwise (· < ·) := by
      apply List.Pairwise.sublist (parts_mem.mp mem)
      exact List.pairwise_iff_getElem.mpr fun i j hi hj lt => by simp [lt]
    have lt (i j : Fin is.length) (ij : i < j) : is.get i < is.get j :=
      List.pairwise_iff_getElem.mp ord i.val j.val i.isLt j.isLt ij
    have g := (Race71.restrict o valid l x h u _ is.get lt C (List.finRange is.length)).mp
      (ok is.length ((fun i : Fin n => f (pos C.l.back n i.val)) ∘ is.get))
    have e : (List.finRange is.length).map is.get = is := by
      apply List.ext_getElem <;> simp
    rw [e] at g
    exact g

variable {G : Type} [IntModule G] [LE G] [LT G] [LawfulOrderLT G]
  [IsLinearOrder G] [OrderedAdd G]

/-- For each word and each finite list of rows, some actual selection of the
same colors has no more negative signs than the formal coordinates. The
selection may depend on the rows. This is the output. -/
def Reflects (S : List B → Slate B G → Prop) : Prop :=
  ∀ (n : Nat) (cs : Fin n → B) (tests : List Row), ∃ s, S (List.ofFn cs) s ∧
    ∀ p ∈ tests, dot p (s.common ++ s.sites.flatMap Prod.snd) < 0 →
      dot p (coords o l x h u cs (List.finRange n)) < 0

include valid in
/-- Transfer strict dominance from the actual coordinates to every formal word. -/
theorem transfer (S : List B → Slate B G → Prop) (refl : Reflects o l x h u S)
    (colors : ∀ cs s, S cs s → s.report.colors = cs)
    (wins : ∀ cs s, S cs s → C.check s.report) : Tested o l x u C := by
  apply (tested_iff o valid l x h u C).mpr
  intro n cs
  apply (holds_iff o valid l x h u C cs _).mpr
  obtain ⟨s,hs,sign⟩ := refl n cs ((C.races ((List.finRange n).map cs)).flatten.flatMap
    fun r => r.others.map fun p => sum p (times (-1) r.top))
  intro row hr r mem p hp
  have e : (List.finRange n).map cs = List.ofFn cs := by
    apply List.ext_getElem <;> simp
  have c := wins _ s hs (List.ofFn cs) (colors _ s hs).symm row (e ▸ hr) r mem
  have q := sign (sum p (times (-1) r.top)) (List.mem_flatMap.mpr
    ⟨r,List.mem_flatten.mpr ⟨row,hr,mem⟩,List.mem_map_of_mem hp⟩) (by
    rw [dot_sum,dot_neg]
    exact neg.mpr ((Dominance53.check_iff r s).mp c p hp))
  rw [dot_sum,dot_neg] at q
  exact neg.mp q

end EH26.Frame.Race76
