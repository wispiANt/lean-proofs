module

public import EH26.Order71Report
public import EH26.Race71

/-! Scalar dominance checks for all selected sites of a physical chart.
The same comparisons serve the full report and subreports without marks. -/

@[expose] public section
namespace EH26.Frame.Race71
open Search57 Valued.Indexed Valued.Indexed.Flat
open Std Lean.Grind Linear Trajectory Cert50 Pass62 Describe60
open Sweep.Scalar Sweep.Scalar.Field.Uni R.Enum Truth67
set_option maxHeartbeats 1500000
variable {A B : Type} [DecidableEq B] {k d a n : Nat}
  (o : Sweep.Pivot.OrderTable (Order69.Label a)) (valid : Truth70.Valid o)
  (l : Block k d) (x : Matrix R k d) (h : Independent x l)
  (u : Menu B a) (cs : Fin n → B)

noncomputable def view (is : List (Fin n)) (ms : Marks (Formal Nat R)) : Slate B (Formal Nat R) :=
  ⟨u.common.map (Truth70.eval o l x h n []), is.map fun i =>
    (cs i,(Truth67.slots u (some (cs i))).map (Truth70.eval o l x h n [i.val])),ms⟩

open scoped Classical
private theorem neg {G : Type} [IntModule G] [LE G] [LT G] [LawfulOrderLT G]
    [IsLinearOrder G] [OrderedAdd G] {p q : G} (h : p + -q < 0) : p < q := by grind
include valid in
theorem check (C : Syntax60.Cert A B) (is : List (Fin n)) (ms : Marks (Formal Nat R))
    (ok : Race68.holds x (tests o l u cs C.races is)) :
    C.check (view o l x h u cs is ms).report := by
  intro colors eq row hr r mem
  have e : colors = is.map cs := by
    rw [eq]
    simp [Slate.report,view,Function.comp_def]
  rw [e] at hr
  rw [Dominance53.check_iff]
  intro p hp
  have ord := Order70.ordered o Sweep.Flags.rational valid (id : Fin n → Fin n) (fun _ _ h => h)
  let read := (symbols (basis x l h) (Order70.rankAt o id) (Order70.keys o n) ord).value
  have he (js : List (Fin n)) (z : Expr a) :
      read (column l js z) = Truth70.eval o l x h n (js.map Fin.val) z :=
    Truth70.restrict o l x h valid id (fun _ _ h => h) js z
  have vec : (Race68.cols l u cs is).map read =
      (view o l x h u cs is ms).common ++ (view o l x h u cs is ms).sites.flatMap Prod.snd := by
    simp [Race68.cols,view,List.map_flatMap,List.flatMap_map,Function.comp_def,he]
  rw [← vec]
  have b := (Truth64.row_iff l x h (Order70.keys o n) (Order70.rankAt o id) ord (Race68.cols l u cs is)
    (sum p (times (-1) r.top))).mp (ok _ (List.mem_flatMap.mpr
      ⟨r,List.mem_flatten.mpr ⟨row,hr,mem⟩,List.mem_map.mpr ⟨p,hp,rfl⟩⟩))
  rw [dot_sum,dot_neg] at b
  change dot p ((Race68.cols l u cs is).map read) + -dot r.top ((Race68.cols l u cs is).map read) < 0 at b
  exact neg b


include valid in
theorem physical (C : Syntax60.Cert A B) (f : Nat → B) (ms : Marks (Formal Nat R))
    (ok : Race68.holds x (allTests (n:=n) o l u (fun i => f (pos C.l.back n i.val)) C.races))
    (us : List Index) (sub : us.Sublist (sites n)) :
    C.check (Value55.template (f ∘ pos C.l.back n ∘ ix) us
      (Order71.entries o l x h u C.l.back n f) ms).report := by
  have e : sites n = (List.finRange n).map (fun i : Fin n => Pass62.site i.val) := by
    apply List.ext_getElem
    · simp
    · intro i hi hj
      simp [Pass62.sites]
  rw [e] at sub
  obtain ⟨is,his,rfl⟩ := List.sublist_map_iff.mp sub
  let c := fun i : Fin n => f (pos C.l.back n i.val)
  have hv : Value55.template (f ∘ pos C.l.back n ∘ ix) (is.map fun i : Fin n => Pass62.site i.val)
      (Order71.entries o l x h u C.l.back n f) ms = view o l x h u c is ms := by
    simp [view,Value55.template,Order71.entries,c,List.map_map,Function.comp_def]
  rw [hv]
  apply check o valid
  exact fun _ hm => ok _ (List.mem_flatMap.mpr ⟨is,parts_mem.mpr his,hm⟩)

end EH26.Frame.Race71
