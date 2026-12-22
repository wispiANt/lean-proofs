module

public import EH26.Fit70Keys
public import EH26.Order71Report
public import EH26.Pivot69Match

/-! Reordering the key list leaves the projection names unchanged. The
ordered evaluator and the symbolic columns now use exactly the same rank. -/

@[expose] public section
namespace EH26.Frame.Order71
open Std Describe60 Pass62
open scoped Classical
open Sweep.Scalar Sweep.Scalar.Field.Uni R.Enum
variable {k d n a c : Nat} (o : Sweep.Pivot.OrderTable (Order69.Label a))
  (l : Block k d)

theorem matched (u : Truth67.Menu B a) [DecidableEq B] (T : Cert50.Tests) (back : Bool)
    (decode : Fin c → B) (rows : Slots68.Rows c a) (legal : Fin c → Fin c → Bool)
    (n : Nat) (ok : Pivot69.Aligned u T back decode rows legal) :
    Pivot67.Matches legal (Pivot69.menu l u T back decode rows legal) (Fit70.keysFor back o n)
      (Slots68.blocks l n back rows (Marks68.observe l u T back decode n)) n := by
  have old := Pivot69.matched l u T back decode rows legal n ok
  exact ⟨old.tests,old.here,old.past,old.last⟩

variable (x : Matrix R k d) (h : Independent x l)

theorem value_column (back : Bool) (is : List (Fin n)) (e : Truth67.Expr a) :
    Symbols61.value (Fit70.keysFor back o n) (basis x l h) (Truth67.column l is e) =
      Truth70.eval o l x h n (is.map Fin.val) e := by
  unfold Symbols61.value
  have z := ((symbols (basis x l h) (rank (Order70.keys o n)) (Order70.keys o n)
    (descending _ (Order70.nodup o n))).side []).at_zero
  induction e with
  | empty => exact z
  | common j v =>
    rw [Truth67.column,Truth70.eval]
    exact Truth67.one l x h _ (Order70.keys o n) _ (0,j) ((Order70.mem o _).mpr (Nat.zero_le n)) v
  | role i j v =>
    rw [Truth67.column,Truth70.eval,List.getElem?_map]
    cases is[i]? with
    | none => exact z
    | some u =>
      exact Truth67.one l x h _ (Order70.keys o n) _ (u.val+1,j) ((Order70.mem o _).mpr u.isLt) v
  | sum p q ih jh => rw [Truth67.column,Truth70.eval,Pivot58.Symbols.sum_eq,ih,jh]

open Slots68 (Rows blocks roles menu)
open Trajectory
open Truth67 (Expr)
set_option quotPrecheck false
variable {A B I : Type} {b : Nat} (n : Nat)
  (C : Syntax60.Cert A B) (code : B → Fin b) (rows : Rows b a)
  (obs : List Nat → List (Fin b) → List (Truth64.Column (J:=Truth67.Key a) l))
  (observations : List (List B × Term × Field.Sign × Expr a)) (old : Nat → A) (f : Nat → B)

noncomputable def pre (_as : List A) (bs : List B) : Cert50.Entries (Formal Nat R) where
  common := (rows.oldCommon.map (Truth70.eval o l x h n []))
  site y := ((rows.oldLocal (code (bs[ix y]?.getD C.l.dummy))).map
    (Truth70.eval o l x h n [ix y]))

local notation "E" => Chain68.entries C (pre o l x h n C code rows) (Fit70.keysFor C.l.back o n)
  (blocks l n C.l.back rows obs) (basis x l h) code (Chain65.word n old) (Chain68.physical C n f)
local notation "W" => entries o l x h (menu C code rows observations) C.l.back n f

theorem sizes (U : Ultra I) (hn : 0 < n) (old : Nat → A) (shape : Slots68.Shape C code rows) :
    Symbols62.Sizes C U (Pass62.input C U hn old
      (Chain68.prefixData C n old (pre o l x h n C code rows)) (fun _ _ _ => 0))
      (blocks l n C.l.back rows obs) code := by
  constructor <;> intros <;> simp [Pass62.input,Chain68.prefixData,pre,blocks,
    shape.oldCommon,shape.oldLocal,shape.common,shape.column,shape.optionCol,shape.optionQ]

variable [DecidableEq B]

theorem common : (E).common = (W).common := by
  simp only [Chain68.entries,pre,entries,menu,blocks,List.map_append,List.map_map,
    Function.comp_def,value_column]
  rfl

theorem site (i : Nat) (hi : i < n) :
    (E).site (Pass62.site i) = ((W).site (Pass62.site i)) := by
  have role : (roles n C.l.back (pos C.l.back n i)).map Fin.val = [i] := by
    simp [roles,Chain68.pos_lt _ hi,inv _ hi]
  have read : Chain68.readBack C (Chain68.physical C n f) (pos C.l.back n i) =
      f (pos C.l.back n i) := Chain68.normalize_eq C f (Chain68.pos_lt _ hi)
  have lookup : (Chain68.physical C n f)[i]? = some (f (pos C.l.back n i)) := by
    simp [Chain68.physical,Chain65.word,hi]
  simp only [Chain68.entries,pre,entries,index,Chain68.length,read,lookup,
    Option.getD_some,Slots68.slots,Slots68.raw,Symbols62.pad,blocks,List.map_append,
    List.map_flatMap,List.map_replicate,List.map_map,Function.comp_def,value_column,role,
    Truth70.eval]
  unfold Symbols62.block
  simp only [List.map_map,Function.comp_def,value_column,role]

end EH26.Frame.Order71
