module

public import EH26.Chain65
public import EH26.Pivot67Checked

/-! Physical list inputs for Chain65. The total color function obtained
from a word defaults to the dummy outside its traversal ranks. This
does not affect any selected site, lower observation or mark. -/

@[expose] public section
noncomputable section
set_option maxHeartbeats 1500000
set_option linter.unusedSectionVars false
namespace EH26.Frame.Chain68
open Std Lean.Grind Linear Trajectory Cert50 Syntax60 Describe60 Symbols61 Pass62
open Sweep Sweep.Flags
open Chain65 (word Prescription)
variable {A B I K J H L D G : Type} {a r n : Nat} (C : Cert A B)

def physical (n : Nat) (f : Nat → B) := word n (f ∘ pos C.l.back n)

def readBack (bs : List B) (i : Nat) :=
  bs[pos C.l.back bs.length i]?.getD C.l.dummy

def normalize (n : Nat) (f : Nat → B) := readBack C (physical C n f)

theorem pos_lt (back : Bool) {i : Nat} (hi : i < n) : pos back n i < n := by
  cases back <;> simp [pos] <;> omega

@[simp] theorem length (f : Nat → B) : (physical C n f).length = n := by
  simp [physical,word]

theorem normalize_eq (f : Nat → B) {i : Nat} (hi : i < n) : normalize C n f i = f i := by
  unfold normalize readBack
  rw [length]
  simp [physical,word,pos_lt C.l.back hi,inv C.l.back hi]

theorem physical_eq (f : Nat → B) : physical C n (normalize C n f) = physical C n f := by
  apply List.map_congr_left
  intro i hi
  exact normalize_eq C f (pos_lt _ (List.mem_range.mp hi))

def prefixData (n : Nat) (old : Nat → A) (pre : List A → List B → Entries G) : WordData B G where
  entries f := pre (word n old) (physical C n f)
  marks _ := []

variable (U : Ultra I) (hn : 0 < n) (old : Nat → A)
  [Field K] [LE K] [LT K] [LawfulOrderLT K] [IsLinearOrder K] [OrderedRing K]
  [DecidableEq K] [DecidableLT K]
  (P : Prescription A (Formal Nat K))
  (pre : List A → List B → Entries (Formal Nat K))
  (m : Pivot57.Menu a r D L H) (t : Keys J L) (b : Blocks a J H) (β : Basis H K)
  (code : B → Fin a)
local notation "V" => Symbols61.value t β

def entries (as : List A) (bs : List B) : Entries (Formal Nat K) where
  common := (pre as bs).common ++ b.common.map V
  site x :=
    let i := pos C.l.back bs.length (ix x)
    let c := readBack C bs i
    (pre as bs).site x ++ (b.column i (code c)).map V ++
      C.l.new.flatMap (Symbols62.block t b β code i c) ++ Symbols62.pad (K := K) C c

def values (_as : List A) (bs : List B) :=
  Symbols61.lower m t b β bs.length (code ∘ readBack C bs)

local notation "ss" => Incoming64.signs C n P
local notation "pd" => prefixData C n old pre
local notation "md" => Menu62.data C U hn old pd m t b β code ss
local notation "cd" => Chain65.data P C (entries C pre t b β code) (values C m t b β code) n old

theorem values_eq (as : List A) (f : Nat → B) :
    values C m t b β code as (physical C n f) =
      Symbols61.lower m t b β n (code ∘ f) := by
  rw [values,length,Symbols61.lower,Symbols61.lower]
  apply congrArg (List.map _)
  rw [List.flatMap_def,List.flatMap_def]
  apply congrArg List.flatten
  apply List.map_congr_left
  intro xs h
  apply congrArg (b.observe xs)
  apply List.map_congr_left
  intro i hi
  have mem := (Cert50.parts_mem.mp ((m.mem_tuples n xs).mp h)).subset hi
  exact congrArg code (normalize_eq C f (List.mem_range.mp mem))

theorem marks (f : Nat → B) : (cd).marks f = (md).marks f := by
  change Symbols62.mark _ (values C m t b β code _ (physical C n f)) =
    Symbols62.mark _ (Symbols61.lower m t b β (sites n).length (code ∘ f))
  rw [values_eq,count]

theorem entries_eq (f : Nat → B) :
    (cd).entries f = (md).entries (normalize C n f) := by
  change entries C pre t b β code (word n old) (physical C n f) =
    Symbols62.entries C U (Pass62.input C U hn old pd (fun _ _ _ => 0)) t b β code (normalize C n f)
  simp only [entries,Symbols62.entries,Pass62.input,prefixData,physical_eq,length]
  rfl

theorem at_site (f : Nat → B) (x : Index) (hx : x ∈ sites n) :
    ((cd).entries f).site x = ((md).entries f).site x := by
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hx
  change (entries C pre t b β code _ (physical C n f)).site _ =
    (Symbols62.entries C U (Pass62.input C U hn old pd (fun _ _ _ => 0)) t b β code f).site _
  simp only [entries,Symbols62.entries,Pass62.input,prefixData,length,index,
    show readBack C (physical C n f) (pos C.l.back n i) = f (pos C.l.back n i) from
      normalize_eq C f (pos_lt _ (List.mem_range.mp hi))]

end EH26.Frame.Chain68
