module

public import EH26.Round62
public import EH26.Truth64

/-! Reconstruct the ranked search from the generated answered pass.
The ordinary part has no guards. The response part uses only the
earlier-position and color guards of Search57. -/

@[expose] public section
noncomputable section
namespace EH26.Frame.Rank65
open Std Trajectory Gap45 Min47 Cell48 Cells Place49 Sweep49 Natural
open Cert50 Linear Rank54 Search57 Search58 Syntax60
open EH26.Sweep.Scalar EH26.Sweep.Scalar.Field.Uni
variable {A B : Type} [DecidableEq A] [DecidableEq B] (C : Cert A B) (width : Nat)

def input : Search58.Input B where
  common := .both (Start61.joint C width C.recipe.oldCommon) (Response62.source C)
  back := C.l.back
  cap := bound C.layout.dim C.l.new
  dim := C.d
  width := C.l.width
  colors := C.l.new
  compatible b t := decide (C.l.prior b = C.l.prior t)
  incoming init := Response62.pointTest C init C.recipe.oldCommon
  tests := Response62.atoms C

def program := (input C width).compile

omit [DecidableEq B] in
theorem common :
    forget (plain (input C width).common) = Combined55.ranked (input C width).common := by
  simp only [input,Start61.joint,Start61.spanSource,Start61.source,Response62.source,
    Sweep53.Specs.source,Sweep53.shared,plain_fields,rank_fields,plain,forget,fields_eq,
    Combined55.ranked]

theorem answer (n : Nat) (b : B) :
    forget ((input C width).answer n b) =
      Response62.answer C (Response62.atoms C) C.l.new n b := by
  simp only [Search58.Input.answer,input,fields_eq,forget,dispatch_eq,every_eq,Response62.answer]

theorem response (n : Nat) :
    forget ((input C width).response n) = Response62.reply C (Response62.atoms C) n := by
  unfold Search58.Input.response Response62.reply
  rw [fields_eq,every_eq]
  congr 2
  funext b
  rw [← answer C width n b]
  exact when_eq (n+1) (fun c => C.l.prior b = C.l.prior c) _

theorem move (pred : Bool) (n : Nat) :
    forget ((input C width).move pred n) =
      Response62.program C (Response62.atoms C) pred n := by
  simp only [Search58.Input.move,forget,fields_eq,response]
  rfl

theorem erase_eq :
    erase (program C width) = (Round62.compile C width).program.compile () := by
  unfold program Search58.Input.compile
  rw [compile_eq,Search58.Input.source,forget,moves_eq,common]
  simp only [move]
  rfl

section
open Valued.Indexed Valued.Indexed.Flat
variable {X Y G : Type} {n : Nat} (xs : Sweep.Enum X) (ys : Sweep.Enum Y)
  (f : X → Y) (e : Env R) (c : Fin n → X)

/-- Reindex an entire sorted pattern, preserving repeated roles. -/
def rename (p : Pattern X) : Pattern Y := ⟨p.r,p.colors.map f,p.order⟩

theorem read_map (t : Pattern Y → Sentence) (is : List (Fin n)) :
    Search57.read xs e c (t ∘ rename f) is ↔ Search57.read ys e (f ∘ c) t is := by
  constructor
  · rintro ⟨p,h,⟨y,inc,col,order⟩,v⟩
    refine ⟨rename f p,?_,⟨y,inc,?_,order⟩,v⟩
    · simpa only [mem_patterns,rename,List.length_map] using h
    · simp only [rename,← col,List.map_map]
  · rintro ⟨⟨r,cs,os⟩,h,⟨y,inc,col,order⟩,v⟩
    change (args r y).map (f ∘ c) = cs at col
    subst cs
    refine ⟨⟨r,(args r y).map c,os⟩,?_,⟨y,inc,rfl,order⟩,?_⟩
    · simpa only [mem_patterns,List.length_map] using h
    · simpa only [Function.comp_apply,rename,List.map_map] using v

def pull (t : Oracle Y G) : Oracle X G :=
  ⟨fun g => t.guard g ∘ rename f,fun k q => t.atom k q ∘ rename f⟩

theorem run_map (t : Oracle Y G) (p : Search57.Program G) (ρ : Nat → Fin n) :
    Search57.run xs (pull f t) e c p ρ ↔ Search57.run ys t e (f ∘ c) p ρ := by
  induction p generalizing ρ with
  | literal => rfl
  | guard g is => exact read_map xs ys f e c (t.guard g) _
  | atom k is q => exact read_map xs ys f e c (t.atom k q) _
  | neg _ ih => exact not_congr (ih ρ)
  | both _ _ ih jh => exact and_congr (ih ρ) (jh ρ)
  | block _ _ ih => exact exists_congr fun _ => ih _
end

end EH26.Frame.Rank65
