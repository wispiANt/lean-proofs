module

public import EH26.Order71Report
public import EH26.Seed69Tuple

/-! Seed observations in physical order. The initial recipe has zero
values, so its check can be made before choosing a word length or a basis. -/

@[expose] public section
namespace EH26.Frame.Seed71
open Std Cert50 Trajectory Describe60 Chain65 Pass62 Report68
open Sweep.Scalar Sweep.Scalar.Field.Uni R.Enum
variable {A B : Type} [DecidableEq B] {a k d : Nat}
  (o : Sweep.Pivot.OrderTable (Order69.Label a))
  (C : Syntax60.Cert A B) (l : Block k d) (x : Matrix R k d) (h : Independent x l)
  (u : Truth67.Menu B a) (T : Tests) (n : Nat)

open Seed69 (empty check)

noncomputable section
local notation "M" => Formal Nat R

theorem eval_empty (is : List Nat) (e : Truth67.Expr a) (ok : empty e = true) :
    Truth70.eval o l x h n is e = 0 := by
  induction e with
  | sum p q hp hq =>
    simp only [Seed69.empty,Bool.and_eq_true] at ok
    rw [Truth70.eval,hp ok.1,hq ok.2,Lean.Grind.AddCommMonoid.zero_add]
  | _ => simp_all [Seed69.empty,Truth70.eval]

def tuple (cs : List A) (is : List Nat) : Marks M :=
  remap (Truth70.eval o l x h n is)
    (Marks68.observations u C.tests (cs.map C.l.extend))

theorem decompose (old : Nat → A) :
    (Order71.marks o l x h u C.tests C.l.back n (seed C n old)) =
    (parts (List.finRange n)).flatMap fun js =>
      tuple o C l x h u n (js.map (old ∘ Fin.val)) (js.map Fin.val) := by
  have key (js : List (Fin n)) :
      js.map (seed C n old ∘ Marks68.atVisit C.l.back n) =
        (js.map (old ∘ Fin.val)).map C.l.extend := by
    rw [List.map_map]
    apply List.map_congr_left
    intro i _
    simp only [Function.comp_apply,seed,Marks68.atVisit,inv _ i.isLt]
  simp only [Function.comp_def,List.map_map] at key
  simp only [remap,Order71.marks,Report68.length,Word53.labels,List.map_flatMap,List.map_map,Function.comp_def,
    Truth70.mark,Marks68.lookup,key,tuple,Marks68.observations,Lead52.termsAt,List.length_map]

theorem zero (ok : check C u = true) (cs : List A) (is : List Nat) :
    tuple o C l x h u n cs is =
      ((Marks68.observations u C.tests (cs.map C.l.extend)).map Prod.fst).map
        (fun s => (s,(0:M))) := by
  unfold tuple remap
  rw [List.map_map]
  apply List.map_congr_left
  intro p hp
  have mem : cs.length ∈ C.tests.map Prod.fst := by
    apply Classical.byContradiction; intro neg
    simp [Marks68.observations,Marks68.absent _ _ neg] at hp
  have hit := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp ok _ mem)
    cs (Lead52.listed cs C.l.old C.l.allA)) p hp
  simp [eval_empty o l x h n is p.2 hit]

variable (D : Syntax60.Cert Unit B)
theorem initial (ok : check D u = true) (signs : Marks68.check D u (.start T) = true)
    (old : Nat → Unit) :
    Cert50.nonzero (Order71.marks o l x h u D.tests D.l.back n (seed D n old)) =
      Cert50.nonzero (Start66.initial (G:=M) T (word n old)) := by
  have w : word n old = (List.finRange n).map (old ∘ Fin.val) := by
    apply List.ext_getElem <;> simp [word]
  rw [decompose,w,Start66.initial,Start66.initialSigns,parts_map,List.flatMap_map,List.map_flatMap]
  apply congrArg Cert50.nonzero
  apply congrArg (fun g => (parts (List.finRange n)).flatMap g)
  funext js
  let cs := js.map (old ∘ Fin.val)
  have eq := Marks68.tuple_signs D u (.start T)
    (s:=.start) (ps:=[]) (T:=T) rfl signs (cs.map D.l.extend)
  simp only [Marks68.previous,List.length_map] at eq
  rw [zero o D l x h u n ok]
  simp only [List.length_map,cs] at eq ⊢
  rw [eq]

end
end EH26.Frame.Seed71
