module

public import EH26.Pivot69

@[expose] public section
namespace EH26.Frame.Pivot69
open Sweep Sweep.Flags Erdos838.Group Symbols61 Pass62
open Sweep.Scalar Sweep.Scalar.Field.Uni R.Enum
open scoped Pivot
set_option maxHeartbeats 2500000
variable {k d a n c : Nat} (l : Block k d) (back : Bool) (T : Cert50.Tests)
    (ds : List (Pack a)) (get : Fin c → Fin c → Req c → List (Pack a))
    (w : Word c)
local notation "M" => build l ds back T get

theorem atom (x : Fin (ds.length+1)) (s : Bool) (j : Lab a) (y : Nat)
    (f : Nat → Nat) (i : Fin l.length) (r : Nat) :
    Expr.part (Pivot.weighted (M).table) w.p s j (Expr.single y) (x,1) f r i =
    tally w.p f y (fun u => funAt l (packAt ds x) s u j i) r := by
  induction r with
  | zero =>
    simp only [Expr.part,tally,Expr.gate,Expr.single,decide_eq_true_eq]
    by_cases h : w.p = y
    · erw [if_pos h,if_pos (decide_eq_true h)]; exact Rat.one_mul _
    · erw [if_neg h,if_neg (by simpa using h)]; rfl
  | succ r ih =>
    rw [Expr.part,tally,Pivot.add_apply,ih]
    simp only [Expr.gate,Expr.single,decide_eq_true_eq]
    by_cases h : f r = y
    · erw [if_pos h,if_pos (decide_eq_true h)]; exact congrArg (_ + ·) (Rat.one_mul _)
    · erw [if_neg h,if_neg (by simpa using h)]; rfl

theorem row (s : Bool) (xs : List Nat) (x y : Args) (es fs : List (E a))
    (is : List (Fin n)) (link : Linked back w.p (Pivot57.Menu.atRank xs) (if s then y else x) is xs.length)
    (small : xs.length ≤ cap T) (len : es.length = fs.length)
    (mem : packs xs.length x y es fs ⊆ ds) :
    ((M).block w xs ((packs xs.length x y es fs).map (tag ds))).map
      ((Answer68.keysFor back a n).project w.p s) =
      (if s then fs else es).map (Truth67.column l is) := by
  have ok (z : Pack a) (hz : z ∈ packs xs.length x y es fs) :
      (M).arity (tag ds z) = xs.length := by
    change (packAt ds (tag ds z)).ar = _
    rw [packAt_tag ds z (mem hz)]
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp hz
    rfl
  rw [Pivot57.Menu.block,List.filter_eq_self.mpr (by
    intro d hd
    obtain ⟨z,h,rfl⟩ := List.mem_map.mp hd
    exact decide_eq_true ⟨ok _ h,small⟩)]
  have eq : (if s then fs else es) = (es.zip fs).map (fun e => if s then e.2 else e.1) := by
    cases s
    · exact (List.map_fst_zip (Nat.le_of_eq len)).symm
    exact (List.map_snd_zip (Nat.le_of_eq len.symm)).symm
  rw [eq]
  simp only [packs,List.map_map,Function.comp_def]
  apply List.map_congr_left
  intro z hz
  let d := Pack.mk xs.length x y z
  have h : d ∈ packs xs.length x y es fs := List.mem_map_of_mem hz
  funext q i
  let j := (Answer68.keysFor back a n).name w.p s q
  have js : j.1 = s := by unfold j; rcases q with ⟨_|q,v⟩ <;> rfl
  change Expr.part (Pivot.weighted (M).table) w.p j.1 j.2.1 (Expr.single j.2.2)
    (tag ds d,1) (Pivot57.Menu.atRank xs) ((M).arity (tag ds d)) i = _
  rw [js,atom,ok d h,packAt_tag ds d (mem h)]
  have pr := projected l back w.p (Pivot57.Menu.atRank xs) (if s then y else x) is xs.length link q i
  unfold j
  rcases q with ⟨_|q,v⟩ <;> cases s <;> exact pr _

end EH26.Frame.Pivot69
