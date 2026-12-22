module

public import EH26.MarkerDraw

/-! A candidate bad piece is described by a fixed rule and a bounded
subsequence of the independent sample. Count all such witnesses with
multiplicity, so no independence of the rule's output from its own
specifying draws is needed. -/

@[expose] public section
namespace EH26.Geo.Words.Game.Marker

open Erdos838.Core EH25.Geo Classical

variable {A D : Type}

noncomputable def flagOf (p : Prop) : Rat := if p then 1 else 0

theorem flag_nn (p : Prop) : 0 ≤ flagOf p := by unfold flagOf; split <;> decide

theorem flag_le (p : Prop) : flagOf p ≤ 1 := by unfold flagOf; split <;> decide

theorem flag_sub {p q : Prop} (h : p → q) : flagOf p ≤ flagOf q := by
  unfold flagOf
  split <;> split <;> first | decide | contradiction | exact False.elim (by grind)

theorem flag_hit {p : Prop} (h : p) : flagOf p = 1 := if_pos h

def short (d : Nat) : List A → List (List A)
  | [] => [[]]
  | x::xs => short d xs ++ match d with
    | 0 => []
    | e+1 => (short e xs).map (x::·)

theorem short_mem {d : Nat} {xs ys : List A} (h : ys.Sublist xs) (le : ys.length ≤ d) :
    ys ∈ short d xs := by
  induction h generalizing d with
  | slnil => simp [short]
  | cons _ _ ih =>
    rw [short.eq_def]
    exact List.mem_append_left _ (ih le)
  | cons_cons x _ ih =>
    cases d with
    | zero => simp at le
    | succ d =>
      rw [short]
      exact List.mem_append_right _ (List.mem_map.mpr ⟨_,ih (Nat.le_of_succ_le_succ le),rfl⟩)

namespace Dist
variable (L : Dist A) (hit : A → D → Prop) (ε : Rat)

noncomputable def rate (y : D) := L.mean fun x => flagOf (hit x y)

def Failed (xs : List A) (y : D) :=
  ε < L.rate hit y ∧ ∀ x ∈ xs, ¬hit x y

noncomputable def count (ys : List (List A)) (r : List A → D) (xs : List A) :=
  total ys fun z => flagOf (L.Failed hit ε xs (r z))

noncomputable def cost (d : Nat) (r : List A → D) (xs : List A) :=
  L.count hit ε (short d xs) r xs

theorem avoid (y : D) :
    L.mean (fun x => flagOf (¬hit x y)) = 1 - L.rate hit y := by
  have eq : (fun x => flagOf (¬hit x y)) = fun x => 1 + (-1)*flagOf (hit x y) := by
    funext x
    unfold flagOf
    by_cases h : hit x y <;> simp only [h,if_true,if_false,not_true_eq_false,
      not_false_eq_true] <;> grind
  rw [eq,L.add,L.scale,L.constant,rate]
  grind

theorem unused (y : D) (xs : List A) :
    L.mean (fun x => flagOf (L.Failed hit ε (x::xs) y)) ≤
      (1-ε)*flagOf (L.Failed hit ε xs y) := by
  by_cases p : L.Failed hit ε xs y
  · rw [flag_hit p,Rat.mul_one]
    apply Rat.le_trans (b:=L.mean (fun x => flagOf (¬hit x y)))
    · apply L.mono
      exact fun x _ => flag_sub (fun h => h.2 x List.mem_cons_self)
    · rw [L.avoid]
      have := p.1
      grind
  · have z : (fun x => flagOf (L.Failed hit ε (x::xs) y)) = fun _ => 0 := by
      funext x
      exact if_neg (fun h => p ⟨h.1,fun a ha => h.2 a (List.mem_cons_of_mem _ ha)⟩)
    rw [z,L.constant,flagOf,if_neg p,Rat.mul_zero]
    exact Rat.le_refl

theorem previous (d : Nat) (r : List A → D) (xs : List A) :
    L.mean (fun x => L.count hit ε (short d xs) r (x::xs)) ≤
      (1-ε)*L.cost hit ε d r xs := by
  unfold cost count
  rw [L.sum,← total_mul]
  exact total_le _ _ _ fun _ _ => L.unused hit ε _ _

theorem zero_cost (r : List A → D) (x : A) (xs : List A) :
    L.cost hit ε 0 r (x::xs) = L.count hit ε (short 0 xs) r (x::xs) := by
  rw [cost,short,List.append_nil]

theorem next_cost (d : Nat) (r : List A → D) (x : A) (xs : List A) :
    L.cost hit ε (d+1) r (x::xs) ≤ L.count hit ε (short (d+1) xs) r (x::xs) +
      L.cost hit ε d (fun z => r (x::z)) xs := by
  unfold cost count
  rw [short,total_append]
  apply (show ∀ {a b c : Rat}, b ≤ c → a+b ≤ a+c from by intros; grind)
  rw [← total_map,List.map_map,total_map]
  apply total_le
  exact fun _ _ => flag_sub (fun h => ⟨h.1,fun a ha => h.2 a (List.mem_cons_of_mem _ ha)⟩)

end Dist
end EH26.Geo.Words.Game.Marker
