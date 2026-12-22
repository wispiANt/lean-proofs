module

public import EH26.CompressBracket

/-!
Generate a table in index order, allowing earlier rows to narrow the
remaining choices. The output order is inherited from Opt.tables.
-/

@[expose] public section
namespace EH26.Speed
open EH25.Opt

variable {α β : Type}

theorem flat_sublist {xs ys : List α} {f g : α → List β}
    (s : xs.Sublist ys) (h : ∀ x, (f x).Sublist (g x)) :
    (xs.flatMap f).Sublist (ys.flatMap g) := by
  induction s with
  | slnil => exact List.Sublist.refl _
  | cons x _ ih =>
    rw [List.flatMap_cons]
    exact ih.trans (List.sublist_append_right _ _)
  | cons_cons x _ ih =>
    rw [List.flatMap_cons,List.flatMap_cons]
    exact (h x).append ih

def guided (z : α) (choices : (Nat → α) → Nat → List α) :
    (Nat → α) → List Nat → List (Nat → α)
  | _, [] => [fun _ => z]
  | prev, i :: is => (choices prev i).flatMap fun x =>
      (guided z choices (fun j => if j = i then x else prev j) is).map fun f j =>
        if j = i then x else f j

theorem guided_sublist (z : α) (choices : (Nat → α) → Nat → List α)
    (full : Nat → List α) (h : ∀ p i, (choices p i).Sublist (full i))
    (prev : Nat → α) (is : List Nat) :
    (guided z choices prev is).Sublist (tables z full is) := by
  induction is generalizing prev with
  | nil => exact List.Sublist.refl _
  | cons i is ih =>
    rw [guided,tables]
    exact flat_sublist (h prev i) fun x => List.Sublist.map _ (ih _)

def earlier (prev f : Nat → α) (is : List Nat) (i j : Nat) :=
  if j ∈ is ∧ j < i then f j else prev j

theorem guided_mem (z : α) (choices : (Nat → α) → Nat → List α) (prev f : Nat → α)
    (is : List Nat) (hs : is.Pairwise (· < ·)) :
    f ∈ guided z choices prev is ↔
      (∀ i ∈ is, f i ∈ choices (earlier prev f is i) i) ∧ (∀ i, i ∉ is → f i = z) := by
  induction is generalizing prev f with
  | nil => simp [guided,funext_iff]
  | cons i is ih =>
    obtain ⟨hi,hs'⟩ := List.pairwise_cons.mp hs
    have head (v : Nat → α) : earlier prev v (i :: is) i = prev := by
      funext j
      simp only [earlier,List.mem_cons]
      split <;> grind
    have later (x : α) (g : Nat → α) (j : Nat) (hj : j ∈ is) :
        earlier prev (fun l => if l = i then x else g l) (i :: is) j =
          earlier (fun l => if l = i then x else prev l) g is j := by
      funext t
      simp only [earlier,List.mem_cons]
      split <;> split <;> grind
    rw [guided,List.mem_flatMap]
    constructor
    · rintro ⟨x,hx,r⟩
      obtain ⟨g,hg,rfl⟩ := List.mem_map.mp r
      obtain ⟨yes,off⟩ := (ih _ _ hs').mp hg
      constructor
      · intro j hj
        rcases List.mem_cons.mp hj with rfl|hj
        · simpa only [head,if_pos rfl] using! hx
        · simpa only [later x g j hj,if_neg (show j ≠ i by grind)] using yes j hj
      · intro j hj
        simpa only [if_neg (show j ≠ i by grind)] using off j (by grind)
    · rintro ⟨yes,off⟩
      let g := fun j => if j = i then z else f j
      have e : (fun j => if j = i then f i else g j) = f := by
        funext j
        simp only [g]
        split <;> grind
      have hh := yes i (by simp)
      rw [head] at hh
      refine ⟨f i,hh,List.mem_map.mpr ⟨g,(ih _ g hs').mpr ⟨?_,?_⟩,e⟩⟩
      · intro j hj
        have r := later (f i) g j hj
        rw [e] at r
        rw [← r,show g j = f j from if_neg (by grind)]
        exact yes j (by simp [hj])
      · intro j hj
        unfold g
        split <;> grind

theorem before {prev f : Nat → α} {i j n : Nat} (hi : i < n) (hj : j < i) :
    earlier prev f (List.range n) i j = f j :=
  if_pos ⟨List.mem_range.mpr (by omega),hj⟩

end EH26.Speed
