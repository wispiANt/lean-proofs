module

public import Erdos838.Range

/-!
Finite simultaneous enumeration of the weights and all the laws.
A different mask in every row permits a common ambient alphabet.
The distinguished residual letter (none) is always available.
-/

@[expose] public section
namespace EH25.Opt
open Erdos838.Core

abbrev Point := Assignment Nat Nat

structure Menu where
  d : Design Nat Nat
  active : Nat → Nat → Bool

/-- Each coordinate has a finite list of choices, and off-list values are fixed. -/
def tables {α : Type} (z : α) (choices : Nat → List α) : List Nat → List (Nat → α)
  | [] => [fun _ => z]
  | i :: is => (choices i).flatMap fun x =>
      (tables z choices is).map fun f j => if j = i then x else f j

theorem tables_iff {α : Type} (z : α) (choices : Nat → List α) (is : List Nat)
    (hu : is.Nodup) (f : Nat → α) :
    f ∈ tables z choices is ↔ (∀ i ∈ is, f i ∈ choices i) ∧ (∀ i, i ∉ is → f i = z) := by
  induction is generalizing f with
  | nil => simp [tables, funext_iff]
  | cons i is ih =>
    obtain ⟨hi,hu'⟩ := List.nodup_cons.mp hu
    rw [tables, List.mem_flatMap]
    constructor
    · rintro ⟨x,hx,h⟩
      obtain ⟨g,hg,rfl⟩ := List.mem_map.mp h
      obtain ⟨a,b⟩ := (ih hu' g).mp hg
      constructor
      · intro j hj
        dsimp only
        split
        · subst j; exact hx
        · exact a j (by grind)
      · intro j hj
        dsimp only
        split
        · grind
        · exact b j (by grind)
    · rintro ⟨a,b⟩
      refine ⟨f i,a i (by simp), List.mem_map.mpr ⟨fun j => if j = i then z else f j,
        (ih hu' _).mpr ⟨?_,?_⟩,?_⟩⟩
      · intro j hj
        rw [if_neg (show j ≠ i by grind)]
        exact a j (by simp [hj])
      · intro j hj
        split
        · rfl
        · exact b j (by grind)
      · funext j
        split <;> grind

def lookup : List Nat → List Rat → Nat → Rat
  | i :: is, x :: xs, j => if j = i then x else lookup is xs j
  | _, _, _ => 0

private theorem lookup_off (is : List Nat) (xs : List Rat) (j : Nat) (hj : j ∉ is) :
    lookup is xs j = 0 := by
  induction is generalizing xs with
  | nil => rfl
  | cons i is ih =>
    cases xs with
    | nil => rfl
    | cons x xs =>
      rw [lookup, if_neg (show j ≠ i by grind)]
      exact ih xs (by grind)

private theorem lookup_read (is : List Nat) (hu : is.Nodup) (xs : List Rat)
    (hlen : xs.length = is.length) : is.map (lookup is xs) = xs := by
  induction is generalizing xs with
  | nil => simp at hlen; simp [hlen]
  | cons i is ih =>
    obtain ⟨hi,hu'⟩ := List.nodup_cons.mp hu
    cases xs with
    | nil => simp at hlen
    | cons x xs =>
      rw [List.map_cons, lookup, if_pos rfl]
      apply congrArg (x :: ·)
      refine Eq.trans ?_ (ih hu' xs (by simpa using hlen))
      apply List.map_congr_left
      intro j hj
      rw [lookup, if_neg (show j ≠ i by grind)]

private theorem lookup_write (is : List Nat) (f : Nat → Rat)
    (h : ∀ j, j ∉ is → f j = 0) : lookup is (is.map f) = f := by
  funext j
  by_cases hj : j ∈ is
  · clear h
    induction is with
    | nil => simp at hj
    | cons i is ih =>
      rw [List.map_cons, lookup]
      split
      · grind
      · exact ih (by grind)
  · rw [lookup_off is _ j hj,h j hj]

def simplex (is : List Nat) (J : Nat) :=
  (lattice is.length J).map fun xs => lookup is (normalize J xs)

def Law (is : List Nat) (f : Nat → Rat) :=
  (∀ i ∈ is, 0 ≤ f i) ∧ total is f ≤ 1 ∧ ∀ i, i ∉ is → f i = 0

private theorem sum_normalize (xs : List Nat) (J : Nat) :
    (normalize J xs).sum = (xs.sum : Rat) / J := by
  induction xs with
  | nil => simp [normalize, Rat.div_def]
  | cons x xs ih =>
    unfold normalize at *
    rw [List.map_cons, List.sum_cons, ih, List.sum_cons, Rat.natCast_add]
    simp only [Rat.div_def]
    grind

theorem simplex_sound {is : List Nat} (hu : is.Nodup) {J : Nat} (hj : 0 < J)
    {f : Nat → Rat} (hf : f ∈ simplex is J) : Law is f := by
  obtain ⟨xs,hxs,rfl⟩ := List.mem_map.mp hf
  obtain ⟨a,b⟩ := (lattice_iff _ _ _).mp hxs
  have e := lookup_read is hu (normalize J xs) (by simp [normalize,a])
  have z := Rat.natCast_pos.mpr hj
  refine ⟨?_,?_,lookup_off is _⟩
  · intro i hi
    have hv := List.mem_map_of_mem (f := lookup is (normalize J xs)) hi
    rw [e] at hv
    obtain ⟨k,_,hk⟩ := List.mem_map.mp hv
    rw [← hk]
    apply Rat.le_of_mul_le_mul_right _ z
    rw [Rat.div_mul_cancel (Rat.ne_of_gt z), Rat.zero_mul]
    exact Rat.natCast_nonneg
  · rw [← total_map, e, sum_normalize]
    apply Rat.le_of_mul_le_mul_right _ z
    rw [Rat.div_mul_cancel (Rat.ne_of_gt z), Rat.one_mul]
    exact Rat.natCast_le_natCast.mpr b

theorem down_zero (J : Nat) : down J 0 = 0 := by
  simp [down, Rat.div_def]
  rw [show Rat.floor 0 = 0 by decide +kernel]; simp

theorem simplex_round (is : List Nat) (J : Nat) (f : Nat → Rat) (hf : Law is f) :
    down J ∘ f ∈ simplex is J := by
  refine List.mem_map.mpr ⟨_,round_mem is f J hf.1 hf.2.1,?_⟩
  rw [normalize_round]
  apply lookup_write
  intro i hi
  rw [Function.comp_apply,hf.2.2 i hi,down_zero]

namespace Menu
variable (u : Menu)

structure Regular (B : Rat) : Prop where
  entries : u.d.entries.Nodup
  letters : (padded u.d.letters).Nodup
  labels : ∀ i ∈ u.d.entries, ∀ j, ∀ a ∈ padded u.d.letters, u.d.prior i j a ∈ padded u.d.letters
  lengths : ∀ i ∈ u.d.entries, (u.d.chains i).bounded B
  size : ((padded u.d.letters).length : Rat) ≤ B
  pos : 1 ≤ B

theorem Regular.nodup {u : Menu} {B : Rat} (r : u.Regular B) : u.d.letters.Nodup := by
  have h := (List.nodup_cons.mp r.letters).2
  exact List.Pairwise.of_map some (fun a b e h => e (congrArg some h)) h

def allowed (i : Nat) (f : Nat → Rat) : Bool :=
  u.d.letters.all fun a => u.active i a || decide (f a = 0)

def Domain (p : Point) : Prop :=
  Law u.d.entries p.w ∧
  (∀ i ∈ u.d.entries, Law u.d.letters (p.law i) ∧ u.allowed i (p.law i) = true) ∧
  ∀ i, i ∉ u.d.entries → p.law i = fun _ => 0

theorem admissible {p : Point} (h : u.Domain p) : u.d.Admissible p :=
  ⟨h.1.1,h.1.2.1,fun i hi => ⟨(h.2.1 i hi).1.1, (h.2.1 i hi).1.2.1⟩⟩

def grid (J : Nat) : List Point :=
  (simplex u.d.entries J).flatMap fun w =>
    (tables (fun _ => 0) (fun i => (simplex u.d.letters J).filter (u.allowed i))
      u.d.entries).map fun f => ⟨w,f⟩

theorem mem_grid {B : Rat} (h : u.Regular B) (J : Nat) (p : Point) :
    p ∈ u.grid J ↔ p.w ∈ simplex u.d.entries J ∧
      (∀ i ∈ u.d.entries, p.law i ∈ simplex u.d.letters J ∧ u.allowed i (p.law i) = true) ∧
      ∀ i, i ∉ u.d.entries → p.law i = fun _ => 0 := by
  cases p with
  | mk w f =>
    simp only [grid, List.mem_flatMap, List.mem_map, Assignment.mk.injEq]
    simp [tables_iff _ _ _ h.entries, List.mem_filter]

theorem grid_sound {B : Rat} (h : u.Regular B) (J : Nat) (hj : 0 < J)
    (p : Point) (hp : p ∈ u.grid J) : u.Domain p := by
  obtain ⟨a,b,c⟩ := (u.mem_grid h J p).mp hp
  exact ⟨simplex_sound h.entries hj a, fun i hi =>
    ⟨simplex_sound h.nodup hj (b i hi).1,(b i hi).2⟩,c⟩

theorem grid_covers {B : Rat} (h : u.Regular B) (J : Nat) (p : Point)
    (hp : u.Domain p) : p.round J ∈ u.grid J := by
  apply (u.mem_grid h J _).mpr
  refine ⟨simplex_round _ J _ hp.1,?_,?_⟩
  · intro i hi
    obtain ⟨a,b⟩ := hp.2.1 i hi
    refine ⟨simplex_round _ J _ a,?_⟩
    simp only [allowed,List.all_eq_true,Bool.or_eq_true,decide_eq_true_eq,
      Assignment.round,Function.comp_apply] at b ⊢
    intro j hj
    rcases b j hj with h | h
    · exact .inl h
    · exact .inr (decide_eq_true (by rw [h,down_zero]))
  · intro i hi
    funext j
    simp only [Assignment.round,Function.comp_apply,hp.2.2 i hi,down_zero]

end Menu
end EH25.Opt
