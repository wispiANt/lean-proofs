module

public import EH25.OptType

/-!
Finite type codes and all nonempty sublists, with K slots for each
selected type. Entries carry stage partitions and both lists of chains.
-/

@[expose] public section
namespace EH25.Opt
open Erdos838 Erdos838.Core

namespace Code

def Canonical (a : Code) : Prop :=
  (∀ i, a.last ≤ i → a.cut i = 0) ∧
  ∀ x y z, a.sign x y z = true → x < y ∧ y < z ∧ z ≤ a.last

def canon (a : Code) : Code where
  last := a.last
  cut i := if i < a.last then a.cut i else 0
  sign x y z := if x < y ∧ y < z ∧ z ≤ a.last then a.sign x y z else false

theorem canon_ok (a : Code) : a.canon.Canonical := by
  unfold Canonical canon
  simp
  grind

theorem canon_legal (a : Code) {k B : Nat} (h : a.Legal k B) : a.canon.Legal k B := by
  refine ⟨h.1,fun i hi => ?_⟩
  simp only [canon, if_pos (show i < a.last from hi)]
  exact h.2 i hi

def stages (k : Nat) := (List.range k).filter (fun j => decide (1 ≤ j))

def flags (x y z : Nat) : List Bool :=
  if x < y ∧ y < z then [false,true] else [false]

def signs (r : Nat) :=
  tables (fun _ _ => false) (fun x =>
    tables (fun _ => false) (fun y =>
      tables false (flags x y) (List.range (r+1))) (List.range (r+1))) (List.range (r+1))

theorem signs_iff (r : Nat) (f : Nat → Nat → Nat → Bool) :
    f ∈ signs r ↔ ∀ x y z, f x y z = true → x < y ∧ y < z ∧ z ≤ r := by
  unfold signs
  simp only [tables_iff _ _ _ List.nodup_range,List.mem_range,funext_iff]
  constructor
  · rintro ⟨h,h'⟩ x y z ht
    have hx : x < r+1 := by
      apply Classical.byContradiction; intro hh
      have := h' x (by omega) y z
      grind
    obtain ⟨a,b⟩ := h x hx
    have hy : y < r+1 := by
      apply Classical.byContradiction; intro hh
      have := b y (by omega) z
      grind
    obtain ⟨c,d⟩ := a y hy
    have hz : z < r+1 := by
      apply Classical.byContradiction; intro hh
      have := d z (by omega)
      grind
    have v := c z hz
    rw [ht] at v
    simp [flags] at v
    grind
  · intro h
    constructor
    · intro x hx
      constructor
      · intro y hy
        constructor
        · intro z hz
          specialize h x y z
          unfold flags
          split <;> cases e : f x y z <;> simp <;> grind
        · intro z hz
          specialize h x y z
          grind
      · intro y hy z
        specialize h x y z
        grind
    · intro x hx y z
      specialize h x y z
      grind

def codes (k B : Nat) : List Code :=
  (List.range B).flatMap fun r =>
    (tables 0 (fun _ => stages k) (List.range r)).flatMap fun c =>
      (signs r).map fun f => ⟨r,c,f⟩

theorem codes_iff (k B : Nat) (a : Code) :
    a ∈ codes k B ↔ a.Legal k B ∧ a.Canonical := by
  cases a with
  | mk r c f =>
    simp only [codes,List.mem_flatMap,List.mem_map,Code.mk.injEq]
    simp only [Legal,Canonical,tables_iff _ _ _ List.nodup_range,stages,signs_iff,
      List.mem_filter,List.mem_range,decide_eq_true_eq,Nat.not_lt]
    constructor
    · rintro ⟨_,hr,_,⟨hc,hc'⟩,_,hf,rfl,rfl,rfl⟩
      exact ⟨⟨hr,fun i hi => And.symm (hc i hi)⟩,hc',hf⟩
    · rintro ⟨⟨hr,hc⟩,hc',hf⟩
      exact ⟨r,hr,c,⟨fun i hi => And.symm (hc i hi),hc'⟩,f,hf,rfl,rfl,rfl⟩

end Code

def mBase (k : Nat) := max 256 (4*k)
def cap (k : Nat) := 2^(10+2*(mBase k)^3)

theorem cap_pos (k : Nat) : 1 ≤ cap k := Nat.pow_pos (by decide)

structure Family where
  k : Nat
  types : List Code

namespace Family
variable (u : Family)

def all (k : Nat) : List Family :=
  ((sublists (Code.codes k (cap k))).filter fun xs => !xs.isEmpty).map (mk k)

theorem all_iff (k : Nat) (x : Family) :
    x ∈ all k ↔ x.k = k ∧ List.Sublist x.types (Code.codes k (cap k)) ∧ x.types ≠ [] := by
  cases x with
  | mk l xs =>
    simp only [all,List.mem_map,List.mem_filter,sublists_iff,Family.mk.injEq]
    grind

def slots := u.types.flatMap (List.replicate u.k)

def entry (i : Nat) : Code := u.slots.getD i ⟨0,fun _ => 0,fun _ _ _ => false⟩

theorem entry_mem (i : Nat) (hi : i < u.slots.length) : u.entry i ∈ u.types := by
  have e : u.entry i ∈ u.slots := by
    rw [entry,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hi]
    exact List.getElem_mem hi
  obtain ⟨a,ha,hm⟩ := List.mem_flatMap.mp e
  rw [List.eq_of_mem_replicate hm]
  exact ha

def menuAt (B : Nat) : Menu where
  d := {
    entries := List.range u.slots.length
    letters := List.range (B - 1)
    prior := fun i => (u.entry i).prior
    chains := fun i => (u.entry i).chains }
  active i j := decide (j < (u.entry i).last)

def menu := u.menuAt (cap u.k)

theorem regularAt {B : Nat} (hp : 1 ≤ B) (hs : ∀ a ∈ u.types, a.last < B) :
    (u.menuAt B).Regular B := by
  refine ⟨List.nodup_range,?_,?_,?_,?_,?_⟩
  · change (none :: (List.range (B - 1)).map some).Nodup
    rw [List.nodup_cons]
    exact ⟨by simp, List.Pairwise.map some (fun i j h e => h (Option.some.inj e)) List.nodup_range⟩
  · intro i _ j a ha
    exact (u.entry i).prior_mem _ hp j a ha
  · intro i hi
    exact (u.entry i).bounded (hs _ (u.entry_mem i (List.mem_range.mp hi)))
  · apply Rat.natCast_le_natCast.mpr
    simp only [menuAt,padded,List.length_cons,List.length_map,List.length_range]
    omega
  · exact Rat.natCast_le_natCast.mpr hp

theorem regular {k : Nat} (hu : u ∈ all k) : u.menu.Regular (cap k) := by
  obtain ⟨rfl,hs,_⟩ := (all_iff _ _).mp hu
  exact u.regularAt (cap_pos u.k) (fun a ha => ((Code.codes_iff _ _ _).mp (hs.subset ha)).1.1)

end Family

def catalog : Catalog Family := ⟨Family.all,Family.menu,fun k => cap k⟩

end EH25.Opt
