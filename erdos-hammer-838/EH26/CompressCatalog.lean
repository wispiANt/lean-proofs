module

public import EH26.CompressMenu

/-!
Enumerate at most k types, then at most k weighted slots in total. This
works directly by bounded sublists, not by generating all subsets first.
-/

@[expose] public section
namespace EH26.Compress
open Erdos838.Core EH25.Opt

def short {α : Type} : Nat → List α → List (List α)
  | 0, _ => [[]]
  | _ + 1, [] => [[]]
  | n + 1, x :: xs => short (n+1) xs ++ (short n xs).map (x :: ·)

theorem short_iff {α : Type} {xs ys : List α} {n : Nat} :
    ys ∈ short n xs ↔ ys.Sublist xs ∧ ys.length ≤ n := by
  induction xs generalizing ys n with
  | nil => cases n <;> simp [short] <;> grind
  | cons x xs ih =>
    cases n with
    | zero => cases ys <;> simp [short]
    | succ n =>
      simp only [short,List.mem_append,List.mem_map,ih,List.sublist_cons_iff]
      constructor
      · rintro (⟨h,b⟩ | ⟨ys,⟨h,b⟩,rfl⟩)
        · exact ⟨Or.inl h,b⟩
        · exact ⟨Or.inr ⟨ys,rfl,h⟩,by simpa using b⟩
      · rintro ⟨h,b⟩
        rcases h with h | ⟨r,rfl,h⟩
        · exact Or.inl ⟨h,b⟩
        · exact Or.inr ⟨r,⟨h,by simpa using b⟩,rfl⟩

namespace Pack
def families (k : Nat) :=
  ((short k (Code.codes k (cap k))).filter fun xs => !xs.isEmpty).map (Family.mk k)

def all (k : Nat) := (families k).flatMap fun a =>
  (short k a.menu.d.entries).map (Pack.mk a)

def Valid (b : Pack) (k : Nat) :=
  b.family ∈ Family.all k ∧ b.family.types.length ≤ k ∧
  b.keep.Sublist b.family.menu.d.entries ∧ b.keep.length ≤ k

theorem families_iff {a : Family} {k : Nat} :
    a ∈ families k ↔ a ∈ Family.all k ∧ a.types.length ≤ k := by
  cases a with
  | mk l xs =>
    simp only [families,List.mem_map,List.mem_filter,short_iff,Family.all_iff,Family.mk.injEq]
    grind

theorem all_iff {b : Pack} {k : Nat} : b ∈ all k ↔ b.Valid k := by
  cases b with
  | mk a js =>
    simp only [all,List.mem_flatMap,List.mem_map,families_iff,short_iff,Pack.mk.injEq,Valid]
    grind

theorem regular {b : Pack} {k : Nat} (hb : b.Valid k) :
    b.menu.Regular (cap k) := by
  have r := b.family.regular hb.1
  have s := hb.2.2.1
  exact ⟨s.nodup r.entries, r.letters, fun i hi => r.labels i (s.subset hi),
    fun i hi => r.lengths i (s.subset hi), r.size, r.pos⟩
end Pack

private theorem slot_list (a : Family) :
    a.menu.d.entries.map a.entry = a.slots := by
  change (List.range a.slots.length).map a.entry = a.slots
  apply List.ext_getElem (by simp)
  intro i h h'
  rw [List.getElem_map, List.getElem_range, Family.entry,
    List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h']
  rfl

private theorem pull {α β : Type} {xs : List α} {ys : List β} (f : α → β)
    (hs : ys.Sublist (xs.map f)) :
    ∃ zs : List α, zs.Sublist xs ∧ zs.map f = ys := by
  induction xs generalizing ys with
  | nil =>
    simp at hs
    exact ⟨[],List.Sublist.refl _,by simp [hs]⟩
  | cons x xs ih =>
    rw [List.map_cons,List.sublist_cons_iff] at hs
    rcases hs with h | ⟨us,rfl,h⟩
    · obtain ⟨zs,s,e⟩ := ih h
      exact ⟨zs,s.cons x,e⟩
    · obtain ⟨zs,s,e⟩ := ih h
      exact ⟨x :: zs,s.cons_cons x,by simp [e]⟩

/-- Dropping every type with no surviving slot cannot affect the
subsequence of used codes. No equality test on codes is needed. -/
private theorem shrink {α : Type} (k : Nat) {xs ys : List α}
    (hs : ys.Sublist (xs.flatMap (List.replicate k))) :
    ∃ zs : List α, zs.Sublist xs ∧ zs.length ≤ ys.length ∧
      ys.Sublist (zs.flatMap (List.replicate k)) := by
  induction xs generalizing ys with
  | nil =>
    simp at hs
    subst ys
    exact ⟨[],List.Sublist.refl _,by simp,by simp⟩
  | cons x xs ih =>
    rw [List.flatMap_cons,List.sublist_append_iff] at hs
    obtain ⟨l,r,rfl,hl,hr⟩ := hs
    obtain ⟨zs,s,e,h⟩ := ih hr
    cases l with
    | nil => exact ⟨zs,s.cons x,by simpa using e,h⟩
    | cons i l =>
      exact ⟨x :: zs,s.cons_cons x,by simp; omega,by rw [List.flatMap_cons]; exact hl.append h⟩

private theorem matching {α : Type} (f g : Nat → α) {I J : List Nat}
    (hu : I.Nodup) (e : I.map f = J.map g) :
    ∃ r : Nat → Nat, I.map r = J ∧ ∀ i ∈ I, f i = g (r i) := by
  induction I generalizing J with
  | nil => exact ⟨id,by simpa using e,by simp⟩
  | cons i I ih =>
    obtain ⟨hn,hu'⟩ := List.nodup_cons.mp hu
    cases J with
    | nil => simp at e
    | cons j J =>
      simp only [List.map_cons,List.cons.injEq] at e
      obtain ⟨r,hr,hg⟩ := ih hu' e.2
      let s := fun a => if a = i then j else r a
      have h : ∀ a ∈ I, s a = r a := fun a ha => if_neg (by grind)
      refine ⟨s,?_,?_⟩
      · rw [List.map_cons,List.map_congr_left h,hr]
        simp [s]
      · intro a ha
        rcases List.mem_cons.mp ha with rfl | ha
        · simp [s,e.1]
        · rw [h a ha,hg a ha]

/-- Each nonempty short selection from an unrestricted family appears
inside a bounded family, with the same selected codes in the same order.
The map r renames the new indices by the old ones. -/
theorem crop {a : Family} {k : Nat} {js : List Nat} (ha : a ∈ Family.all k)
    (hs : js.Sublist a.menu.d.entries) (hl : js.length ≤ k) (hn : js ≠ []) :
    ∃ b ∈ Pack.all k, b.family.types.Sublist a.types ∧
      ∃ r : Nat → Nat, b.keep.map r = js ∧
        ∀ i ∈ b.keep, b.family.entry i = a.entry (r i) := by
  have s := hs.map a.entry
  rw [slot_list] at s
  obtain ⟨xs,hx,l,s'⟩ := shrink a.k s
  have ne : xs ≠ [] := by
    intro h
    simp [h,hn] at s'
  let a' := Family.mk a.k xs
  have h' : a' ∈ Family.all k := by
    obtain ⟨e,t,_⟩ := (Family.all_iff k a).mp ha
    exact (Family.all_iff k a').mpr ⟨e,hx.trans t,ne⟩
  change (js.map a.entry).Sublist a'.slots at s'
  rw [← slot_list] at s'
  obtain ⟨I,hI,hmap⟩ := pull a'.entry s'
  obtain ⟨r,er,es⟩ := matching a'.entry a.entry (hI.nodup (a'.regular h').entries) hmap
  have ei := congrArg List.length er
  rw [List.length_map] at ei l
  refine ⟨⟨a',I⟩,Pack.all_iff.mpr ?_,hx,r,er,es⟩
  exact ⟨h',Nat.le_trans l hl,hI,by change I.length ≤ k; omega⟩

end EH26.Compress
