module

public import EH26.CompressBracket

/-! Partial law bounds. Unknown laws contribute no charge in the numerator
but their weights still pay for chains at every known charge. -/

@[expose] public section
namespace EH26.Prune
open Erdos838.Core EH25.Opt

def available (u : Menu) (i : Nat) := u.d.letters.filter (u.active i)

theorem omit_zero {α : Type} (is : List α) (g : α → Bool) (f : α → Rat)
    (h : ∀ i ∈ is, g i = false → f i = 0) :
    total (is.filter g) f = total is f := by
  induction is with
  | nil => rfl
  | cons i is ih =>
    specialize ih (fun j hj => h j (by simp [hj]))
    by_cases e : g i = true
    · simp only [List.filter_cons,e,if_true,total,ih]
    · simp [e,total,ih,Rat.zero_add,h i (by simp) (by simpa using e)]

theorem available_iff {u : Menu} {i : Nat} {x : Nat → Rat} :
    Law (available u i) x ↔ Law u.d.letters x ∧ u.allowed i x = true := by
  unfold available Menu.allowed
  rw [List.all_eq_true]
  constructor
  · intro a
    have g : ∀ z ∈ u.d.letters, u.active i z = false → x z = 0 := by
      intro z _ e
      exact a.2.2 z (by simp [e])
    refine ⟨⟨?_,?_,fun z hz => a.2.2 z (by simp [hz])⟩,?_⟩
    · intro z hz
      cases e : u.active i z
      · rw [g z hz e]; exact Rat.le_refl
      · exact a.1 z (by simp [hz,e])
    · rw [← omit_zero _ _ _ g]
      exact a.2.1
    · intro z hz
      cases e : u.active i z <;> simp [g z hz,e]
  · rintro ⟨a,b⟩
    have g : ∀ z ∈ u.d.letters, u.active i z = false → x z = 0 := by
      intro z hz e
      simpa [e] using b z hz
    refine ⟨fun z hz => a.1 z (List.mem_filter.mp hz).1,?_,?_⟩
    · rw [omit_zero _ _ _ g]
      exact a.2.1
    · intro z hz
      by_cases e : z ∈ u.d.letters
      · exact g z e (by simpa [e] using hz)
      · exact a.2.2 z e

variable {u : Menu} {B : Rat} {p q : Point} {n : Nat}

theorem suffix_nonneg (h : u.Regular B) (hp : u.Domain p) (hn : 0 < n)
    (j i : Nat) (hi : i ∈ u.d.entries) : 0 ≤ u.d.suffixH (atom n) p j i := by
  obtain ⟨hx,ht⟩ := (u.admissible hp).2.2 i hi
  have a := atom_bound n hn _ Rat.le_refl
  have z := anchors n hn (padded u.d.letters).length _ Rat.le_refl
  have m := pad_total u.d.letters (p.law i)
  have g := pad_nonneg _ _ hx ht
  have e := entropy_merge _ _ _ a z.zero g (by rw [m]; exact Rat.le_refl)
    h.letters (h.labels i hi j)
  have k := (entropy_range _ _ id a z g m h.letters (fun _ hi => hi)).1
  rw [← identity_entropy _ (pad u.d.letters (p.law i)) h.letters] at e
  unfold Design.suffixH Design.priorH Design.finalH partitionH
  split <;> grind

end EH26.Prune
