module

public import Mathlib.Data.Set.Card
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Union

@[expose] public section

/-! Trace restriction and growth, adapted from the Foucaud–Henning locating-total domination proof.
Both P and Q contain a permanent empty pattern, so their sizes are k+1 and j+1. -/
open Finset
open scoped Classical
noncomputable section
namespace DirectedLD
variable {V : Type*} [Fintype V] (L : V → Set V)

def tr (D : Finset V) (x : V) := D.filter (· ∈ L x)
def sources := univ.filter fun x => L x = ∅
def outside (D : Finset V) := univ \ D
def P (D : Finset V) := insert ∅ ((outside D).image (tr L D))
def Q (D : Finset V) := (P L D).filter fun p =>
  p = ∅ ∨ ∃ x ∉ D, ∃ y ∉ D, x ≠ y ∧ tr L D x = p ∧ tr L D y = p
def X (D : Finset V) := (outside D).filter fun x => tr L D x ∉ Q L D
def R (D : Finset V) := outside D \ X L D

variable {D E : Finset V} {x y : V} {p : Finset V}

@[simp] theorem mem_src : x ∈ sources L ↔ L x = ∅ := by simp [sources]
@[simp] theorem mem_out : x ∈ outside D ↔ x ∉ D := by simp [outside]
omit [Fintype V] in
@[simp] theorem mem_tr : y ∈ tr L D x ↔ y ∈ D ∧ y ∈ L x := mem_filter

theorem mem_P : p ∈ P L D ↔ p = ∅ ∨ ∃ x ∉ D, tr L D x = p := by
  simp only [P, mem_insert, mem_image, mem_out]
theorem row (h : x ∉ D) : tr L D x ∈ P L D := (mem_P L).mpr (.inr ⟨x,h,rfl⟩)
theorem zeroP : ∅ ∈ P L D := (mem_P L).mpr (.inl rfl)
theorem zeroQ : ∅ ∈ Q L D := mem_filter.mpr ⟨zeroP L, .inl rfl⟩
theorem subQ : Q L D ⊆ P L D := filter_subset _ _
theorem mem_Q : p ∈ Q L D ↔ p = ∅ ∨ ∃ x ∉ D, ∃ y ∉ D,
    x ≠ y ∧ tr L D x = p ∧ tr L D y = p := by
  refine ⟨fun h => (mem_filter.mp h).2, fun h => mem_filter.mpr ⟨?_,h⟩⟩
  rcases h with rfl | ⟨x,hx,_,_,_,rfl,_⟩
  · exact zeroP L
  · exact row L hx
theorem mem_X : x ∈ X L D ↔ x ∉ D ∧ tr L D x ∉ Q L D := by
  simp only [X, mem_filter, mem_out]
theorem mem_R : x ∈ R L D ↔ x ∉ D ∧ tr L D x ∈ Q L D := by
  simp only [R, mem_sdiff, mem_out, mem_X]; tauto

theorem uniq (hx : x ∈ X L D) (hy : y ∉ D) (e : tr L D x = tr L D y) : x = y := by
  by_contra ne
  obtain ⟨h,n⟩ := (mem_X L).mp hx
  exact n ((mem_Q L).mpr (.inr ⟨x,h,y,hy,ne,rfl,e.symm⟩))

theorem X_card (D : Finset V) : (X L D).card + (Q L D).card = (P L D).card := by
  have eq : (X L D).image (tr L D) = P L D \ Q L D := by
    ext p
    constructor
    · intro h
      obtain ⟨x,hx,rfl⟩ := mem_image.mp h
      exact mem_sdiff.mpr ⟨row L ((mem_X L).mp hx).1, ((mem_X L).mp hx).2⟩
    · intro h
      obtain ⟨a,b⟩ := mem_sdiff.mp h
      rcases (mem_P L).mp a with rfl | ⟨x,hx,rfl⟩
      · exact (b (zeroQ L)).elim
      · exact mem_image.mpr ⟨x,(mem_X L).mpr ⟨hx,b⟩,rfl⟩
  have inj : Set.InjOn (tr L D) ↑(X L D) :=
    fun _ hx _ hy => uniq L hx ((mem_X L).mp hy).1
  rw [← card_image_of_injOn inj, eq, card_sdiff_add_card_eq_card (subQ L)]

omit [Fintype V] in
theorem restrict_tr {D E : Finset V} (h : D ⊆ E) (x : V) :
    tr L E x ∩ D = tr L D x := by
  ext y
  simp only [mem_inter, mem_tr]
  exact ⟨fun a => ⟨a.2, a.1.2⟩, fun a => ⟨⟨h a.1, a.2⟩, a.1⟩⟩

omit [Fintype V] in
theorem shrink {D E : Finset V} {x y : V} (h : D ⊆ E)
    (e : tr L E x = tr L E y) : tr L D x = tr L D y := by
  rw [← restrict_tr L h x, ← restrict_tr L h y, e]


theorem growth {α β : Type*} [DecidableEq α] {s : Finset α} {t : Finset β} (f : β → α)
    (h : s ⊆ t.image f) {x y : β} (hx : x ∈ t) (hy : y ∈ t)
    (ne : x ≠ y) (eq : f x = f y) : s.card < t.card := by
  have le := card_le_card h
  have lt : (t.image f).card < t.card := by
    apply lt_of_le_of_ne card_image_le
    intro e
    exact ne (injOn_of_card_image_eq e hx hy eq)
  exact lt_of_le_of_lt le lt


end DirectedLD
