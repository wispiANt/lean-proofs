module

public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Finset.Card

@[expose] public section

/-! Finite traces for locating-total domination. -/
open Finset
open scoped Classical
noncomputable section
namespace FoucaudHenning
variable {V : Type*} [Fintype V] (G : SimpleGraph V)

def tr (D : Finset V) (x : V) := D.filter (G.Adj x)

def TD (D : Finset V) := ∀ x, ∃ y ∈ D, G.Adj x y

def LTD (D : Finset V) := TD G D ∧
  ∀ x ∉ D, ∀ y ∉ D, tr G D x = tr G D y → x = y

def outside (D : Finset V) := univ \ D

def patterns (D : Finset V) := (outside D).image (tr G D)

def k (D : Finset V) := (patterns G D).card

def P (S : Finset V) := S.filter fun b => {b} ∈ patterns G S

@[simp] theorem mem_out {D : Finset V} {x : V} : x ∈ outside D ↔ x ∉ D := by
  simp [outside]

omit [Fintype V] in
@[simp] theorem mem_tr {D : Finset V} {x y : V} :
    y ∈ tr G D x ↔ y ∈ D ∧ G.Adj x y := mem_filter

theorem mem_patterns {D : Finset V} {T : Finset V} :
    T ∈ patterns G D ↔ ∃ x ∉ D, tr G D x = T := by
  simp only [patterns, mem_image, mem_out]

theorem P_sub (S : Finset V) : P G S ⊆ S := filter_subset _ _

omit [Fintype V] in
theorem restrict_tr {D E : Finset V} (h : D ⊆ E) (x : V) :
    tr G E x ∩ D = tr G D x := by
  ext y
  simp only [mem_inter, mem_tr]
  exact ⟨fun a => ⟨a.2, a.1.2⟩, fun a => ⟨⟨h a.1, a.2⟩, a.1⟩⟩

omit [Fintype V] in
theorem shrink {D E : Finset V} {x y : V} (h : D ⊆ E)
    (e : tr G E x = tr G E y) : tr G D x = tr G D y := by
  rw [← restrict_tr G h x, ← restrict_tr G h y, e]

omit [Fintype V] in
theorem td_mono {D E : Finset V} (h : D ⊆ E) (t : TD G D) : TD G E := by
  intro x
  obtain ⟨y, hy, a⟩ := t x
  exact ⟨y, h hy, a⟩

theorem growth {α β : Type*} [DecidableEq α] {s : Finset α} {t : Finset β} (f : β → α)
    (h : s ⊆ t.image f) {x y : β} (hx : x ∈ t) (hy : y ∈ t)
    (ne : x ≠ y) (eq : f x = f y) : s.card < t.card := by
  have le := card_le_card h
  have lt : (t.image f).card < t.card := by
    apply lt_of_le_of_ne card_image_le
    intro e
    exact ne (injOn_of_card_image_eq e hx hy eq)
  exact lt_of_le_of_lt le lt

end FoucaudHenning
