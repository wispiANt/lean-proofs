module

public import Mathlib.Data.Set.BooleanAlgebra

/-! Compatible splits and the three-class obstruction, for arbitrary index types. -/

@[expose] public section

namespace BrualdiShen.Staircase

variable {R C : Type*}

/-- The three singleton words, allowing their bitwise complements.
The all-zero word is supplied by the common base row. -/
def SingletonWord (X Y Z : Set R) : Prop :=
  ∃ i, (i ∈ X ∧ i ∉ Y ∧ i ∉ Z) ∨ (i ∉ X ∧ i ∈ Y ∧ i ∈ Z)

structure Rooted (s : C → Set R) : Prop where
  reference : ∃ a, s a = ∅
  base : ∃ i, ∀ x, i ∉ s x
  missing : ∀ x y z, SingletonWord (s x) (s y) (s z) →
    SingletonWord (s y) (s x) (s z) → SingletonWord (s z) (s x) (s y) → False

variable {s : C → Set R} {x y z w : C}

def Meets (s : C → Set R) (x y : C) : Prop := ∃ i, i ∈ s x ∧ i ∈ s y

theorem Meets.symm (h : Meets s x y) : Meets s y x := by
  obtain ⟨i, hx, hy⟩ := h
  exact ⟨i, hy, hx⟩

theorem Rooted.laminar (h : Rooted s) (m : Meets s x y) :
    s x ⊆ s y ∨ s y ⊆ s x := by
  obtain ⟨a, ha⟩ := h.reference
  obtain ⟨i, hx, hy⟩ := m
  by_cases hxy : s x ⊆ s y
  · exact .inl hxy
  obtain ⟨j, hj, hj'⟩ := Set.not_subset.mp hxy
  right
  intro k hk
  by_contra hk'
  apply h.missing x y a
  · exact ⟨j, .inl ⟨hj, hj', by simp [ha]⟩⟩
  · exact ⟨k, .inl ⟨hk, hk', by simp [ha]⟩⟩
  · exact ⟨i, .inr ⟨by simp [ha], hx, hy⟩⟩

theorem Rooted.third (h : Rooted s) (hx : (s x).Nonempty) (hy : (s y).Nonempty)
    (hz : (s z).Nonempty) (hxy : ¬ Meets s x y) (hxz : ¬ Meets s x z) :
    Meets s y z := by
  by_contra hyz
  obtain ⟨i, hi⟩ := hx
  obtain ⟨j, hj⟩ := hy
  obtain ⟨k, hk⟩ := hz
  exact h.missing x y z
    ⟨i, .inl ⟨hi, fun a => hxy ⟨i, hi, a⟩, fun a => hxz ⟨i, hi, a⟩⟩⟩
    ⟨j, .inl ⟨hj, fun a => hxy ⟨j, a, hj⟩, fun a => hyz ⟨j, hj, a⟩⟩⟩
    ⟨k, .inl ⟨hk, fun a => hxz ⟨k, a, hk⟩, fun a => hyz ⟨k, a, hk⟩⟩⟩

structure Fork (s : C → Set R) (x y z : C) : Prop where
  left : (s x).Nonempty
  right : (s y).Nonempty
  apart : ¬ Meets s x y
  le : s x ⊆ s z
  re : s y ⊆ s z

theorem Fork.symm (f : Fork s x y z) : Fork s y x z :=
  ⟨f.right, f.left, fun m => f.apart m.symm, f.re, f.le⟩

theorem Rooted.cover (h : Rooted s) (f : Fork s x y z) :
    s z = s x ∪ s y := by
  refine Set.Subset.antisymm ?_ (Set.union_subset f.le f.re)
  intro i hi
  by_contra hn
  obtain ⟨j, hj⟩ := f.left
  obtain ⟨k, hk⟩ := f.right
  exact h.missing x y z
    ⟨k, .inr ⟨fun a => f.apart ⟨k, a, hk⟩, hk, f.re hk⟩⟩
    ⟨j, .inr ⟨fun a => f.apart ⟨j, hj, a⟩, hj, f.le hj⟩⟩
    ⟨i, .inl ⟨hi, fun a => hn (.inl a), fun a => hn (.inr a)⟩⟩

theorem Rooted.fork_side (h : Rooted s) (f : Fork s x y z) (mx : Meets s w x)
    (my : ¬ Meets s w y) : s w = s x := by
  obtain ⟨i, hi, hi'⟩ := mx
  have wz : s w ⊆ s z := by
    rcases h.laminar (x := w) (y := z) ⟨i, hi, f.le hi'⟩ with a | a
    · exact a
    obtain ⟨j, hj⟩ := f.right
    exact (my ⟨j, a (f.re hj), hj⟩).elim
  have e := h.cover (x := w) (y := y) (z := z) ⟨⟨i, hi⟩, f.right, my, wz, f.re⟩
  apply Set.Subset.antisymm
  · intro j hj
    exact (show j ∈ s x ∪ s y from h.cover f ▸ wz hj).resolve_right (fun a => my ⟨j, hj, a⟩)
  · intro j hj
    exact (show j ∈ s w ∪ s y from e ▸ f.le hj).resolve_right (fun a => f.apart ⟨j, hj, a⟩)

theorem Rooted.fork_classes (h : Rooted s) (f : Fork s x y z) (w : C) :
    s w = ∅ ∨ s w = s x ∨ s w = s y ∨ s w = s z := by
  by_cases hw : (s w).Nonempty
  · right
    by_cases mx : Meets s w x
    · by_cases my : Meets s w y
      · right; right
        have wx := (h.laminar mx).resolve_left (by
          intro a
          obtain ⟨i, hi, hi'⟩ := my
          exact f.apart ⟨i, a hi, hi'⟩)
        have wy := (h.laminar my).resolve_left (by
          intro a
          obtain ⟨i, hi, hi'⟩ := mx
          exact f.apart ⟨i, hi', a hi⟩)
        exact (h.cover (x := x) (y := y) (z := w)
          ⟨f.left, f.right, f.apart, wx, wy⟩).trans (h.cover f).symm
      exact .inl (h.fork_side f mx my)
    exact .inr (.inl (h.fork_side f.symm (h.third f.left hw f.right
      (fun m => mx m.symm) f.apart) mx))
  exact .inl (Set.not_nonempty_iff_eq_empty.mp hw)

/-- Without a fork, intersecting nonempty members form equivalence classes. -/
theorem Rooted.trans (h : Rooted s) (hf : ¬ ∃ x y z, Fork s x y z)
    (mx : Meets s x z) (my : Meets s y z) : Meets s x y := by
  obtain ⟨i, hi, hi'⟩ := mx
  obtain ⟨j, hj, hj'⟩ := my
  rcases h.laminar (x := x) (y := z) ⟨i, hi, hi'⟩ with a | a
  · rcases h.laminar (x := y) (y := z) ⟨j, hj, hj'⟩ with b | b
    · by_contra m
      exact hf ⟨x, y, z, ⟨i, hi⟩, ⟨j, hj⟩, m, a, b⟩
    exact ⟨i, hi, b hi'⟩
  exact ⟨j, a hj', hj⟩

def Orientable (s : C → Set R) : Prop :=
  ∃ t : C → Set R, (∀ x, t x = s x ∨ t x = (s x)ᶜ) ∧
    ∀ x y, t x ⊆ t y ∨ t y ⊆ t x

theorem Rooted.nest (h : Rooted s) (hf : ¬ ∃ x y z, Fork s x y z) :
    Orientable s := by
  classical
  by_cases he : ∃ z, (s z).Nonempty
  · obtain ⟨z, hz⟩ := he
    refine ⟨fun x => if Meets s x z then (s x)ᶜ else s x, ?_, ?_⟩
    · intro x
      dsimp only

      split
      · exact .inr rfl
      · exact .inl rfl
    intro x y
    dsimp only
    split <;> rename_i mx <;> split <;> rename_i my
    · rcases h.laminar (h.trans hf mx my) with a | a
      · exact .inr (Set.compl_subset_compl.mpr a)
      exact .inl (Set.compl_subset_compl.mpr a)
    · exact .inr (fun {i} hi hi' => my (h.trans hf ⟨i, hi, hi'⟩ mx.symm))
    · exact .inl (fun {i} hi hi' => mx (h.trans hf ⟨i, hi, hi'⟩ my.symm))
    by_cases hx : (s x).Nonempty
    · by_cases hy : (s y).Nonempty
      · exact h.laminar (h.third hz hx hy (fun m => mx m.symm) (fun m => my m.symm))
      exact .inr (fun {i} hi => (hy ⟨i, hi⟩).elim)
    exact .inl (fun {i} hi => (hx ⟨i, hi⟩).elim)
  exact ⟨s, fun _ => .inl rfl, fun x _ => .inl (fun {i} hi => (he ⟨x, i, hi⟩).elim)⟩

/-- Classification of normalized systems with no crossing triple. -/
theorem Rooted.classify (h : Rooted s) :
    Orientable s ∨ ∃ x y z, Fork s x y z ∧ s z = s x ∪ s y ∧
      ∀ w, s w = ∅ ∨ s w = s x ∨ s w = s y ∨ s w = s z := by
  by_cases hf : ∃ x y z, Fork s x y z
  · obtain ⟨x, y, z, f⟩ := hf
    exact .inr ⟨x, y, z, f, h.cover f, h.fork_classes f⟩
  exact .inl (h.nest hf)

end BrualdiShen.Staircase
