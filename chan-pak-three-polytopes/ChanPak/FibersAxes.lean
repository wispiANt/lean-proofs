module

public import ChanPak.FibersVolume

@[expose] public section


/-! Coordinate lists for the two pieces, putting the shared coordinate into
the first or second ordered block respectively. -/
open Set MeasureTheory
open scoped Classical
noncomputable section
namespace ChanPak.Fibers

theorem rest_card (P : Marked) : Fintype.card (Rest P) = size P - 1 := by
  unfold Rest
  rw [Fintype.card_subtype_compl (fun i => i = P.mark), Fintype.card_subtype_eq]
  rfl

theorem count_idx (P Q : Marked) :
    Fintype.card (Idx P Q) = size P + size Q := by
  have p : 0 < size P := Fintype.card_pos_iff.mpr ⟨P.mark⟩
  have q : 0 < size Q := Fintype.card_pos_iff.mpr ⟨Q.mark⟩
  unfold Idx
  rw [Fintype.card_sum, Fintype.card_sum, rest_card, rest_card, Fintype.card_bool]
  omega

variable (P Q : Marked)

def slot {X : Type} (a : X) (t : Rest P → X) (i : P.carrier) : X :=
  if h : i = P.mark then a else t ⟨i,h⟩

@[simp] theorem slot_mark {X : Type} (a : X) (t : Rest P → X) :
    slot P a t P.mark = a := by simp [slot]

@[simp] theorem slot_other {X : Type} (a : X) (t : Rest P → X) (i : Rest P) :
    slot P a t i.val = t i := by simp [slot, i.property]

def leftList : Axes P.carrierᵒᵈ (Rest Q) → Idx P Q :=
  Sum.elim (Sum.elim (slot P w u) v) (fun _ => z)

def rightList : Axes (Rest P)ᵒᵈ Q.carrier → Idx P Q :=
  Sum.elim (Sum.elim u (slot Q w v)) (fun _ => z)

def leftAxes : Axes P.carrierᵒᵈ (Rest Q) ≃ Idx P Q :=
  Equiv.ofBijective (leftList P Q) <| by
    rw [Fintype.bijective_iff_surjective_and_card]
    refine ⟨?_, ?_⟩
    · rintro ((i|j)|(_|_))
      · exact ⟨.inl (.inl i.val), slot_other P w u i⟩
      · exact ⟨.inl (.inr j), rfl⟩
      · exact ⟨.inl (.inl P.mark), slot_mark P w u⟩
      · exact ⟨.inr (), rfl⟩
    · have q : 0 < size Q := Fintype.card_pos_iff.mpr ⟨Q.mark⟩
      unfold Axes
      rw [count_idx, Fintype.card_sum, Fintype.card_sum, Fintype.card_orderDual,
        rest_card, Fintype.card_unit, ← show size P = Fintype.card P.carrier from rfl]
      omega

def rightAxes : Axes (Rest P)ᵒᵈ Q.carrier ≃ Idx P Q :=
  Equiv.ofBijective (rightList P Q) <| by
    rw [Fintype.bijective_iff_surjective_and_card]
    refine ⟨?_, ?_⟩
    · rintro ((i|j)|(_|_))
      · exact ⟨.inl (.inl i), rfl⟩
      · exact ⟨.inl (.inr j.val), slot_other Q w v j⟩
      · exact ⟨.inl (.inr Q.mark), slot_mark Q w v⟩
      · exact ⟨.inr (), rfl⟩
    · have p : 0 < size P := Fintype.card_pos_iff.mpr ⟨P.mark⟩
      unfold Axes
      rw [count_idx, Fintype.card_sum, Fintype.card_sum, Fintype.card_orderDual,
        rest_card, Fintype.card_unit, ← show size Q = Fintype.card Q.carrier from rfl]
      omega

def shift (p : ℝ) : Idx P Q → ℝ :=
  Sum.elim (fun _ => 0) (fun b => if b then 0 else p)

theorem mono_extend {X : Type} [Preorder X] (a : X) (t : Rest P → X) :
    Monotone (slot P a t) ↔ Monotone t ∧ (∀ i : Rest P, P.mark < i.val → a ≤ t i) := by
  constructor
  · intro h
    constructor
    · intro i j hij
      simpa only [slot_other] using h (show i.val ≤ j.val from hij)
    · intro i hi
      simpa only [slot_mark, slot_other] using h hi.le
  · rintro ⟨hm, ha⟩ i j hij
    by_cases hj : j = P.mark
    · subst j
      rw [P.minimal.eq_of_le hij]
    by_cases hi : i = P.mark
    · subst i
      rw [slot_mark]
      exact (ha ⟨j,hj⟩ (lt_of_le_of_ne hij (Ne.symm hj))).trans_eq
        (slot_other P a t ⟨j,hj⟩).symm
    exact (slot_other P a t ⟨i,hi⟩).trans_le <|
      (hm (show (⟨i,hi⟩ : Rest P) ≤ ⟨j,hj⟩ from hij)).trans_eq (slot_other P a t ⟨j,hj⟩).symm

theorem bound_extend (a : ℝ) (t : Rest P → ℝ) (p : ℝ) :
    (∀ i, slot P a t i ∈ Icc 0 p) ↔ a ∈ Icc 0 p ∧ (∀ i, t i ∈ Icc 0 p) := by
  constructor
  · intro h
    exact ⟨by simpa only [slot_mark] using h P.mark,
      fun i => by simpa only [slot_other] using h i.val⟩
  · rintro ⟨ha, ht⟩ i
    by_cases hi : i = P.mark
    · simpa only [hi, slot_mark] using ha
    · rw [show slot P a t i = t ⟨i,hi⟩ from slot_other P a t ⟨i,hi⟩]
      exact ht _

end ChanPak.Fibers
