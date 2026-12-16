/-
Copyright (c) 2026 Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel-Antoniu Bence-Muk
-/
/-
Original upstream code and its MIT license

MIT License

Copyright (c) 2026 Daniel-Antoniu Bence-Muk

Permission is hereby granted, free of charge, to any person obtaining a copy
of this software and associated documentation files (the "Software"), to deal
in the Software without restriction, including without limitation the rights
to use, copy, modify, merge, publish, distribute, sublicense, and/or sell
copies of the Software, and to permit persons to whom the Software is
furnished to do so, subject to the following conditions:

The above copyright notice and this permission notice shall be included in all
copies or substantial portions of the Software.

THE SOFTWARE IS PROVIDED "AS IS", WITHOUT WARRANTY OF ANY KIND, EXPRESS OR
IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY,
FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE
AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER
LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM,
OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE
SOFTWARE.
-/

module

public import EK.Basic

@[expose] public section


/-! Adapted from EMC/Upstream/Families.lean for nonuniform families,
four disjoint members, and upward closure. -/

namespace EK
open Finset
variable {n k : ℕ}

/-! ### Shifting -/

/-- Replace `j` by `i` in `X`, if `j ∈ X` and `i ∉ X`. -/
def shiftSet (i j : Fin n) (X : Finset (Fin n)) : Finset (Fin n) := if j ∈ X ∧ i ∉ X then insert i
    (X.erase j) else X

/-- **The `(i, j)`-shift**: every member `X` is replaced by `shiftSet i j X`,
  unless this set is already a member. -/
def shift (i j : Fin n) (A : Finset (Finset (Fin n))) : Finset (Finset (Fin n)) :=
  A.filter (fun X => shiftSet i j X ∈ A) ∪ (A.filter fun X => shiftSet i j X ∉ A).image (shiftSet i
    j)

/-- `A` is shifted: replacing an element of a member by a smaller one gives a member. -/
def Shifted (A : Finset (Finset (Fin n))) : Prop :=
  ∀ X ∈ A, ∀ i j : Fin n, i < j → j ∈ X → i ∉ X → insert i (X.erase j) ∈ A

/-- The transposition of `i` and `j`, applied to a set. -/
def swapSet (i j : Fin n) (X : Finset (Fin n)) : Finset (Fin n) := X.map (Equiv.swap i
    j).toEmbedding

lemma mem_swapSet {i j x : Fin n} {X : Finset (Fin n)} : x ∈ swapSet i j X ↔ Equiv.swap i j x ∈ X
    := by
  rw [swapSet, mem_map_equiv, Equiv.symm_swap]

lemma card_swapSet (i j : Fin n) (X : Finset (Fin n)) : #(swapSet i j X) = #X := card_map _

lemma swapSet_injective (i j : Fin n) : Function.Injective (swapSet i j) := map_injective _

lemma disjoint_swapSet {i j : Fin n} {X Y : Finset (Fin n)} : Disjoint (swapSet i j X) (swapSet i j
    Y) ↔ Disjoint X Y :=
  disjoint_map _

lemma swapSet_swapSet (i j : Fin n) (X : Finset (Fin n)) : swapSet i j (swapSet i j X) = X := by
  ext x
  rw [mem_swapSet, mem_swapSet, Equiv.swap_apply_self]

lemma insert_erase_eq_swapSet {i j : Fin n} {X : Finset (Fin n)} (hj : j ∈ X) (hi : i ∉ X) :
    insert i (X.erase j) = swapSet i j X := by
  have hij : i ≠ j := fun h => hi (h ▸ hj)
  ext x
  rw [mem_swapSet, mem_insert, mem_erase]
  rcases eq_or_ne x i with rfl | h1
  · simp [hj]
  rcases eq_or_ne x j with rfl | h2
  · simp [hi, h1]
  · simp [h1, h2, Equiv.swap_apply_of_ne_of_ne h1 h2]

lemma swapSet_of_notMem {i j : Fin n} {X : Finset (Fin n)} (hi : i ∉ X) (hj : j ∉ X) : swapSet i j
    X = X := by
  ext x
  rw [mem_swapSet]
  rcases eq_or_ne x i with rfl | h1
  · simp [hi, hj]
  rcases eq_or_ne x j with rfl | h2
  · simp [hi, hj]
  · rw [Equiv.swap_apply_of_ne_of_ne h1 h2]

lemma shiftSet_of_pos {i j : Fin n} {X : Finset (Fin n)} (hj : j ∈ X) (hi : i ∉ X) : shiftSet i j X
    = swapSet i j X := by
  rw [shiftSet, ite_eq_left ⟨hj, hi⟩, insert_erase_eq_swapSet hj hi]

lemma shiftSet_of_neg {i j : Fin n} {X : Finset (Fin n)} (h : ¬(j ∈ X ∧ i ∉ X)) : shiftSet i j X =
    X := ite_eq_right h

/-- A set that is replaced contains `j` and not `i`. -/
lemma moved {i j : Fin n} {A : Finset (Finset (Fin n))} {X : Finset (Fin n)} (hX : X ∈ A) (h :
    shiftSet i j X ∉ A) :
    j ∈ X ∧ i ∉ X := by
  by_contra hc
  rw [shiftSet, ite_eq_right hc] at h
  exact h hX

lemma shiftSet_injOn (i j : Fin n) (A : Finset (Finset (Fin n))) :
    Set.InjOn (shiftSet i j) (A.filter fun X => shiftSet i j X ∉ A : Finset (Finset (Fin n))) := by
  intro X hX Y hY h
  rw [mem_coe, mem_filter] at hX hY
  obtain ⟨a1, a2⟩ := moved hX.1 hX.2
  obtain ⟨b1, b2⟩ := moved hY.1 hY.2
  rw [shiftSet_of_pos a1 a2, shiftSet_of_pos b1 b2] at h
  exact swapSet_injective i j h

lemma mem_shift {i j : Fin n} {A : Finset (Finset (Fin n))} {Z : Finset (Fin n)} :
    Z ∈ shift i j A ↔ (Z ∈ A ∧ shiftSet i j Z ∈ A) ∨ ∃ X ∈ A, shiftSet i j X ∉ A ∧ shiftSet i j X =
      Z := by
  simp only [shift, mem_union, mem_filter, mem_image, and_assoc]

/-- Sums over the shifted family. -/
lemma sum_shift {M : Type*} [AddCommMonoid M] (i j : Fin n) (A : Finset (Finset (Fin n))) (f :
    Finset (Fin n) → M) :
    ∑ X ∈ shift i j A, f X =
      ∑ X ∈ A.filter (fun X => shiftSet i j X ∈ A), f X + ∑ X ∈ A.filter (fun X =>
        shiftSet i j X ∉ A), f (shiftSet i j X) := by
  rw [shift, sum_union, sum_image (shiftSet_injOn i j A)]
  rw [disjoint_left]
  intro Z h1 h2
  rw [mem_filter] at h1
  obtain ⟨X, hX, rfl⟩ := mem_image.mp h2
  exact (mem_filter.mp hX).2 h1.1

lemma card_shiftSet (i j : Fin n) (X : Finset (Fin n)) : #(shiftSet i j X) = #X := by
  by_cases h : j ∈ X ∧ i ∉ X
  · rw [shiftSet_of_pos h.1 h.2, card_swapSet]
  · rw [shiftSet, ite_eq_right h]

/-- **Shifting keeps the number of members.** -/
theorem card_shift (i j : Fin n) (A : Finset (Finset (Fin n))) : #(shift i j A) = #A := by
  rw [card_eq_sum_ones, sum_shift, card_eq_sum_ones]
  exact sum_filter_add_sum_filter_not A _ _

/-- A member of `shift i j A` outside `A` contains `i` and not `j`, and the transposition brings it
  back to `A`. -/
lemma new_member {i j : Fin n} {A : Finset (Finset (Fin n))} {Z : Finset (Fin n)} (hZ : Z ∈ shift i
    j A) (hA : Z ∉ A) :
    i ∈ Z ∧ j ∉ Z ∧ swapSet i j Z ∈ A := by
  rcases mem_shift.mp hZ with h | ⟨X, hX, h1, rfl⟩
  · exact absurd h.1 hA
  · obtain ⟨a1, a2⟩ := moved hX h1
    rw [shiftSet_of_pos a1 a2]
    refine ⟨?_, ?_, ?_⟩
    · rwa [mem_swapSet, Equiv.swap_apply_left]
    · rwa [mem_swapSet, Equiv.swap_apply_right]
    · rwa [swapSet_swapSet]

/-- If `Z ∈ shift i j A` is not in `A` and `F ∈ shift i j A` is disjoint from `Z`,
  then the transposition maps `F` into `A`. -/
lemma swap_other {i j : Fin n} {A : Finset (Finset (Fin n))} {Z F : Finset (Fin n)} (hZ : Z ∈ shift
    i j A) (hA : Z ∉ A)
    (hF : F ∈ shift i j A) (hd : Disjoint Z F) : swapSet i j F ∈ A := by
  have hi : i ∉ F := disjoint_left.mp hd (new_member hZ hA).1
  have hFA : F ∈ A := by
    by_contra h
    exact hi (new_member hF h).1
  by_cases hj : j ∈ F
  · rcases mem_shift.mp hF with h | ⟨X, hX, h1, rfl⟩
    · rw [← shiftSet_of_pos hj hi]
      exact h.2
    · exact absurd hFA h1
  · rwa [swapSet_of_notMem hi hj]

/-! ### Termination -/

/-- The total weight `∑_{X ∈ A} ∑_{x ∈ X} x`. -/
def weight (A : Finset (Finset (Fin n))) : ℕ := ∑ X ∈ A, ∑ x ∈ X, (x : ℕ)

lemma sum_shiftSet_lt {i j : Fin n} (hij : i < j) {X : Finset (Fin n)} (hj : j ∈ X) (hi : i ∉ X) :
    ∑ x ∈ shiftSet i j X, (x : ℕ) < ∑ x ∈ X, (x : ℕ) := by
  have h1 : i ∉ X.erase j := fun h => hi (mem_of_mem_erase h)
  rw [shiftSet, ite_eq_left ⟨hj, hi⟩, sum_insert h1, ← add_sum_erase X (fun x => (x : ℕ)) hj]
  exact Nat.add_lt_add_right (Fin.lt_def.mp hij) _

/-- If no member is replaced, the family does not change. -/
lemma exists_moved {i j : Fin n} {A : Finset (Finset (Fin n))} (h : shift i j A ≠ A) : ∃ X ∈ A,
    shiftSet i j X ∉ A := by
  by_contra hc
  push Not at hc
  refine h ?_
  rw [shift, filter_true_of_mem hc, filter_false_of_mem (fun X hX => not_not.mpr (hc X hX)),
    image_empty, union_empty]

/-- A shift that changes the family decreases its weight. -/
theorem weight_shift_lt {i j : Fin n} (hij : i < j) {A : Finset (Finset (Fin n))} (h : shift i j A
    ≠ A) :
    weight (shift i j A) < weight A := by
  obtain ⟨X, hX, h1⟩ := exists_moved h
  unfold weight
  rw [sum_shift, ← sum_filter_add_sum_filter_not A (fun X => shiftSet i j X ∈ A)]
  refine Nat.add_lt_add_left (sum_lt_sum_of_nonempty ⟨X, mem_filter.mpr ⟨hX, h1⟩⟩ fun Z hZ => ?_) _
  rw [mem_filter] at hZ
  obtain ⟨a1, a2⟩ := moved hZ.1 hZ.2
  exact sum_shiftSet_lt hij a1 a2

/-- A family that no shift changes is shifted. -/
lemma shifted_of_forall {A : Finset (Finset (Fin n))} (h : ∀ i j : Fin n,
    i < j → shift i j A = A) : Shifted A := by
  intro X hX i j hij hj hi
  by_contra hc
  have e : shiftSet i j X = insert i (X.erase j) := ite_eq_left ⟨hj, hi⟩
  rw [← e] at hc
  exact hc ((h i j hij) ▸ mem_shift.mpr (Or.inr ⟨X, hX, hc, rfl⟩))

/-- **Induction along shifts.** -/
theorem shift_induction {P : Finset (Finset (Fin n)) → Prop} (base : ∀ A, Shifted A → P A)
    (step : ∀ A (i j : Fin n), i < j → P (shift i j A) → P A) (A : Finset (Finset (Fin n))) : P A
      := by
  induction hw : weight A using Nat.strong_induction_on generalizing A with
  | _ w ih =>
    subst hw
    by_cases hall : ∀ i j : Fin n, i < j → shift i j A = A
    · exact base A (shifted_of_forall hall)
    · push Not at hall
      obtain ⟨i, j, hij, hne⟩ := hall
      exact step A i j hij (ih _ (weight_shift_lt hij hne) _ rfl)

theorem NoFour.shift {F : Family k} (h : NoFour F) (i j : Point k) :
    NoFour (EK.shift i j F) := by
  intro A ha B hb C hc D hd ab ac ad bc bd cd dab dac dad dbc dbd dcd
  have transport (a : swapSet i j A ∈ F) (b : swapSet i j B ∈ F)
      (c : swapSet i j C ∈ F) (d : swapSet i j D ∈ F) : False :=
    h _ a _ b _ c _ d
      ((swapSet_injective i j).ne ab) ((swapSet_injective i j).ne ac)
      ((swapSet_injective i j).ne ad) ((swapSet_injective i j).ne bc)
      ((swapSet_injective i j).ne bd) ((swapSet_injective i j).ne cd)
      (disjoint_swapSet.mpr dab) (disjoint_swapSet.mpr dac) (disjoint_swapSet.mpr dad)
      (disjoint_swapSet.mpr dbc) (disjoint_swapSet.mpr dbd) (disjoint_swapSet.mpr dcd)
  by_cases a : A ∈ F
  · by_cases b : B ∈ F
    · by_cases c : C ∈ F
      · by_cases d : D ∈ F
        · exact h _ a _ b _ c _ d ab ac ad bc bd cd dab dac dad dbc dbd dcd
        exact transport (swap_other hd d ha dad.symm) (swap_other hd d hb dbd.symm)
          (swap_other hd d hc dcd.symm) (new_member hd d).2.2
      exact transport (swap_other hc c ha dac.symm) (swap_other hc c hb dbc.symm)
        (new_member hc c).2.2 (swap_other hc c hd dcd)
    exact transport (swap_other hb b ha dab.symm) (new_member hb b).2.2
      (swap_other hb b hc dbc) (swap_other hb b hd dbd)
  exact transport (new_member ha a).2.2 (swap_other ha a hb dab)
    (swap_other ha a hc dac) (swap_other ha a hd dad)

lemma shiftSet_mono (i j : Fin n) {X Y : Finset (Fin n)} (h : X ⊆ Y) :
    shiftSet i j X ⊆ shiftSet i j Y := by
  unfold shiftSet
  simp only [Finset.subset_iff] at *
  split <;> split <;> try simp only [mem_insert, mem_erase]
  all_goals grind

theorem upward_shift {F : Family k} (hu : ∀ A ∈ F, ∀ B, A ⊆ B → B ∈ F)
    (i j : Point k) : ∀ A ∈ shift i j F, ∀ B, A ⊆ B → B ∈ shift i j F := by
  intro A ha B hab
  apply mem_shift.mpr
  rcases mem_shift.mp ha with ⟨a, b⟩ | ⟨X, hx, hn, rfl⟩
  · exact Or.inl ⟨hu _ a _ hab, hu _ b _ (shiftSet_mono i j hab)⟩
  obtain ⟨hj, hi⟩ := moved hx hn
  rw [shiftSet_of_pos hj hi] at hab
  have hbi : i ∈ B := hab (by rwa [mem_swapSet, Equiv.swap_apply_left])
  by_cases b : B ∈ F
  · exact Or.inl ⟨b, by simpa [shiftSet, hbi]⟩
  have hbj : j ∉ B := by
    intro bj
    apply b
    apply hu X hx B
    intro x h
    by_cases e : x = j
    · exact e.symm ▸ bj
    rw [← insert_erase_eq_swapSet hj hi] at hab
    exact hab (mem_insert_of_mem (mem_erase.mpr ⟨e, h⟩))
  have hb : swapSet i j B ∈ F := by
    apply hu X hx
    intro x h
    rw [mem_swapSet]
    apply hab
    rwa [mem_swapSet, Equiv.swap_apply_self]
  have e : shiftSet i j (swapSet i j B) = B := by
    rw [shiftSet_of_pos (by rwa [mem_swapSet, Equiv.swap_apply_right])
      (by rwa [mem_swapSet, Equiv.swap_apply_left]), swapSet_swapSet]
  exact Or.inr ⟨_, hb, by rwa [e], e⟩

theorem layer_card_shift (F : Family k) (i j : Point k) (r : ℕ) :
    ((shift i j F).filter fun X => X.card = r).card =
    (F.filter fun X => X.card = r).card := by
  rw [Finset.card_filter, sum_shift, Finset.card_filter]
  simp only [card_shiftSet]
  exact sum_filter_add_sum_filter_not F _ _

theorem exists_shifted_layers (F : Family k) (hf : NoFour F) (he : ∅ ∉ F) :
    ∃ G : Family k, NoFour G ∧ ∅ ∉ G ∧ Shifted G ∧ G.card = F.card ∧
      (∀ r, (G.filter fun X => X.card = r).card = (F.filter fun X => X.card = r).card) ∧
      ((∀ A ∈ F, ∀ B, A ⊆ B → B ∈ F) → ∀ A ∈ G, ∀ B, A ⊆ B → B ∈ G) := by
  revert hf he
  induction F using shift_induction with
  | base A h => exact fun hf he => ⟨A, hf, he, h, rfl, fun _ => rfl, id⟩
  | step A i j _ ih =>
    intro hf he
    have he' : ∅ ∉ shift i j A := fun h => notMem_empty i (new_member h he).1
    obtain ⟨G, hg, hge, hs, hc, hl, hu⟩ := ih (hf.shift i j) he'
    exact ⟨G, hg, hge, hs, hc.trans (card_shift i j A),
      fun r => (hl r).trans (layer_card_shift A i j r), fun h => hu (upward_shift h i j)⟩

theorem exists_shifted (F : Family k) (hf : NoFour F) (he : ∅ ∉ F) :
    ∃ G : Family k, NoFour G ∧ ∅ ∉ G ∧ Shifted G ∧ G.card = F.card := by
  obtain ⟨G, h, e, s, c, -⟩ := exists_shifted_layers F hf he
  exact ⟨G, h, e, s, c⟩

theorem exists_shifted_up (F : Family k) (hf : NoFour F) (he : ∅ ∉ F)
    (hu : ∀ A ∈ F, ∀ B, A ⊆ B → B ∈ F) :
    ∃ G : Family k, NoFour G ∧ ∅ ∉ G ∧ Shifted G ∧ G.card = F.card ∧
      (∀ A ∈ G, ∀ B, A ⊆ B → B ∈ G) := by
  obtain ⟨G, h, e, s, c, _, u⟩ := exists_shifted_layers F hf he
  exact ⟨G, h, e, s, c, u hu⟩

end EK
