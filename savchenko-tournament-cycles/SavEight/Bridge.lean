module

public import SavEight.Count8
public import SavEight.Deltas

@[expose] public section

/-!
# From tournaments to sign matrices
-/

namespace SavchenkoEight
open Finset Matrix
open scoped Classical

variable {V : Type*} [Fintype V]

set_option linter.unusedSectionVars false

/-- The sign matrix of a tournament. -/
noncomputable def sgn (T : Tournament V) : Matrix V V ℚ := fun i j =>
  if T.arc i j then 1 else if T.arc j i then -1 else 0

theorem ncard_sum (p : V → Prop) : (({w | p w}.ncard : ℕ) : ℚ) = ∑ w, if p w then 1 else 0 := by
  rw [Set.ncard_eq_toFinset_card', Finset.sum_boole]
  congr 2; ext w; simp

theorem sgn_eq (T : Tournament V) (i j : V) :
    sgn T i j = (if T.arc i j then 1 else 0) - (if T.arc j i then 1 else 0) := by
  have h1 := T.irrefl i
  by_cases e : i = j
  · subst e; simp [sgn, h1]
  · have := T.oneArc i j e
    simp only [sgn]; split_ifs <;> first | (exfalso; tauto) | norm_num

theorem sum_sgn (T : Tournament V) (i : V) :
    ∑ j, sgn T i j = ({w | T.arc i w}.ncard : ℚ) - {w | T.arc w i}.ncard := by
  simp only [ncard_sum, sgn_eq, sum_sub_distrib]

/-- The sign conditions without regularity. -/
theorem sgn_basic (T : Tournament V) : (∀ i, sgn T i i = 0) ∧ (∀ i j, sgn T j i = -sgn T i j) ∧
    (∀ i j, i ≠ j → sgn T i j * sgn T i j = 1) := by
  refine ⟨fun i => by simp [sgn_eq], fun i j => by simp only [sgn_eq]; ring, fun i j h => ?_⟩
  have := T.oneArc i j h
  simp only [sgn]; split_ifs <;> first | (exfalso; tauto) | norm_num

theorem regular_iff (T : Tournament V) : T.Regular ↔ ∀ i, ∑ j, sgn T i j = 0 := by
  refine forall_congr' fun i => ?_
  rw [sum_sgn, sub_eq_zero, Nat.cast_inj]

theorem isSign_iff (T : Tournament V) : T.Regular ↔ IsSign (sgn T) := by
  rw [regular_iff]
  obtain ⟨h1, h2, h3⟩ := sgn_basic T
  exact ⟨fun h => ⟨h1, h2, h3, h⟩, fun h => h.row⟩

theorem arc_ind (T : Tournament V) (i j : V) :
    bOf (sgn T) i j = if T.arc i j then 1 else 0 := by
  have h1 := T.irrefl i
  by_cases e : i = j
  · subst e; simp [bOf, mJ, sgn, h1]
  · have := T.oneArc i j e
    simp only [bOf, mJ, sgn, Matrix.smul_apply, Matrix.add_apply, Matrix.sub_apply,
      Matrix.one_apply, ite_eq_right e, smul_eq_mul]
    split_ifs <;> first | (exfalso; tauto) | norm_num

theorem count_walks (T : Tournament V) : 8 * (T.cycleCount 8 : ℚ) =
    ∑ x : Fin 8 → V, if Function.Injective x then walk (bOf (sgn T)) x else 0 := by
  have h := cycleCount_mul T 7 (by norm_num)
  have h' : ((8 * T.cycleCount 8 : ℕ) : ℚ) = Nat.card (ClosedSeq T 7) := by exact_mod_cast h
  push_cast at h'
  rw [h', ClosedSeq, Nat.card_eq_fintype_card, Fintype.card_subtype, ← Finset.sum_boole]
  refine sum_congr rfl fun x _ => ?_
  simp only [walk, arc_ind, Finset.prod_ite_zero, Finset.prod_const_one, mem_univ, true_implies]
  by_cases h1 : Function.Injective x <;> simp [h1]

/-- **The number of 8-cycles of a regular tournament.** -/
theorem eight_cycles (T : Tournament V) (hT : T.Regular) : 2048 * (T.cycleCount 8 : ℚ) =
    ord V ^ 8 - 20 * ord V ^ 7 + 150 * ord V ^ 6 - 544 * ord V ^ 5 + 894 * ord V ^ 4
      - 544 * ord V ^ 3 + 63 * ord V
      + (-8 * ord V ^ 3 + 132 * ord V ^ 2 - 520 * ord V + 894) * S4 (sgn T)
      + (208 - 16 * ord V) * Th (sgn T) + (104 - 8 * ord V) * K3 (sgn T)
      - 36 * S6 (sgn T) + 8 * X (sgn T) + 2 * K4 (sgn T) - 4 * Y (sgn T) + S8 (sgn T) := by
  rw [← ((isSign_iff T).mp hT).injective_walks, ← count_walks]; ring

/-! ### Double regularity -/

theorem induce_regular (T : Tournament V) (S : Set V) : (T.induce S).Regular ↔
    ∀ y ∈ S, ∑ w, (if w ∈ S then sgn T y w else 0) = 0 := by
  have e : ∀ (p : V → Prop), {w : S | p w}.ncard = {w | w ∈ S ∧ p w}.ncard := by
    intro p
    rw [← Set.ncard_image_of_injective _ Subtype.val_injective]
    congr 1; ext w; simp [and_comm]
  have key : ∀ y, ∑ w, (if w ∈ S then sgn T y w else 0) =
      ({w | w ∈ S ∧ T.arc y w}.ncard : ℚ) - {w | w ∈ S ∧ T.arc w y}.ncard := by
    intro y
    simp only [ncard_sum, sgn_eq, ← sum_sub_distrib]
    refine sum_congr rfl fun w _ => ?_
    by_cases h : w ∈ S <;> simp [h]
  constructor
  · intro h y hy
    have := h ⟨y, hy⟩
    rw [key, sub_eq_zero, Nat.cast_inj]
    rw [← e, ← e]; exact this
  · rintro h ⟨y, hy⟩
    have := h y hy
    rw [key, sub_eq_zero, Nat.cast_inj, ← e, ← e] at this
    exact this

theorem out_set_sum {A : Matrix V V ℚ} (h : IsSign A) (v y : V) :
    ∑ w, (1 - (if v = w then 1 else 0) + A v w) * A y w = -A y v + mM A v y := by
  simp only [add_mul, sub_mul, one_mul, sum_add_distrib, sum_sub_distrib, h.row, ite_mul, zero_mul,
    sum_ite_eq, mem_univ, ite_true, h.M_eq]
  ring

theorem in_set_sum {A : Matrix V V ℚ} (h : IsSign A) (v y : V) :
    ∑ w, (1 - (if v = w then 1 else 0) - A v w) * A y w = -A y v - mM A v y := by
  simp only [sub_mul, one_mul, sum_sub_distrib, h.row, ite_mul, zero_mul,
    sum_ite_eq, mem_univ, ite_true, h.M_eq]
  ring

theorem indicator_out (T : Tournament V) (v w : V) (r : ℚ) : 2 * (if T.arc v w then r else 0) =
    (1 - (if v = w then 1 else 0) + sgn T v w) * r := by
  have := arc_ind T v w
  simp only [bOf, mJ, Matrix.smul_apply, Matrix.add_apply, Matrix.sub_apply, Matrix.one_apply,
    smul_eq_mul] at this
  have e : (if T.arc v w then r else 0) = (if T.arc v w then 1 else 0) * r := by split_ifs <;> ring
  rw [e, ← this]; ring

theorem indicator_in (T : Tournament V) (v w : V) (r : ℚ) : 2 * (if T.arc w v then r else 0) =
    (1 - (if v = w then 1 else 0) - sgn T v w) * r := by
  rw [indicator_out, (sgn_basic T).2.1 v w]; simp only [eq_comm (a := w)]; ring

theorem sgn_of_arc (T : Tournament V) {v w : V} (h : T.arc v w) : sgn T v w = 1 := by simp [sgn, h]

/-- A regular tournament is doubly regular exactly when the rows of its sign matrix have
constant inner product `-1`. -/
theorem doublyRegular_iff (T : Tournament V) :
    T.DoublyRegular ↔ IsSign (sgn T) ∧ ∀ i j, i ≠ j → mM (sgn T) i j = -1 := by
  unfold Tournament.DoublyRegular
  rw [isSign_iff]
  refine and_congr_right fun h => ?_
  have o : ∀ v y, 2 * ∑ w, (if w ∈ {w | T.arc v w} then sgn T y w else 0) =
      -sgn T y v + mM (sgn T) v y := by
    intro v y
    rw [← out_set_sum h, mul_sum]
    exact sum_congr rfl fun w _ => indicator_out T v w _
  have i : ∀ v y, 2 * ∑ w, (if w ∈ {w | T.arc w v} then sgn T y w else 0) =
      -sgn T y v - mM (sgn T) v y := by
    intro v y
    rw [← in_set_sum h, mul_sum]
    exact sum_congr rfl fun w _ => indicator_in T v w _
  constructor
  · intro H
    have arcs : ∀ v y, T.arc v y → mM (sgn T) v y = -1 := by
      intro v y a
      have := (induce_regular T _).mp (H v).1 y a
      have e := o v y
      rw [this, h.skew v y, sgn_of_arc T a] at e
      linarith
    intro v y ne
    by_cases a : T.arc v y
    · exact arcs v y a
    · rw [← h.M_symm]; exact arcs y v ((T.oneArc y v ne.symm).mpr a)
  · intro H v
    refine ⟨(induce_regular T _).mpr fun y a => ?_, (induce_regular T _).mpr fun y a => ?_⟩
    · have a' : T.arc v y := a
      have ne : v ≠ y := by rintro rfl; exact T.irrefl _ a'
      have e := o v y
      rw [H v y ne, h.skew v y, sgn_of_arc T a'] at e
      linarith
    · have a' : T.arc y v := a
      have ne : v ≠ y := by rintro rfl; exact T.irrefl _ a'
      have e := i v y
      rw [H v y ne, sgn_of_arc T a'] at e
      linarith

/-! ### The reversal -/

theorem sgn_reverse (T : Tournament V) (a b c : V) :
    sgn (T.reverseOn {a, b, c}) = rev (sgn T) a b c := by
  ext i j
  have h1 := (sgn_basic T).2.1 i j
  simp only [rev, sgn_eq, Tournament.reverseOn, Set.mem_insert_iff, Set.mem_singleton_iff]
  by_cases h : (i = a ∨ i = b ∨ i = c) ∧ (j = a ∨ j = b ∨ j = c)
  · simp only [h, true_and, not_true_eq_false, false_and, or_false, ite_true, neg_sub, and_self]
  · have h' : ¬ ((j = a ∨ j = b ∨ j = c) ∧ (i = a ∨ i = b ∨ i = c)) := fun x => h x.symm
    simp only [← and_assoc, h, h', false_and, false_or, not_false_eq_true, true_and, ite_false]

theorem tri_of (D : Tournament V) (hD : D.DoublyRegular) {a b c : V} (hab : D.arc a b)
    (hbc : D.arc b c) (hca : D.arc c a) : Tri (sgn D) a b c := by
  obtain ⟨h1, h2⟩ := (doublyRegular_iff D).mp hD
  exact ⟨h1, h2, sgn_of_arc D hab, sgn_of_arc D hbc, sgn_of_arc D hca⟩

end SavchenkoEight
