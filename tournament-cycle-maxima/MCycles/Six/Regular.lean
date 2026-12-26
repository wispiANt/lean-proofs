module

public import MCycles.Six.Bound6
public import Mathlib.Data.Fintype.EquivFin

@[expose] public section

/-!
# Double regularity in terms of the sign matrix
-/

namespace SixGap
open Finset Matrix
open scoped Classical

variable {V : Type*} [Fintype V]

set_option linter.unusedSectionVars false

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

theorem out_set_sum {A : Matrix V V ℚ} (h : IsSkew A) (r : ∀ i, rs A i = 0) (v y : V) :
    ∑ w, (1 - (if v = w then 1 else 0) + A v w) * A y w = -A y v + mM A v y := by
  have r' : ∑ w, A y w = 0 := r y
  simp only [add_mul, sub_mul, one_mul, sum_add_distrib, sum_sub_distrib, r', ite_mul, zero_mul,
    sum_ite_eq, mem_univ, ite_true, h.M_eq]
  ring

theorem in_set_sum {A : Matrix V V ℚ} (h : IsSkew A) (r : ∀ i, rs A i = 0) (v y : V) :
    ∑ w, (1 - (if v = w then 1 else 0) - A v w) * A y w = -A y v - mM A v y := by
  have r' : ∑ w, A y w = 0 := r y
  simp only [sub_mul, one_mul, sum_sub_distrib, r', ite_mul, zero_mul,
    sum_ite_eq, mem_univ, ite_true, h.M_eq]
  ring

theorem indicator_out (T : Tournament V) (v w : V) (r : ℚ) : 2 * (if T.arc v w then r else 0) =
    (1 - (if v = w then 1 else 0) + sgn T v w) * r := by
  have := arc_ind T v w
  simp only [bOf] at this
  have e : (if T.arc v w then r else 0) = (if T.arc v w then 1 else 0) * r := by split_ifs <;> ring
  rw [e, ← this]; ring

theorem indicator_in (T : Tournament V) (v w : V) (r : ℚ) : 2 * (if T.arc w v then r else 0) =
    (1 - (if v = w then 1 else 0) - sgn T v w) * r := by
  rw [indicator_out, (sgn_isSkew T).skew v w]; simp only [eq_comm (a := w)]; ring

/-- A tournament is doubly regular exactly when the rows of its sign matrix have sum `0` and
constant inner product `-1`. -/
theorem doublyRegular_iff (T : Tournament V) : T.DoublyRegular ↔
    (∀ i, rs (sgn T) i = 0) ∧ ∀ i j, i ≠ j → mM (sgn T) i j = -1 := by
  have h := sgn_isSkew T
  unfold Tournament.DoublyRegular
  rw [regular_iff]
  refine and_congr_right fun r => ?_
  have o : ∀ v y, 2 * ∑ w, (if w ∈ {w | T.arc v w} then sgn T y w else 0) =
      -sgn T y v + mM (sgn T) v y := by
    intro v y
    rw [← out_set_sum h r, mul_sum]
    exact sum_congr rfl fun w _ => indicator_out T v w _
  have i : ∀ v y, 2 * ∑ w, (if w ∈ {w | T.arc w v} then sgn T y w else 0) =
      -sgn T y v - mM (sgn T) v y := by
    intro v y
    rw [← in_set_sum h r, mul_sum]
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

/-- Double regularity is the vanishing of `σ` and of the deviation of `M`. -/
theorem doublyRegular_iff_dev (T : Tournament V) :
    T.DoublyRegular ↔ sg (sgn T) = 0 ∧ dev (sgn T) = 0 := by
  have h := sgn_isSkew T
  rw [doublyRegular_iff]
  constructor
  · rintro ⟨r, d⟩
    refine ⟨by simp [sg, r], ?_⟩
    have e : ∀ a b, (mM (sgn T) a b + 1 - if a = b then ord V else 0) ^ 2 = 0 := by
      intro a b
      by_cases g : a = b
      · subst g; simp [h.M_diag]
      · simp [g, d a b g]
    simp only [dev, e, sum_const_zero]
  · rintro ⟨r, d⟩
    constructor
    · intro i
      have := (sum_eq_zero_iff_of_nonneg fun i _ => sq_nonneg (rs (sgn T) i)).mp r i (mem_univ i)
      simpa using this
    · intro a b g
      have x := (sum_eq_zero_iff_of_nonneg fun a _ => sum_nonneg fun b _ =>
        sq_nonneg (mM (sgn T) a b + 1 - if a = b then ord V else 0)).mp d a (mem_univ a)
      have y := (sum_eq_zero_iff_of_nonneg fun b _ =>
        sq_nonneg (mM (sgn T) a b + 1 - if a = b then ord V else 0)).mp x b (mem_univ b)
      have z : mM (sgn T) a b + 1 = 0 := by simpa [g] using y
      linarith

/-- The number of 6-cycles of a doubly regular tournament. -/
theorem dr_six (T : Tournament V) (hT : T.DoublyRegular) : 384 * (T.cycleCount 6 : ℚ) =
    (ord V + 1) * ord V * (ord V - 1) * (ord V - 3) * (ord V ^ 2 - 6 * ord V + 3) := by
  have h := sgn_isSkew T
  obtain ⟨r, d⟩ := (doublyRegular_iff T).mp hT
  obtain ⟨s0, d0⟩ := (doublyRegular_iff_dev T).mp hT
  have t0 : ∀ i, rt (sgn T) i = 0 := fun i => by simp [rt, r]
  have q0 : quart (sgn T) = 0 := by simp [quart, r]
  have m0 : mix (sgn T) = 0 := by simp [mix, r]
  have u0 : tau (sgn T) = 0 := by simp [tau, t0]
  have e4 := h.S4_dev
  have n : ∀ a b, mN (sgn T) a b = ord V * sgn T a b := by
    intro a b
    have e : ∀ c, mM (sgn T) c b = -1 + if c = b then ord V else 0 := by
      intro c
      by_cases g : c = b
      · subst g; simp only [h.M_diag, ite_true]; ring
      · simp [g, d c b g]
    have r' : ∑ c, sgn T a c = 0 := r a
    rw [mN, Matrix.mul_apply]
    simp only [e, mul_add, mul_ite, mul_zero, sum_add_distrib, sum_ite_eq', mem_univ, ite_true,
      mul_neg, mul_one, sum_neg_distrib, r']; ring
  have e6 : S6 (sgn T) = ord V ^ 2 * (ord V * (ord V - 1)) := by
    simp only [S6, n, mul_pow, ← mul_sum, h.D_AA]
  rw [s0, d0] at e4
  have g := six_gap T
  rw [s0, q0, m0, u0, e4, e6] at g
  linear_combination -g

/-- A doubly regular tournament with at least two vertices has order `3` modulo `4`. -/
theorem dr_order (T : Tournament V) (hT : T.DoublyRegular) (n2 : 2 ≤ Fintype.card V) :
    Fintype.card V % 4 = 3 := by
  have h := sgn_isSkew T
  obtain ⟨r, d⟩ := (doublyRegular_iff T).mp hT
  obtain ⟨a, b, ne⟩ := Fintype.exists_pair_of_one_lt_card (α := V) (by omega)
  -- count the common out-neighbours of two vertices
  have e : ∀ k, (1 + sgn T a k) * (1 + sgn T b k) =
      4 * (if T.arc a k ∧ T.arc b k then 1 else 0)
      + (if a = k then 1 + sgn T b a else 0) + (if b = k then 1 + sgn T a b else 0) := by
    intro k
    have x := arc_ind T a k
    have y := arc_ind T b k
    simp only [bOf] at x y
    have xy : (if T.arc a k ∧ T.arc b k then (1 : ℚ) else 0) =
        (if T.arc a k then 1 else 0) * (if T.arc b k then 1 else 0) := by
      split_ifs <;> first | (exfalso; tauto) | norm_num
    rw [xy, ← x, ← y]
    by_cases g1 : a = k
    · subst g1; simp [h.diag, ne.symm]
    · by_cases g2 : b = k
      · subst g2; simp [h.diag, ne]
      · simp only [ite_eq_right g1, ite_eq_right g2]; ring
  have l : ∑ k, (1 + sgn T a k) * (1 + sgn T b k) = ord V - 1 := by
    have e1 : ∀ k, (1 + sgn T a k) * (1 + sgn T b k) =
        1 + sgn T a k + sgn T b k + sgn T a k * sgn T b k := fun k => by ring
    have ra : ∑ k, sgn T a k = 0 := r a
    have rb : ∑ k, sgn T b k = 0 := r b
    simp only [e1, sum_add_distrib, IsSkew.sum_one, ra, rb, ← h.M_eq, d a b ne]; ring
  simp only [e, sum_add_distrib, sum_ite_eq, mem_univ, ite_true, ← mul_sum, h.skew a b,
    ord] at l
  have cn : (({w | T.arc a w ∧ T.arc b w}.ncard : ℕ) : ℚ) =
      ∑ w, if T.arc a w ∧ T.arc b w then 1 else 0 := by convert ncard_sum _
  have l' : (Fintype.card V : ℚ) = ((4 * {w | T.arc a w ∧ T.arc b w}.ncard + 3 : ℕ) : ℚ) := by
    push_cast; rw [cn]; linarith
  have := Nat.cast_injective l'
  omega

end SixGap
