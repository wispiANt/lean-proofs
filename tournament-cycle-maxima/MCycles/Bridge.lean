module

public import MCycles.CycleWalks
public import MCycles.Walk

@[expose] public section

/-!
# From tournaments to sign matrices

Adapted from our eight-cycle proof, over the reals and without the assumption of regularity.
-/

namespace SavchenkoEight
open Finset Matrix
open scoped Classical

variable {V : Type*} [Fintype V]

set_option linter.unusedSectionVars false

/-- The sign matrix of a tournament. -/
noncomputable def sgn (T : Tournament V) : Matrix V V ℝ := fun i j =>
  if T.arc i j then 1 else if T.arc j i then -1 else 0

theorem ncard_sum (p : V → Prop) : (({w | p w}.ncard : ℕ) : ℝ) = ∑ w, if p w then 1 else 0 := by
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
    rs (sgn T) i = ({w | T.arc i w}.ncard : ℝ) - {w | T.arc w i}.ncard := by
  simp only [rs, ncard_sum, sgn_eq, sum_sub_distrib]

theorem sgn_isSgn (T : Tournament V) : IsSgn (sgn T) := by
  refine ⟨fun i => by simp [sgn_eq], fun i j => by simp only [sgn_eq]; ring, fun i j h => ?_⟩
  have := T.oneArc i j h
  simp only [sgn]; split_ifs <;> first | (exfalso; tauto) | norm_num

theorem regular_iff (T : Tournament V) : T.Regular ↔ ∀ i, rs (sgn T) i = 0 := by
  refine forall_congr' fun i => ?_
  rw [sum_sgn, sub_eq_zero, Nat.cast_inj]

/-- Off the diagonal `1 + A` is twice the adjacency matrix. -/
theorem one_add_sgn (T : Tournament V) {i j : V} (e : i ≠ j) :
    1 + sgn T i j = 2 * if T.arc i j then 1 else 0 := by
  have := T.oneArc i j e
  simp only [sgn]; split_ifs <;> first | (exfalso; tauto) | norm_num

theorem count_walks (T : Tournament V) (k : ℕ) (hk : 1 ≤ k) :
    2 ^ (k + 1) * ((k + 1) * (T.cycleCount (k + 1) : ℝ)) =
      ∑ x : Fin (k + 1) → V, if Function.Injective x then wk (sgn T) x else 0 := by
  have h := cycleCount_mul T k hk
  have h' : (((k + 1) * T.cycleCount (k + 1) : ℕ) : ℝ) = Nat.card (ClosedSeq T k) := by
    exact_mod_cast h
  push_cast at h'
  rw [h', ClosedSeq, Nat.card_eq_fintype_card, Fintype.card_subtype, ← Finset.sum_boole, mul_sum]
  refine sum_congr rfl fun x _ => ?_
  by_cases h1 : Function.Injective x
  · have ne : ∀ i : Fin (k + 1), x i ≠ x (i + 1) := fun i e => by
      have := h1 e
      have h2 : (1 : Fin (k + 1)) = 0 := by
        have := congrArg (fun y => y - i) this
        simpa using this.symm
      obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
      simp at h2
    simp only [wk, one_add_sgn T (ne _), prod_mul_distrib, prod_const, card_univ, Fintype.card_fin,
      Finset.prod_ite_zero, mem_univ, true_implies]
    simp [h1]
  · simp [h1]

/-! ### Double regularity -/

theorem induce_regular (T : Tournament V) (S : Set V) : (T.induce S).Regular ↔
    ∀ y ∈ S, ∑ w, (if w ∈ S then sgn T y w else 0) = 0 := by
  have e : ∀ (p : V → Prop), {w : S | p w}.ncard = {w | w ∈ S ∧ p w}.ncard := by
    intro p
    rw [← Set.ncard_image_of_injective _ Subtype.val_injective]
    congr 1; ext w; simp [and_comm]
  have key : ∀ y, ∑ w, (if w ∈ S then sgn T y w else 0) =
      ({w | w ∈ S ∧ T.arc y w}.ncard : ℝ) - {w | w ∈ S ∧ T.arc w y}.ncard := by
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

theorem out_set_sum [DecidableEq V] {A : Matrix V V ℝ} (h : IsSgn A) (r : ∀ i, rs A i = 0) (v y : V) :
    ∑ w, (1 - (if v = w then 1 else 0) + A v w) * A y w = -A y v + mM A v y := by
  have r' : ∑ w, A y w = 0 := r y
  simp only [add_mul, sub_mul, one_mul, sum_add_distrib, sum_sub_distrib, r', ite_mul, zero_mul,
    sum_ite_eq, mem_univ, ite_true, h.M_eq]
  ring

theorem in_set_sum [DecidableEq V] {A : Matrix V V ℝ} (h : IsSgn A) (r : ∀ i, rs A i = 0) (v y : V) :
    ∑ w, (1 - (if v = w then 1 else 0) - A v w) * A y w = -A y v - mM A v y := by
  have r' : ∑ w, A y w = 0 := r y
  simp only [sub_mul, one_mul, sum_sub_distrib, r', ite_mul, zero_mul,
    sum_ite_eq, mem_univ, ite_true, h.M_eq]
  ring

theorem indicator_out [DecidableEq V] (T : Tournament V) (v w : V) (r : ℝ) : 2 * (if T.arc v w then r else 0) =
    (1 - (if v = w then 1 else 0) + sgn T v w) * r := by
  by_cases e : v = w
  · subst e; simp [T.irrefl v, (sgn_isSgn T).diag]
  · rw [ite_eq_right e, sub_zero, one_add_sgn T e]; split_ifs <;> ring

theorem indicator_in [DecidableEq V] (T : Tournament V) (v w : V) (r : ℝ) : 2 * (if T.arc w v then r else 0) =
    (1 - (if v = w then 1 else 0) - sgn T v w) * r := by
  rw [indicator_out, (sgn_isSgn T).skew v w]; simp only [eq_comm (a := w)]; ring

theorem sgn_of_arc (T : Tournament V) {v w : V} (h : T.arc v w) : sgn T v w = 1 := by simp [sgn, h]

/-- A regular tournament is doubly regular exactly when the rows of its sign matrix have
constant inner product `-1`. -/
theorem doublyRegular_iff [DecidableEq V] (T : Tournament V) :
    T.DoublyRegular ↔ (∀ i, rs (sgn T) i = 0) ∧ ∀ i j, i ≠ j → mM (sgn T) i j = -1 := by
  unfold Tournament.DoublyRegular
  rw [regular_iff]
  refine and_congr_right fun r => ?_
  have h := sgn_isSgn T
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

/-- Double regularity through the two defects. -/
theorem doublyRegular_defects [DecidableEq V] (T : Tournament V) :
    T.DoublyRegular ↔ sig (sgn T) = 0 ∧ ee (sgn T) = 0 := by
  have h := sgn_isSgn T
  rw [doublyRegular_iff]
  constructor
  · rintro ⟨r, m⟩
    refine ⟨by simp [sig, r], sum_eq_zero fun i _ => sum_eq_zero fun j _ => ?_⟩
    by_cases e : i = j
    · subst e; rw [h.dE_diag]; norm_num
    · have := h.M_off e
      rw [m i j e] at this
      have : dE (sgn T) i j = 0 := by linarith
      rw [this]; norm_num
  · rintro ⟨s, e⟩
    refine ⟨fun i => ?_, fun i j ne => ?_⟩
    · have := (sum_eq_zero_iff_of_nonneg (fun j _ => sq_nonneg _)).mp s i (mem_univ i)
      exact pow_eq_zero_iff (two_ne_zero) |>.mp this
    · have a := (sum_eq_zero_iff_of_nonneg (fun i _ => sum_nonneg fun j _ => sq_nonneg _)).mp e i
        (mem_univ i)
      have b := (sum_eq_zero_iff_of_nonneg (fun j _ => sq_nonneg _)).mp a j (mem_univ j)
      rw [h.M_off ne, pow_eq_zero_iff (two_ne_zero) |>.mp b, add_zero]

end SavchenkoEight
