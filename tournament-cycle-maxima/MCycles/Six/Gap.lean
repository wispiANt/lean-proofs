module

public import MCycles.Six.Upper

@[expose] public section


/-!
# A finite approximation to Savchenko (14) at length six

We combine the six-cycle identity and universal upper bound with the
matrix characterization of near double regularity from the five-cycle proof.
The estimate applies to every nearly doubly regular comparator.
-/
namespace SixGap
open Finset Matrix
open scoped Classical

namespace Tournament
variable {V : Type*}

/-- `T` is near regular (arXiv:2403.19555, p. 3): the order `n` is even, half of the in-degrees are
`n / 2` and the others are `n / 2 - 1`. -/
def NearRegular (T : Tournament V) : Prop :=
  Even (Nat.card V) ∧
  2 * {v | 2 * {w | T.arc w v}.ncard = Nat.card V}.ncard = Nat.card V ∧
  ∀ v, 2 * {w | T.arc w v}.ncard = Nat.card V ∨ 2 * {w | T.arc w v}.ncard + 2 = Nat.card V

/-- `T` is nearly doubly regular (arXiv:2403.19555, p. 4, and arXiv:2403.07629, p. 3): `T` is
regular, and for every vertex `v` the subtournaments on the out-set and on the in-set of `v` are
near regular. For a finite nonempty tournament this forces the order to be `1` modulo `4`. -/
def NearlyDoublyRegular (T : Tournament V) : Prop :=
  T.Regular ∧
    ∀ v, (T.induce {w | T.arc v w}).NearRegular ∧ (T.induce {w | T.arc w v}).NearRegular

end Tournament

variable {V : Type*} [Fintype V]

set_option linter.unusedSectionVars false

-- Adapted from FiveCycles/NearlyDoublyRegular.lean.
/-- Near regularity in terms of the sign matrix. -/
theorem nearRegular_iff_rs (T : Tournament V) :
    T.NearRegular ↔ ∀ v, rs (sgn T) v ^ 2 = 1 := by
  have tot : ∀ v, {w | T.arc v w}.ncard + {w | T.arc w v}.ncard + 1 = Fintype.card V := by
    intro v
    have e : ((({w | T.arc v w}.ncard + {w | T.arc w v}.ncard + 1 : ℕ)) : ℚ) =
        (Fintype.card V : ℕ) := by
      push_cast
      simp only [ncard_sum, ← sum_add_distrib]
      have : ∀ w, (if T.arc v w then (1 : ℚ) else 0) + (if T.arc w v then 1 else 0) =
          1 - if v = w then 1 else 0 := by
        intro w; have := T.irrefl v
        by_cases h : v = w
        · subst h; simp [this]
        · have := T.oneArc v w h
          split_ifs <;> first | (exfalso; tauto) | norm_num
      simp [this, sum_sub_distrib]
    exact_mod_cast e
  have key : ∀ v, rs (sgn T) v ^ 2 = 1 ↔ (2 * {w | T.arc w v}.ncard = Fintype.card V ∨
      2 * {w | T.arc w v}.ncard + 2 = Fintype.card V) := by
    intro v
    have t := tot v
    rw [sum_sgn]
    generalize {w | T.arc v w}.ncard = a at t ⊢
    generalize {w | T.arc w v}.ncard = b at t ⊢
    have : ((a : ℚ) - b) ^ 2 = 1 ↔ a = b + 1 ∨ b = a + 1 := by
      constructor
      · intro x
        rcases mul_eq_zero.mp (show ((a : ℚ) - b - 1) * (a - b + 1) = 0 by linear_combination x)
          with y | y
        · left; have : (a : ℚ) = b + 1 := by linarith
          exact_mod_cast this
        · right; have : (b : ℚ) = a + 1 := by linarith
          exact_mod_cast this
      · rintro (rfl | rfl) <;> push_cast <;> ring
    rw [this]; omega
  rw [Tournament.NearRegular, Nat.card_eq_fintype_card]
  constructor
  · rintro ⟨-, -, h⟩ v; exact (key v).mpr (h v)
  · intro h
    have h' := fun v => (key v).mp (h v)
    refine ⟨?_, ?_, h'⟩
    · rcases isEmpty_or_nonempty V with e | ⟨⟨v⟩⟩
      · simp
      · have := h' v; rw [Nat.even_iff]; omega
    · have s := (sgn_isSkew T).sum_s
      obtain ⟨p, hp⟩ : ∃ p : V → Prop, ∀ v, 2 * {w | T.arc w v}.ncard = Fintype.card V ↔ p v :=
        ⟨_, fun _ => Iff.rfl⟩
      have e : ∀ v, rs (sgn T) v = 1 - 2 * if p v then 1 else 0 := by
        intro v
        have t : (({w | T.arc v w}.ncard + {w | T.arc w v}.ncard + 1 : ℕ) : ℚ) =
          (Fintype.card V : ℕ) := by exact_mod_cast tot v
        push_cast at t
        rw [sum_sgn]
        split_ifs with c
        · have : (2 * {w | T.arc w v}.ncard : ℚ) = Fintype.card V := by exact_mod_cast (hp v).mpr c
          linarith
        · have : (2 * {w | T.arc w v}.ncard + 2 : ℚ) = Fintype.card V := by
            exact_mod_cast (h' v).resolve_left fun x => c ((hp v).mp x)
          linarith
      simp only [e, sum_sub_distrib, ← mul_sum] at s
      simp only [sum_const, card_univ, nsmul_eq_mul, mul_one] at s
      simp only [hp]
      have : (2 * {v | p v}.ncard : ℚ) = Fintype.card V := by rw [ncard_sum]; linarith
      exact_mod_cast this

theorem rs_induce (T : Tournament V) (S : Set V) (y : S) :
    rs (sgn (T.induce S)) y = ∑ w, if w ∈ S then sgn T y w else 0 := by
  rw [← sum_filter, sum_subtype (univ.filter (· ∈ S)) (p := (· ∈ S)) (by simp)]
  rfl

theorem out_sum (T : Tournament V) (hT : T.Regular) (v y : V) :
    2 * ∑ w, (if w ∈ {w | T.arc v w} then sgn T y w else 0) = -sgn T y v + mM (sgn T) v y := by
  rw [← out_set_sum (sgn_isSkew T) ((regular_iff T).mp hT), mul_sum]
  exact sum_congr rfl fun w _ => indicator_out T v w _

theorem in_sum (T : Tournament V) (hT : T.Regular) (v y : V) :
    2 * ∑ w, (if w ∈ {w | T.arc w v} then sgn T y w else 0) = -sgn T y v - mM (sgn T) v y := by
  rw [← in_set_sum (sgn_isSkew T) ((regular_iff T).mp hT), mul_sum]
  exact sum_congr rfl fun w _ => indicator_in T v w _

/-- **Matrix form of nearly doubly regular tournaments.** -/
theorem nearlyDoublyRegular_iff (T : Tournament V) :
    T.NearlyDoublyRegular ↔ T.Regular ∧ ∀ i j, i ≠ j → (mM (sgn T) i j + 1) ^ 2 = 4 := by
  refine and_congr_right fun hT => ?_
  have h := sgn_isSkew T
  simp only [nearRegular_iff_rs, rs_induce, Subtype.forall]
  constructor
  · intro H
    have arcs : ∀ v y, T.arc v y → (mM (sgn T) v y + 1) ^ 2 = 4 := by
      intro v y a
      have e := out_sum T hT v y
      rw [h.skew v y, sgn_of_arc T a] at e
      have := (H v).1 y a
      linear_combination 4 * this - (2 * ∑ w, (if w ∈ {w | T.arc v w} then sgn T y w else 0)
        + mM (sgn T) v y + 1) * e
    intro v y ne
    by_cases a : T.arc v y
    · exact arcs v y a
    · rw [← h.M_symm]; exact arcs y v ((T.oneArc y v ne.symm).mpr a)
  · intro H v
    refine ⟨fun y a => ?_, fun y a => ?_⟩
    · have a' : T.arc v y := a
      have ne : v ≠ y := by rintro rfl; exact T.irrefl _ a'
      have e := out_sum T hT v y
      rw [h.skew v y, sgn_of_arc T a'] at e
      linear_combination (1 / 4) * H v y ne + (1 / 4) *
        (2 * ∑ w, (if w ∈ {w | T.arc v w} then sgn T y w else 0) + mM (sgn T) v y + 1) * e
    · have a' : T.arc y v := a
      have ne : v ≠ y := by rintro rfl; exact T.irrefl _ a'
      have e := in_sum T hT v y
      rw [sgn_of_arc T a'] at e
      linear_combination (1 / 4) * H v y ne + (1 / 4) *
        (2 * ∑ w, (if w ∈ {w | T.arc w v} then sgn T y w else 0) - mM (sgn T) v y - 1) * e

/-- Only ordered triples of distinct vertices can contribute, each at most eight. -/
private theorem cube_bound (E : Matrix V V ℚ)
    (diag0 : ∀ i, E i i = 0) (off : ∀ i j, i ≠ j → E i j ^ 2 = 4) :
    (E ^ 3).trace ≤ 8 * ord V * (ord V - 1) * (ord V - 2) := by
  have term : ∀ i j, i ≠ j → ∀ k, E i k * E k j * E j i ≤
      8 - (if i = k then 8 else 0) - (if j = k then 8 else 0) := by
    intro i j hij k
    by_cases a : i = k
    · subst k; simp [diag0, hij.symm]
    by_cases b : j = k
    · subst k; simp [diag0, hij]
    simp only [ite_eq_right a, ite_eq_right b, sub_zero]
    have t : (E i k * E k j * E j i) ^ 2 = 64 := by
      rw [mul_pow, mul_pow, off i k a, off k j (Ne.symm b), off j i hij.symm]
      norm_num
    nlinarith [sq_nonneg (E i k * E k j * E j i - 8)]
  have pair : ∀ i j, (E * E) i j * E j i ≤
      8 * (ord V - 2) - if i = j then 8 * (ord V - 2) else 0 := by
    intro i j
    by_cases a : i = j
    · subst j; simp [diag0]
    have u := sum_le_sum fun k (_ : k ∈ univ) => term i j a k
    simp only [sum_sub_distrib, sum_ite_eq, mem_univ, ite_true, IsSkew.sum_c] at u
    rw [Matrix.mul_apply, sum_mul]
    simp only [ite_eq_right a]
    linarith
  have t := sum_le_sum fun i (_ : i ∈ univ) =>
      sum_le_sum fun j (_ : j ∈ univ) => pair i j
  simp only [sum_sub_distrib, sum_ite_eq, mem_univ, ite_true, IsSkew.sum_c] at t
  rw [pow_succ, pow_two]
  unfold Matrix.trace
  simp only [Matrix.diag, Matrix.mul_apply]
  simp only [Matrix.mul_apply] at t
  linarith

/-- Centering the cubic Gram trace removes all terms involving the all-ones matrix. -/
private theorem center_cube (M E J : Matrix V V ℚ) (n : ℚ)
    (he : E = M + J - n • (1 : Matrix V V ℚ))
    (jm : J * M = 0) (ej : E * J = 0)
    (tm : M.trace = n * (n - 1)) (te : E.trace = 0) :
    (M ^ 3).trace = (E ^ 3).trace + 3 * n * (M ^ 2).trace - 2 * n ^ 3 * (n - 1) := by
  have em : E * M = M ^ 2 - n • M := by
    rw [he, Matrix.sub_mul, Matrix.add_mul, jm, add_zero, Matrix.smul_mul, one_mul, pow_two]
  have ee : E ^ 2 = M ^ 2 - n • M - n • E := by
    calc
      E ^ 2 = E * (M + J - n • (1 : Matrix V V ℚ)) := by rw [← he, pow_two]
      _ = _ := by rw [Matrix.mul_sub, Matrix.mul_add, ej, add_zero, Matrix.mul_smul, mul_one, em]
  have ec : E ^ 3 = M ^ 3 - n • (M ^ 2) - n • (M ^ 2 - n • M) - n • (E ^ 2) := by
    have em2 : E * M ^ 2 = M ^ 3 - n • (M ^ 2) := by
      rw [pow_succ M 2, pow_two, ← Matrix.mul_assoc, em, Matrix.sub_mul, Matrix.smul_mul, pow_two]
    calc
      E ^ 3 = E * (M ^ 2 - n • M - n • E) := by rw [← ee, pow_succ']
      _ = _ := by rw [Matrix.mul_sub, Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_smul,
                        em2, em, ← pow_two E]
  rw [ec, ee]
  simp only [Matrix.trace_sub, Matrix.trace_smul, smul_eq_mul, tm, te]
  ring

/-- The deficit of an NDR tournament from the universal polynomial upper bound. -/
private theorem ndr_deficit (S : Tournament V) (hS : S.NearlyDoublyRegular) :
    (ord V + 1) * ord V * (ord V - 1) * (ord V - 3) * (ord V ^ 2 - 6 * ord V + 3)
      - 384 * (S.cycleCount 6 : ℚ) ≤ 20 * ord V * (ord V - 1) * (ord V - 5) := by
  obtain ⟨reg, off⟩ := (nearlyDoublyRegular_iff S).mp hS
  have h := sgn_isSkew S
  have r := (regular_iff S).mp reg
  have t0 : ∀ i, rt (sgn S) i = 0 := fun i => by simp [rt, r]
  have s0 : sg (sgn S) = 0 := by simp [sg, r]
  have q0 : quart (sgn S) = 0 := by simp [quart, r]
  have m0 : mix (sgn S) = 0 := by simp [mix, r]
  have u0 : tau (sgn S) = 0 := by simp [tau, t0]
  let J : Matrix V V ℚ := fun _ _ => 1
  have ones (i j : V) : J i j = 1 := rfl
  let E := mM (sgn S) + J - ord V • (1 : Matrix V V ℚ)
  have entry (i j : V) : E i j = mM (sgn S) i j + 1 - if i = j then ord V else 0 := by
    simp [E, ones, Matrix.one_apply, mul_ite]
  have diag0 (i : V) : E i i = 0 := by simp [entry, h.M_diag]
  have esq (i j : V) (ne : i ≠ j) : E i j ^ 2 = 4 := by
    simpa [entry, ne] using off i j ne
  have d0 : dev (sgn S) = 4 * ord V * (ord V - 1) := by
    have point (i j : V) : E i j ^ 2 = 4 - if i = j then 4 else 0 := by
      by_cases ne : i = j
      · subst j; simp [diag0]
      · simp [ne, esq i j ne]
    simp only [dev, ← entry, point, sum_sub_distrib, sum_ite_eq, mem_univ, ite_true, IsSkew.sum_c]
    ring
  have jm : J * mM (sgn S) = 0 := by
    ext i j
    simp only [Matrix.mul_apply, ones, one_mul, Matrix.zero_apply]
    simp_rw [h.M_symm j]
    rw [h.M_row, t0, neg_zero]
  have ej : E * J = 0 := by
    ext i j
    simp only [Matrix.mul_apply, ones, mul_one, Matrix.zero_apply, entry, sum_sub_distrib,
      sum_add_distrib, sum_ite_eq, mem_univ, ite_true, IsSkew.sum_c, h.M_row, t0]
    ring
  have tm : (mM (sgn S)).trace = ord V * (ord V - 1) := by
    simp only [Matrix.trace, Matrix.diag, h.M_diag, IsSkew.sum_c]
  have te : E.trace = 0 := by simp [Matrix.trace, Matrix.diag, diag0]
  have e4 := h.S4_dev
  rw [s0, d0] at e4
  have e6 := center_cube (mM (sgn S)) E J (ord V) rfl jm ej tm te
  rw [trace_three h, trace_two h, e4] at e6
  rw [six_gap, s0, q0, m0, u0, e6, e4]
  linarith only [cube_bound E diag0 esq]

/-- Any tournament of order at least nine has at most the stated cubic error
more six-cycles than any NDR on the same vertex set. -/
theorem six_cycles_ndr_gap (T S : Tournament V) (hS : S.NearlyDoublyRegular)
    (n : ℤ) (hn : n = Fintype.card V) (h9 : 9 ≤ n) :
    384 * ((T.cycleCount 6 : ℤ) - (S.cycleCount 6 : ℤ)) ≤ 20 * n * (n - 1) * (n - 5) := by
  have a := six_cycles_upper T n hn (by omega)
  have b := ndr_deficit S hS
  subst n
  unfold ord at b
  have c : ((Fintype.card V : ℤ) + 1) * Fintype.card V * (Fintype.card V - 1 : ℤ) *
      (Fintype.card V - 3 : ℤ) * ((Fintype.card V : ℤ) ^ 2 - 6 * Fintype.card V + 3)
      - 384 * (S.cycleCount 6 : ℤ) ≤ 20 * (Fintype.card V : ℤ) *
        (Fintype.card V - 1 : ℤ) * (Fintype.card V - 5 : ℤ) := by
    exact_mod_cast b
  linarith only [a, c]

end SixGap
