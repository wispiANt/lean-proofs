module

public import Mathlib.Algebra.Module.Torsion.Field
public import Mathlib.LinearAlgebra.Matrix.Permanent
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith

@[expose] public section


/-! Wu and Yang, arXiv:2612.29378v1 §5, unweighted case.
Work in an arbitrary real algebra with square-zero column labels. -/
namespace TreeSwitchZero
open Finset

variable {I V R : Type} [Fintype I] [DecidableEq I] [Fintype V]
  [CommRing R] [Algebra ℝ R]

noncomputable def form (A : Matrix I V ℝ) (x : V → R) (i : I) :=
  ∑ j, algebraMap ℝ R (A i j) * x j

/-- Average over row permutations. Noninjective assignments vanish before averaging. -/
theorem minor_of_product (A : Matrix I V ℝ) (x : V → R) (hx : ∀ j, x j ^ 2 = 0)
    (hp : ∏ i, form A x i ≠ 0) :
    ∃ e : I ↪ V, (A.submatrix id e).permanent ≠ 0 := by
  classical
  by_contra! h
  let F := fun (σ : Equiv.Perm I) (f : I → V) =>
    ∏ i, algebraMap ℝ R (A (σ i) (f i)) * x (f i)
  have hz (f : I → V) : ∑ σ, F σ f = 0 := by
    unfold F
    simp only [prod_mul_distrib, ← sum_mul, ← map_prod, ← map_sum]
    by_cases hf : Function.Injective f
    · have hh : ∑ σ : Equiv.Perm I, ∏ i, A (σ i) (f i) = 0 := h ⟨f, hf⟩
      rw [hh, map_zero, zero_mul]
    · unfold Function.Injective at hf
      push Not at hf
      obtain ⟨i, j, hij, ne⟩ := hf
      rw [← mul_prod_erase _ (fun k => x (f k)) (mem_univ i),
        ← mul_prod_erase _ (fun k => x (f k)) (mem_erase.mpr ⟨Ne.symm ne, mem_univ j⟩),
        ← mul_assoc (x (f i)), hij, ← sq, hx, zero_mul, mul_zero]
  have eq (σ : Equiv.Perm I) : ∑ f, F σ f = ∏ i, form A x i := by
    unfold F
    rw [← Fintype.prod_sum (fun i v => algebraMap ℝ R (A (σ i) v) * x v)]
    exact Equiv.prod_comp σ (form A x)
  have z : ∑ σ, ∑ f, F σ f = 0 := by rw [sum_comm]; exact sum_eq_zero fun f _ => hz f
  simp only [eq, sum_const, card_univ, ← Nat.cast_smul_eq_nsmul ℝ] at z
  exact hp ((smul_eq_zero.mp z).resolve_left (by exact_mod_cast Fintype.card_ne_zero))

omit [Algebra ℝ R] in
private lemma shifted (a : I → R) (z : R) (h : ∏ i, a i = 0) :
    z ∣ ∏ i, (a i + z) := by
  have aux (s : Finset I) : z ∣ (∏ i ∈ s, (a i + z)) - ∏ i ∈ s, a i := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert i s hi ih =>
      rw [prod_insert hi, prod_insert hi, add_mul, add_comm, add_sub_assoc, ← mul_sub]
      exact dvd_add (dvd_mul_right _ _) (dvd_mul_of_dvd_right ih _)
  simpa [h] using aux univ

noncomputable def doubled (A : Matrix I V ℝ) :
    Matrix (I ⊕ I) ((V ⊕ V) ⊕ Bool) ℝ :=
  Matrix.of fun i j => match i, j with
  | .inl a, .inl (.inl b) => A a b
  | .inr a, .inl (.inr b) => A a b
  | .inr _, .inr true => -1
  | _, .inr _ => 1
  | _, _ => 0

open scoped Classical
noncomputable def cols (A : Matrix I V ℝ) (s : Finset I) : Finset V :=
  s.biUnion fun i => univ.filter fun j => A i j ≠ 0

omit [Fintype I] [DecidableEq I] in
lemma mem_cols (A : Matrix I V ℝ) (s : Finset I) (j : V) :
    j ∈ cols A s ↔ ∃ i ∈ s, A i j ≠ 0 := by simp [cols]

omit [Fintype I] [DecidableEq I] in
theorem doubled_support (A : Matrix I V ℝ)
    (h : ∀ s, 2 * s.card - 1 ≤ (cols A s).card) (s : Finset (I ⊕ I)) :
    2 * s.card ≤ (cols (doubled A) s).card := by
  rcases s.eq_empty_or_nonempty with rfl | ⟨i, hi⟩
  · simp
  have sub : ((cols A s.toLeft).disjSum (cols A s.toRight)).disjSum (univ : Finset Bool)
      ⊆ cols (doubled A) s := by
    rintro ((j|j)|j) hj
    · obtain ⟨a, ha, hn⟩ := (mem_cols _ _ _).mp (inl_mem_disjSum.mp (inl_mem_disjSum.mp hj))
      exact (mem_cols _ _ _).mpr ⟨.inl a, mem_toLeft.mp ha, hn⟩
    · obtain ⟨a, ha, hn⟩ := (mem_cols _ _ _).mp (inr_mem_disjSum.mp (inl_mem_disjSum.mp hj))
      exact (mem_cols _ _ _).mpr ⟨.inr a, mem_toRight.mp ha, hn⟩
    · refine (mem_cols _ _ _).mpr ⟨i, hi, ?_⟩
      cases i <;> cases j <;> simp [doubled]
  apply le_trans _ (card_le_card sub)
  rw [card_disjSum, card_disjSum, card_univ, Fintype.card_bool]
  have : s.toLeft.card + s.toRight.card = s.card := card_toLeft_add_card_toRight
  have hl := h s.toLeft
  have hr := h s.toRight
  omega

theorem descend (A : Matrix I V ℝ) (x : (V ⊕ V) ⊕ Bool → R)
    (hx : ∀ j, x j ^ 2 = 0) (hp : ∏ i, form (doubled A) x i ≠ 0) :
    ∃ e : I ↪ V, (A.submatrix id e).permanent ≠ 0 := by
  let u := x (.inr false)
  let v := x (.inr true)
  let l := fun j => x (.inl (.inl j))
  let r := fun j => x (.inl (.inr j))
  have hl (i : I) : form (doubled A) x (.inl i) = form A l i + (u + v) := by
    simp [form, doubled, Fintype.sum_sum_type, u, v, l, add_comm]
  have hr (i : I) : form (doubled A) x (.inr i) = form A r i + (u - v) := by
    simp [form, doubled, Fintype.sum_sum_type, u, v, r, sub_eq_add_neg, add_comm]
  by_contra bad
  have zero (y : V → R) (hy : ∀ j, y j ^ 2 = 0) : ∏ i, form A y i = 0 :=
    by_contra fun hn => bad (minor_of_product A y hy hn)
  obtain ⟨a, ha⟩ := shifted _ (u + v) (zero l fun _ => hx _)
  obtain ⟨b, hb⟩ := shifted _ (u - v) (zero r fun _ => hx _)
  apply hp
  rw [Fintype.prod_sum_type]
  simp only [hl, hr, ha, hb]
  rw [mul_mul_mul_comm, ← sq_sub_sq, show u^2 = 0 from hx _, show v^2 = 0 from hx _,
    sub_self, zero_mul]

end TreeSwitchZero
