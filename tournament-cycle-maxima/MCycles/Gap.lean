module

public import MCycles.Basic
public import Mathlib.Analysis.Matrix.Spectrum

@[expose] public section

/-!
# The gap

A regular tournament that is not doubly regular has `e ^ 2 ≥ n`. The eigenvector of a positive
eigenvalue of `E` and its image under `A` live on the nonzero rows of `E`.
-/

namespace SavchenkoEight
open Finset Matrix

variable {V : Type*} [Fintype V] [DecidableEq V] {A : Matrix V V ℝ}

open scoped Classical in
theorem gap (h : IsSgn A) (r : ∀ i, rs A i = 0) (he : ee A ≠ 0) : oo V ≤ ee A ^ 2 := by
  have H : (dE A).IsHermitian := by
    ext i j; simp only [Matrix.conjTranspose_apply, star_trivial, h.dE_symm]
  have E0 : dE A ≠ 0 := by
    intro z; apply he; simp [ee, z]
  -- a positive eigenvalue
  obtain ⟨k, hk⟩ : ∃ k, 0 < H.eigenvalues k := by
    by_contra hc
    push Not at hc
    have t := H.trace_eq_sum_eigenvalues
    have t0 : (dE A).trace = 0 := by simp [Matrix.trace, Matrix.diag, h.dE_diag]
    rw [t0] at t
    have z := (sum_eq_zero_iff_of_nonpos (fun i _ => hc i)).mp (by simpa using t.symm)
    exact E0 (H.eigenvalues_eq_zero_iff.mp (funext fun i => z i (mem_univ i)))
  set ε := H.eigenvalues k with hε
  set v : V → ℝ := ⇑(H.eigenvectorBasis k) with hv
  have ev : dE A *ᵥ v = ε • v := H.mulVec_eigenvectorBasis k
  have v0 : v ≠ 0 := by
    intro z
    have := H.eigenvectorBasis.orthonormal.ne_zero k
    apply this; ext i; exact congrFun z i
  have A1 : A *ᵥ 1 = 0 := by
    ext i; simpa [Matrix.mulVec, dotProduct, rs] using r i
  -- `E = - A A - n + J`
  have form : ∀ u : V → ℝ, dE A *ᵥ u = -(A *ᵥ (A *ᵥ u)) - oo V • u + fun _ => ∑ i, u i := by
    intro u
    ext i
    have e : ∀ j, dE A i j * u j = -((A * A) i j * u j) - (if i = j then oo V * u j else 0) + u j :=
      fun j => by simp only [dE, mM, Matrix.neg_apply]; split_ifs <;> ring
    simp only [Matrix.mulVec, dotProduct, e, sum_add_distrib, sum_sub_distrib, sum_neg_distrib,
      sum_ite_eq, mem_univ, if_true, Pi.add_apply, Pi.sub_apply, Pi.neg_apply, Pi.smul_apply,
      smul_eq_mul, Matrix.mul_apply, sum_mul, mul_sum]
    congr 3
    rw [sum_comm]; exact sum_congr rfl fun j _ => sum_congr rfl fun k _ => by ring
  have sumA : ∀ u : V → ℝ, ∑ i, (A *ᵥ u) i = 0 := by
    intro u
    simp only [Matrix.mulVec, dotProduct]
    rw [sum_comm]
    simp only [← sum_mul, h.col, r, neg_zero, zero_mul, sum_const_zero]
  -- the entries of `v` sum to zero
  have sv : ∑ i, v i = 0 := by
    have a := congrArg (fun u : V → ℝ => ∑ i, u i) ev
    simp only [form, Pi.add_apply, Pi.sub_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul,
      sum_add_distrib, sum_sub_distrib, sum_neg_distrib, sumA, ← mul_sum, sum_const, card_univ,
      nsmul_eq_mul] at a
    have b : ε * ∑ i, v i = 0 := by rw [← a]; simp only [oo]; ring
    exact (mul_eq_zero.mp b).resolve_left hk.ne'
  have AA : A *ᵥ (A *ᵥ v) = -(oo V + ε) • v := by
    have := form v
    rw [ev, sv] at this
    ext i
    have := congrFun this i
    simp only [Pi.add_apply, Pi.sub_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul, add_zero] at *
    linarith
  set w := A *ᵥ v with hw
  have ew : dE A *ᵥ w = ε • w := by
    rw [form, sumA, AA, Matrix.mulVec_smul, ← hw]
    ext i
    simp only [Pi.add_apply, Pi.sub_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul, add_zero]
    ring
  -- both live on the nonzero rows
  set U := univ.filter fun i => ∃ j, dE A i j ≠ 0 with hU
  have supp : ∀ u : V → ℝ, dE A *ᵥ u = ε • u → ∀ i, i ∉ U → u i = 0 := by
    intro u hu i hi
    have z : ∀ j, dE A i j = 0 := by
      by_contra hc; push Not at hc; exact hi (mem_filter.mpr ⟨mem_univ i, hc⟩)
    have := congrFun hu i
    simp only [Matrix.mulVec, dotProduct, z, zero_mul, sum_const_zero, Pi.smul_apply,
      smul_eq_mul] at this
    exact (mul_eq_zero.mp this.symm).resolve_left hk.ne'
  set s := ∑ i, v i ^ 2 with hs
  have s0 : 0 < s := by
    obtain ⟨i, hi⟩ := Function.ne_iff.mp v0
    exact sum_pos' (fun i _ => sq_nonneg _) ⟨i, mem_univ i, by
      have : v i ≠ 0 := hi
      positivity⟩
  -- `|A v| ^ 2 = (n + ε) |v| ^ 2`
  have nw : ∑ i, w i ^ 2 = (oo V + ε) * s := by
    have a : ∑ i, w i ^ 2 = -(v ⬝ᵥ (A *ᵥ w)) := by
      have b : ∑ i, w i ^ 2 = w ⬝ᵥ w := sum_congr rfl fun i _ => by ring
      rw [b, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, h.tr, Matrix.neg_mulVec,
        neg_dotProduct, dotProduct_comm]
    rw [a, AA, hs]
    simp only [dotProduct, Pi.smul_apply, smul_eq_mul, mul_sum, ← sum_neg_distrib]
    exact sum_congr rfl fun i _ => by ring
  have bound : ∑ i, w i ^ 2 ≤ (U.card : ℝ) ^ 2 * s := by
    have a : ∀ i, w i ^ 2 ≤ (U.card : ℝ) * s := by
      intro i
      have b : w i = ∑ j ∈ U, A i j * v j := by
        rw [hw]
        simp only [Matrix.mulVec, dotProduct]
        symm
        exact sum_subset (subset_univ U) fun j _ hj => by rw [supp v ev j hj, mul_zero]
      rw [b]
      refine (sum_mul_sq_le_sq_mul_sq U _ _).trans ?_
      have c : ∑ j ∈ U, A i j ^ 2 ≤ U.card := by
        refine (sum_le_sum fun j _ => ?_).trans (by simp : ∑ _j ∈ U, (1 : ℝ) ≤ U.card)
        have := h.abs_le1 i j
        rw [← sq_abs]; exact pow_le_one₀ (abs_nonneg _) this
      have d : ∑ j ∈ U, v j ^ 2 ≤ s :=
        sum_le_sum_of_subset_of_nonneg (subset_univ U) fun _ _ _ => sq_nonneg _
      exact mul_le_mul c d (sum_nonneg fun _ _ => sq_nonneg _) (Nat.cast_nonneg _)
    have b : ∑ i, w i ^ 2 = ∑ i ∈ U, w i ^ 2 := by
      symm
      exact sum_subset (subset_univ U) fun j _ hj => by rw [supp w ew j hj]; norm_num
    rw [b]
    refine (sum_le_sum fun i _ => a i).trans (le_of_eq ?_)
    simp only [sum_const, nsmul_eq_mul]; ring
  have u2 : oo V ≤ (U.card : ℝ) ^ 2 := by
    rw [nw] at bound
    have := le_of_mul_le_mul_right bound s0
    linarith
  have ue : (U.card : ℝ) ≤ ee A := by
    have a : ∀ i ∈ U, (1 : ℝ) ≤ ∑ j, dE A i j ^ 2 := by
      intro i hi
      obtain ⟨j, hj⟩ := (mem_filter.mp hi).2
      have b := single_le_sum (f := fun j => dE A i j ^ 2) (fun j _ => sq_nonneg _) (mem_univ j)
      refine le_trans ?_ b
      obtain ⟨z, hz⟩ := h.dE_int i j
      have : z ≠ 0 := by rintro rfl; exact hj (by simpa using hz)
      have c : (1 : ℤ) ≤ z ^ 2 := by have := sq_pos_of_ne_zero this; omega
      simp only [hz]; exact_mod_cast c
    calc (U.card : ℝ) = ∑ _i ∈ U, (1 : ℝ) := by simp
      _ ≤ ∑ i ∈ U, ∑ j, dE A i j ^ 2 := sum_le_sum a
      _ ≤ ee A := sum_le_sum_of_subset_of_nonneg (subset_univ U)
          fun _ _ _ => sum_nonneg fun _ _ => sq_nonneg _
  exact u2.trans (pow_le_pow_left₀ (Nat.cast_nonneg _) ue 2)

end SavchenkoEight
