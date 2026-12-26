module

public import MCycles.Scaled
public import Mathlib.Analysis.Matrix.Spectrum

@[expose] public section

/-!
# The spectrum of `P = - B ^ 2`

`P` is symmetric with eigenvalues in `[0, 1/2]`. One eigenvalue is at most `X`.
-/

namespace SavchenkoEight
open Finset Matrix

set_option linter.unusedSectionVars false

variable {n : ℕ}

noncomputable def pP (A : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ := -(bB A * bB A)

theorem bB_pow_even (A : Matrix (Fin n) (Fin n) ℝ) (j : ℕ) :
    bB A ^ (2 * j) = (-1 : ℝ) ^ j • pP A ^ j := by
  have : bB A ^ 2 = (-1 : ℝ) • pP A := by rw [pP, pow_two]; simp
  rw [pow_mul, this, smul_pow]

section
variable {A : Matrix (Fin n) (Fin n) ℝ} (hA : IsSgn A) (hn : 1 ≤ n)
include hA hn

theorem bB_odd (c : ℕ) (hc : Odd c) (v : Fin n) : (bB A ^ c) v v = 0 := by
  have h : (bB A ^ c)ᵀ = -(bB A ^ c) := by rw [transpose_pow, bB_tr hA hn, hc.neg_pow]
  have := congrFun (congrFun h v) v
  simp only [Matrix.transpose_apply, Matrix.neg_apply] at this
  linarith

theorem bB_even (j : ℕ) (v : Fin n) : (bB A ^ (2 * j)) v v = (-1) ^ j * (pP A ^ j) v v := by
  rw [bB_pow_even]; simp

theorem pP_apply (i j : Fin n) : pP A i j = mM A i j / (n : ℝ) ^ 2 := by
  simp only [pP, mM, Matrix.neg_apply, Matrix.mul_apply, bB, neg_div, sum_div]
  congr 1; exact sum_congr rfl fun k _ => by ring

theorem pP_diag (v : Fin n) : pP A v v = 1 / n - (1 / n) ^ 2 := by
  have n0 := npos hA hn
  rw [pP_apply hA hn, hA.M_diag, oo_fin]; field_simp

theorem pP_quad (u : Fin n → ℝ) : ∑ v, u v * (pP A *ᵥ u) v = ns (bB A *ᵥ u) := by
  have e : pP A *ᵥ u = -(bB A *ᵥ (bB A *ᵥ u)) := by
    rw [pP, Matrix.neg_mulVec, Matrix.mulVec_mulVec]
  rw [e]
  set w := bB A *ᵥ u with hw
  have : ∑ v, u v * (bB A *ᵥ w) v = -∑ v, w v * w v := by
    have h1 : ∑ v, u v * (bB A *ᵥ w) v = u ⬝ᵥ (bB A *ᵥ w) := rfl
    have h2 : ∑ v, w v * w v = w ⬝ᵥ w := rfl
    rw [h1, h2, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, bB_tr hA hn,
      Matrix.neg_mulVec, ← hw, neg_dotProduct]
  simp only [Pi.neg_apply, mul_neg, sum_neg_distrib, this, neg_neg, ns]
  exact sum_congr rfl fun v _ => by ring

theorem pP_herm : (pP A).IsHermitian := by
  ext i j
  simp only [Matrix.conjTranspose_apply, star_trivial, pP_apply hA hn, hA.M_symm j i]

/-- **Spectral data of `P`.** `u i v` is the square of the entry `v` of the eigenvector `i`. -/
theorem spec : ∃ (z : Fin n → ℝ) (u : Fin n → Fin n → ℝ) (o : Fin n),
    (∀ i, 0 ≤ z i ∧ z i ≤ 1 / 2) ∧ (∀ i v, 0 ≤ u i v) ∧ (∀ v, ∑ i, u i v = 1) ∧
    (∀ i, ∑ v, u i v = 1) ∧ (∀ j v, (pP A ^ j) v v = ∑ i, z i ^ j * u i v) ∧ z o ≤ xX A := by
  have n0 := npos hA hn
  have H := pP_herm hA hn
  set z := H.eigenvalues with hz
  set V : Matrix (Fin n) (Fin n) ℝ := (H.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ) with hV
  have V1 : V * Vᵀ = 1 := by
    have := Unitary.mul_star_self_of_mem H.eigenvectorUnitary.2
    rwa [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] at this
  have V2 : Vᵀ * V = 1 := by
    have := Unitary.star_mul_self_of_mem H.eigenvectorUnitary.2
    rwa [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] at this
  have S : pP A = V * diagonal z * Vᵀ := by
    have := H.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply, star_eq_conjTranspose,
      conjTranspose_eq_transpose_of_trivial] at this
    exact this
  have Sj : ∀ j, pP A ^ j = V * diagonal (fun i => z i ^ j) * Vᵀ := by
    intro j
    induction j with
    | zero => simp [V1]
    | succ j ih =>
      rw [pow_succ, ih, S]
      calc V * diagonal (fun i => z i ^ j) * Vᵀ * (V * diagonal z * Vᵀ)
          = V * diagonal (fun i => z i ^ j) * (Vᵀ * V) * diagonal z * Vᵀ := by
            simp only [Matrix.mul_assoc]
        _ = V * (diagonal (fun i => z i ^ j) * diagonal z) * Vᵀ := by
            rw [V2, Matrix.mul_one, Matrix.mul_assoc V]
        _ = _ := by rw [diagonal_mul_diagonal]; simp only [pow_succ]
  have ent : ∀ j v w, (pP A ^ j) v w = ∑ i, z i ^ j * (V v i * V w i) := by
    intro j v w
    rw [Sj, Matrix.mul_apply]
    refine sum_congr rfl fun i _ => ?_
    rw [Matrix.mul_diagonal, Matrix.transpose_apply]; ring
  have one1 : ∀ v w, ∑ i, V v i * V w i = if v = w then 1 else 0 := by
    intro v w; have := congrFun (congrFun V1 v) w
    simpa [Matrix.mul_apply, Matrix.one_apply] using this
  have one2 : ∀ i, ∑ v, V v i ^ 2 = 1 := by
    intro i; have := congrFun (congrFun V2 i) i
    simpa [Matrix.mul_apply, pow_two] using this
  have eig : ∀ i, z i = ns (bB A *ᵥ fun v => V v i) := by
    intro i
    rw [← pP_quad hA hn]
    have : pP A *ᵥ (fun v => V v i) = fun v => z i * V v i := by
      have e : pP A * V = V * diagonal z := by
        rw [S, Matrix.mul_assoc, V2, Matrix.mul_one]
      ext v
      have := congrFun (congrFun e v) i
      rw [Matrix.mul_diagonal] at this
      rw [mul_comm]; exact this
    rw [this]
    have : ∀ v, V v i * (z i * V v i) = z i * V v i ^ 2 := fun v => by ring
    simp only [this, ← mul_sum, one2, mul_one]
  have tot : ∑ i, z i * (∑ v, V v i) ^ 2 = n * xX A := by
    have h := pP_quad hA hn 1
    have e : bv A 1 = bB A *ᵥ 1 := by rw [bv_succ, bv_zero]
    rw [← e, ns_one hA hn] at h
    rw [← h]
    simp only [Pi.one_apply, one_mul, Matrix.mulVec, dotProduct, mul_one]
    have := ent 1
    simp only [pow_one] at this
    simp only [this]
    have r : ∀ i, z i * (∑ v, V v i) ^ 2 = ∑ v, ∑ w, z i * (V v i * V w i) := by
      intro i; rw [pow_two, sum_mul_sum, mul_sum]; exact sum_congr rfl fun v _ => mul_sum _ _ _
    simp only [r]
    rw [sum_comm]
    exact sum_congr rfl fun v _ => sum_comm
  have tot1 : ∑ i, (∑ v, V v i) ^ 2 = n := by
    have r : ∀ i, (∑ v, V v i) ^ 2 = ∑ v, ∑ w, (V v i * V w i) := by
      intro i; rw [pow_two, sum_mul_sum]
    simp only [r]
    rw [sum_comm]
    have : ∀ v, ∑ i, ∑ w, V v i * V w i = 1 := by
      intro v; rw [sum_comm]; simp [one1]
    simp [this]
  obtain ⟨o, ho⟩ : ∃ o, z o ≤ xX A := by
    by_contra hc
    push Not at hc
    have a : ∑ i, xX A * (∑ v, V v i) ^ 2 ≤ ∑ i, z i * (∑ v, V v i) ^ 2 :=
      sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hc i).le (sq_nonneg _)
    obtain ⟨i, hi⟩ : ∃ i, (∑ v, V v i) ^ 2 ≠ 0 := by
      by_contra h; push Not at h
      rw [sum_eq_zero fun i _ => h i] at tot1; linarith
    have b : ∑ i, xX A * (∑ v, V v i) ^ 2 < ∑ i, z i * (∑ v, V v i) ^ 2 := by
      refine sum_lt_sum (fun i _ => mul_le_mul_of_nonneg_right (hc i).le (sq_nonneg _))
        ⟨i, mem_univ i, ?_⟩
      exact mul_lt_mul_of_pos_right (hc i) (lt_of_le_of_ne (sq_nonneg _) (Ne.symm hi))
    rw [← mul_sum, tot1, tot] at b
    linarith
  refine ⟨z, fun i v => V v i ^ 2, o, fun i => ⟨?_, ?_⟩, fun i v => sq_nonneg _, fun v => ?_,
    one2, fun j v => ?_, ho⟩
  · rw [eig]; exact ns_nonneg _
  · have := ns_bB hA hn fun v => V v i
    rw [← eig] at this
    have e : ns (fun v => V v i) = 1 := one2 i
    linarith
  · have := one1 v v; simpa [pow_two] using this
  · rw [ent]; exact sum_congr rfl fun i _ => by ring

/-- Squared norm of row v of the centered defect E/n². Its diagonal entry vanishes. -/
noncomputable def fv (A : Matrix (Fin n) (Fin n) ℝ) (v : Fin n) : ℝ :=
  ∑ u, dE A v u ^ 2 / (n : ℝ) ^ 4

omit hA hn in
theorem fv_nonneg (v : Fin n) : 0 ≤ fv A v := sum_nonneg fun _ _ => by positivity

omit hA hn in
theorem sum_fv : ∑ v, fv A v = yY A := by simp only [fv, yY, ee, sum_div]

theorem fv_le (v : Fin n) : fv A v ≤ 1 / n := by
  have n0 := npos hA hn
  have : ∀ u, dE A v u ^ 2 / (n : ℝ) ^ 4 ≤ 1 / (n : ℝ) ^ 2 := by
    intro u
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have a := hA.dE_abs v u
    rw [oo_fin] at a
    have b : dE A v u ^ 2 ≤ (n : ℝ) ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) a 2
    nlinarith [sq_nonneg (n : ℝ)]
  refine (sum_le_sum fun u _ => this u).trans (le_of_eq ?_)
  simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]; field_simp

theorem pP_off (v u : Fin n) (h : v ≠ u) :
    pP A v u = dE A v u / (n : ℝ) ^ 2 - 1 / (n : ℝ) ^ 2 := by
  rw [pP_apply hA hn, hA.M_off h]; ring

theorem pP_sq (v : Fin n) : (pP A ^ 2) v v = ∑ u, pP A v u ^ 2 := by
  rw [pow_two, Matrix.mul_apply]
  refine sum_congr rfl fun u _ => ?_
  rw [pP_apply hA hn u v, hA.M_symm v u, ← pP_apply hA hn]; ring

theorem pP_sq_le (v : Fin n) : (pP A ^ 2) v v ≤ 3 * (1 / n) ^ 2 + 2 * fv A v := by
  have n0 := npos hA hn
  have n1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  rw [pP_sq hA hn]
  have : ∀ u, pP A v u ^ 2 ≤ (if v = u then (1 / (n : ℝ)) ^ 2 else 0) + 2 / (n : ℝ) ^ 4 +
      2 * (dE A v u ^ 2 / (n : ℝ) ^ 4) := by
    intro u
    by_cases h : v = u
    · subst h
      rw [pP_diag hA hn, hA.dE_diag]
      have t0 : (0 : ℝ) < 1 / n := by positivity
      have t1 : (1 : ℝ) / n ≤ 1 := by rw [div_le_one n0]; exact n1
      have : (1 / (n : ℝ) - (1 / n) ^ 2) ^ 2 ≤ (1 / (n : ℝ)) ^ 2 := by
        apply pow_le_pow_left₀ <;> nlinarith
      have q : (0 : ℝ) ≤ 2 / (n : ℝ) ^ 4 := by positivity
      simp; simp at this; linarith
    · rw [pP_off hA hn v u h]
      simp only [h, if_false]
      have : (dE A v u / (n : ℝ) ^ 2 - 1 / (n : ℝ) ^ 2) ^ 2 =
          (dE A v u - 1) ^ 2 / (n : ℝ) ^ 4 := by field_simp
      rw [this, zero_add, ← mul_div_assoc, ← add_div]
      gcongr
      nlinarith [sq_nonneg (dE A v u + 1)]
  refine (sum_le_sum fun u _ => this u).trans ?_
  simp only [sum_add_distrib, ← mul_sum, sum_ite_eq, mem_univ, if_true, sum_const, card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  have : (n : ℝ) * (2 / (n : ℝ) ^ 4) ≤ 2 * (1 / n) ^ 2 := by
    rw [show (n : ℝ) * (2 / (n : ℝ) ^ 4) = 2 * (1 / n) ^ 2 * (1 / n) by field_simp]
    have : (1 : ℝ) / n ≤ 1 := by rw [div_le_one n0]; exact n1
    exact mul_le_of_le_one_right (by positivity) this
  unfold fv
  linarith

theorem tr_P : (pP A).trace = 1 - 1 / n := by
  have n0 := npos hA hn
  simp only [Matrix.trace, Matrix.diag, pP_diag hA hn, sum_const, card_univ, Fintype.card_fin,
    nsmul_eq_mul]
  field_simp

theorem tr_P2 : (pP A ^ 2).trace = 1 / n - (1 / n) ^ 2 + yY A - 2 * (1 / n) * xX A := by
  have n0 := npos hA hn
  simp only [Matrix.trace, Matrix.diag, pP_sq hA hn]
  have : ∀ v u, pP A v u ^ 2 = (if v = u then (1 / (n : ℝ)) ^ 2 - 2 * (1 / n) ^ 3 else 0) +
      1 / (n : ℝ) ^ 4 + dE A v u ^ 2 / (n : ℝ) ^ 4 - 2 / (n : ℝ) ^ 4 * dE A v u := by
    intro v u
    by_cases h : v = u
    · subst h
      rw [pP_diag hA hn, hA.dE_diag, if_pos rfl]; field_simp; ring
    · rw [pP_off hA hn v u h, if_neg h]; field_simp; ring
  simp only [this, sum_add_distrib, sum_sub_distrib, ← mul_sum, hA.sum_dE, sum_ite_eq, mem_univ,
    if_true, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, xX, yY, ee, ← sum_div]
  field_simp
  ring

end
end SavchenkoEight
