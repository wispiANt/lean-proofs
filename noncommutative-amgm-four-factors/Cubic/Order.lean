module

public import Zhang.Numerals
public import Recht.Expansion

/-!
The cubic inequality in Löwner order. Two matrix variances replace the
block dilation, so no extension of the scalar field is needed.
-/

@[expose] public section

open Matrix Zhang Recht Finset
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator
namespace Cubic
noncomputable section
set_option maxHeartbeats 1500000
variable {n : ℕ} {d K : Type*} [Fintype d] [DecidableEq d] [RCLike K]

open scoped AMGMNumerals in
def coeff (n : ℕ) : ℝ := ((n : ℝ) - 1) * (n - 2 : ℝ) / (n : ℝ)^2

variable (A : Fin n → Mat d K)

/-- Each ordered triple of pairwise distinct indices occurs once. -/
def triples := ∑ i, ∑ j ∈ rest i, ∑ k ∈ (rest i).erase j, A i * A j * A k

omit [DecidableEq d] in
lemma triples_eq : triples A = F₃ A := by
  rw [← (sum_three A).2]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j hj => ?_
  rw [← Matrix.mul_sum, ← erase2 A hj]

def rowSum (i : Fin n) := S A - A i
def energy := ∑ i, rowSum A i * A i * rowSum A i
def repeats := V A - U A

omit [DecidableEq d] in
lemma expand : triples A = energy A - repeats A := by
  rw [triples_eq]
  simp only [energy,rowSum,sub_mul,mul_sub,sum_sub_distrib,← Matrix.sum_mul,← Matrix.mul_sum,
    F₃,repeats,V,U,T,S]
  simp only [mul_assoc,← Matrix.mul_sum]
  module

variable {A}

-- Cauchy–Schwarz in the quadratic form of M, including singular M.
lemma variance {M : Mat d K} (hm : 0 ≤ M) (ha : ∀ i, 0 ≤ A i)
    (s : Finset (Fin n)) (a : ℝ) (h : (s.card : ℝ) * a = 1) :
    a • ((∑ i ∈ s, A i) * M * (∑ i ∈ s, A i)) ≤ ∑ i ∈ s, A i * M * A i := by
  let B := ∑ i ∈ s, A i
  have hb : Bᴴ = B := herm (sum_nonneg fun i _ => ha i)
  have g := sum_nonneg (s := s) fun i _ => ((cert hm).sand (A i - a • B)).pos
  apply sub_nonneg.mp
  convert g using 1
  simp only [conjTranspose_sub,conjTranspose_smul,star_trivial,herm (ha _),hb,
    sub_mul,mul_sub,smul_mul_assoc,mul_smul_comm,sum_sub_distrib,← Finset.smul_sum,
    ← Matrix.sum_mul,← Matrix.mul_sum,sum_const,← Nat.cast_smul_eq_nsmul ℝ,
    smul_smul, B]
  match_scalars <;> first | ring1 | linear_combination -a * h

lemma row_variance (hn : 3 ≤ n) (ha : ∀ i, 0 ≤ A i) :
    (1 / ((n : ℝ)-1)) • energy A ≤ repeats A := by
  have hn' : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have g (i : Fin n) := variance (ha i) ha (rest i) (1 / ((n : ℝ)-1)) (by
    rw [rest,card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fin,
      Nat.cast_sub (by omega),Nat.cast_one,mul_one_div]
    exact div_self (by linarith))
  have e := sum_le_sum (s := univ) fun i _ => g i
  simp only [off_sum,← Finset.smul_sum,sum_sub_distrib] at e
  rw [sum_comm (f := fun i j => A j * A i * A j)] at e
  simpa only [← Matrix.sum_mul,← Matrix.mul_sum,energy,rowSum,repeats,V,U,S] using e

-- At fixed C this is a quadratic polynomial in the scalar a.
def cost (A : Fin n → Mat d K) (C : Mat d K) (a : ℝ) :=
  ∑ i, (rowSum A i - a • C) * A i * (rowSum A i - a • C)

lemma cost_pos (ha : ∀ i, 0 ≤ A i) {C : Mat d K} (hc : Cᴴ = C) (a : ℝ) :
    0 ≤ cost A C a := by
  apply sum_nonneg
  intro i _
  simpa only [rowSum,conjTranspose_sub,conjTranspose_smul,star_trivial,hc,sHerm ha,
    herm (ha i)] using ((cert (ha i)).sand (rowSum A i - a • C)).pos

omit [DecidableEq d] in
lemma cost_eq (A : Fin n → Mat d K) (C : Mat d K) (a : ℝ) :
    cost A C a = energy A - a • (∑ i, (C * A i * rowSum A i + rowSum A i * A i * C)) +
      a^2 • (C * S A * C) := by
  simp only [cost,energy,sub_mul,mul_sub,smul_mul_assoc,mul_smul_comm,sum_sub_distrib,
    sum_add_distrib,← Finset.smul_sum,← Matrix.sum_mul,← Matrix.mul_sum,S]
  module

def center (A : Fin n → Mat d K) (t : ℝ) := S A - (t/2) • (1 : Mat d K)

-- Completing the square at t/2 and using the variance with weight tI-S.
lemma budget (hn : 3 ≤ n) (ha : ∀ i, 0 ≤ A i) {t : ℝ}
    (hs : S A ≤ t • (1 : Mat d K)) :
    cost A (center A t) 1 + repeats A ≤
      (((n : ℝ)-1)/n) • ((t^2/4) • S A) +
      (1/(n : ℝ)) • (center A t * S A * center A t) := by
  have hn' : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (n : ℝ) ≠ 0 := by linarith
  have g := variance (sub_nonneg.mpr hs) ha univ (1/(n : ℝ)) (by
    rw [card_univ,Fintype.card_fin,mul_one_div,div_self hn0])
  apply sub_nonneg.mp
  convert sub_nonneg.mpr g using 1
  simp only [cost,one_smul,rowSum,center,sub_sub_sub_cancel_left,repeats,V,U]
  simp only [S,sub_mul,mul_sub,smul_mul_assoc,mul_smul_comm,one_mul,mul_one,
    sum_sub_distrib,← Finset.smul_sum]
  match_scalars <;> field_simp <;> ring

lemma energy_pos (ha : ∀ i, 0 ≤ A i) : 0 ≤ energy A := by
  simpa [cost,energy] using cost_pos ha (conjTranspose_zero (m := d) (n := d) (α := K)) 0

lemma bounds (hn : 3 ≤ n) (ha : ∀ i, 0 ≤ A i) {t : ℝ}
    (hs : S A ≤ t • (1 : Mat d K)) :
    -((((n : ℝ)-1)/n) • ((t^2/4) • S A)) ≤ triples A ∧
      triples A ≤ (coeff n * t^2) • S A := by
  have hn' : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  have hn1 : (0 : ℝ) < n-1 := by linarith
  let q := ((n : ℝ)-1)/n
  let p := 1/((n : ℝ)-1)
  have hq : 0 ≤ q := by unfold q; positivity
  have hp : 0 ≤ 1-p := sub_nonneg.mpr (div_le_one_of_le₀ (by linarith) hn1.le)
  let C := center A t
  have hc : Cᴴ = C := by simp [C,center,sHerm ha]
  let E := (t^2/4) • S A
  have hC : C * S A * C ≤ E := by
    have g := ((cert (sub_nonneg.mpr hs)).sand (S A)).pos
    apply sub_nonneg.mp
    convert g using 1
    simp only [sHerm ha,C,center,E,mul_sub,sub_mul,smul_mul_assoc,mul_smul_comm,
      mul_one,one_mul,mul_assoc]
    module
  -- The remaining budget controls the centered rows, on both sides.
  have key : (1+p) • cost A C q + (repeats A - p • energy A) ≤ q • E := by
    apply sub_nonneg.mp
    convert sub_nonneg.mpr (budget hn ha hs) using 1
    change q • E - _ = q • E + _ • (C * S A * C) - (cost A C 1 + repeats A)
    rw [cost_eq,cost_eq]
    unfold q p
    match_scalars <;> field_simp <;> ring
  have hv := sub_nonneg.mpr (row_variance hn ha)
  rw [expand]
  constructor
  · rw [neg_le_iff_add_nonneg]
    convert add_nonneg (sub_nonneg.mpr key) (add_nonneg
      (scalePos (show 0 ≤ 1+p by unfold p; positivity) (cost_pos ha hc q))
      (scalePos hp (energy_pos ha))) using 1
    unfold E q
    module
  · have hw : cost A C q ≤ q^2 • E := by
      have g := scalePos hq (sub_nonneg.mpr ((le_add_of_nonneg_right hv).trans key))
      apply sub_nonneg.mp
      convert g using 1
      unfold q p
      match_scalars <;> field_simp; ring
    have hr : energy A ≤ (4*q^2) • E := by
      apply sub_nonneg.mp
      convert add_nonneg (cost_pos ha hc (2*q)) (add_nonneg
        (scalePos (by norm_num : (0:ℝ) ≤ 2) (sub_nonneg.mpr hw))
        (scalePos (show 0 ≤ 2*q^2 by positivity) (sub_nonneg.mpr hC))) using 1
      simp only [cost_eq]
      module
    apply sub_nonneg.mp
    convert add_nonneg hv (scalePos hp (sub_nonneg.mpr hr)) using 1
    unfold q p E coeff
    match_scalars <;> field_simp <;> ring

lemma coeff_nonneg (hn : 3 ≤ n) : 0 ≤ coeff n := by
  have h : (3 : ℝ) ≤ n := by exact_mod_cast hn
  exact div_nonneg (mul_nonneg (by linarith) (by linarith)) (sq_nonneg _)

/-- Sharp symmetric sandwich with the Euclidean operator norm. -/
theorem sandwich (hn : 3 ≤ n) (ha : ∀ i, 0 ≤ A i) :
    -((coeff n * ‖S A‖^2) • S A) ≤ triples A ∧
    triples A ≤ (coeff n * ‖S A‖^2) • S A := by
  obtain ⟨lo,hi⟩ := bounds hn ha (le_norm (Spos ha).posSemidef.isHermitian)
  refine ⟨le_trans (neg_le_neg ?_) lo,hi⟩
  have h : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have h0 : (0 : ℝ) < n := by linarith
  have e : 0 ≤ coeff n - (((n : ℝ)-1)/n)/4 := by
    unfold coeff
    field_simp
    nlinarith
  apply sub_nonneg.mp
  convert scalePos (mul_nonneg e (sq_nonneg ‖S A‖)) (Spos ha) using 1
  module

end
end Cubic
