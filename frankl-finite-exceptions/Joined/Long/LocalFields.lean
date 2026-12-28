module

public import Joined.Long.DisjointContraction
public import Joined.Long.FactorRounding
public import Joined.Long.LocalExpansion

@[expose] public section

/-! The fields of §33.5 with the local cutoff `χ (x + y)` in the disjoint averages, and
their finite expansion into fields with external factors. -/

open Finset Filter Window WindowRanks
open scoped Topology BigOperators

namespace WindowLong

/-- Fields `sup` on rows containing the observed row and `dis` on disjoint rows. The hidden
row of `dis j` has offset `place j`. -/
structure LocalFields (a : Parameters) where
  count : ℕ
  sup : Fin count → HiddenField a
  dis : Fin count → HiddenField a
  place : Fin count → ℤ

theorem mul_le_one_of_abs {x y : ℝ} (hx : x ≤ 1) (hy : 0 ≤ y) (hy' : y ≤ 1) : x * y ≤ 1 :=
  (mul_le_mul_of_nonneg_right hx hy).trans (by rwa [one_mul])

/-- Projection onto `[-1, 1]`. -/
noncomputable def clamp (x : ℝ) : ℝ := max (-1) (min 1 x)

theorem clamp_le (x : ℝ) : |clamp x| ≤ 1 :=
  abs_le.mpr ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩

theorem clamp_eq {x : ℝ} (h : |x| ≤ 1) : clamp x = x := by
  obtain ⟨h1, h2⟩ := abs_le.mp h
  rw [clamp, min_eq_right h2, max_eq_right h1]

theorem clamp_lip (x y : ℝ) : |clamp x - clamp y| ≤ |x - y| := by
  refine (abs_max_sub_max_le_max _ _ _ _).trans ?_
  rw [sub_self, abs_zero, max_eq_right (abs_nonneg _)]
  refine (abs_min_sub_min_le_max _ _ _ _).trans ?_
  rw [sub_self, abs_zero, max_eq_right (abs_nonneg _)]

/-- Multiply the test of a field by a function of the normalized score of the hidden row. -/
noncomputable def HiddenField.mul {a : Parameters} (H : HiddenField a) (c : Fin a.n → ℝ) (P : ℝ)
    (w : ℝ → ℝ) : HiddenField a :=
  { H with test := fun Y => w (score c Y / P) * H.test Y, center := 0 }

namespace LocalFields
variable {a : Parameters} (G : LocalFields a) (b : Split a)

/-- `u(x) (Σ sup − Σ dis)`. The field `dis j` carries the factor `χ (x + y)` and the mask
`χ ((i + l) / R)`, where `i` is the offset of the observed row and `l = place j`. The mask of
an aggregate depends only on its own offset, so it is the same on both sums. -/
noncomputable def value (c : Fin a.n → ℝ) (P R : ℝ) (χ u : ℝ → ℝ) (X : Row a.n) : ℝ :=
  u (score c X / P) * (∑ j, (G.sup j).value b X -
    ∑ j, χ (rowOffset b X / R + G.place j / R) *
      (HiddenField.mul (G.dis j) c P fun y => χ (score c X / P + y)).value b X)

/-- Uniform bounds on the fields. The disjoint rows have at most twice the central size. -/
structure Good (C κ S R : ℝ) : Prop where
  count_le : (G.count : ℝ) ≤ C * R
  sup_deviation : ∑ j, (G.sup j).deviation b ≤ C * S
  dis_deviation : ∑ j, (G.dis j).deviation b ≤ C * S
  test_le : ∀ j X, |(G.sup j).test X| ≤ 1 ∧ |(G.dis j).test X| ≤ 1
  mode : ∀ j, (G.dis j).mode = .avoids ∧ (G.dis j).center = 0 ∧ (G.sup j).center = 0
  size : ∀ j, (G.dis j).insideSize ≤ 2 * b.K ∧ (G.dis j).outsideSize ≤ 2 * b.g
  room : ∀ j, FieldRoom b (G.sup j) κ R ∧ FieldRoom b (G.dis j) κ R

/-- The inner factor of the term `k = (ν, μ)`: a function of the hidden score and of the
offset `l` of the hidden row. `M` bounds the inner terms. -/
noncomputable def cell (χ : ℝ → ℝ) (M R : ℝ) (n : ℕ) (l : ℤ)
    (k : Fin ((2 * n + 2) * (2 * n + 2))) (y : ℝ) : ℝ :=
  innerTerm χ n (finProdFinEquiv.symm k).1 y / M *
    (innerTerm χ n (finProdFinEquiv.symm k).2 (l / R) / M)

/-- The expansion in the score and in the offset. -/
noncomputable def expand (c : Fin a.n → ℝ) (P R : ℝ) (χ u : ℝ → ℝ) (M : ℝ) (n : ℕ)
    (base : ℝ) (μ : Fin ((2 * n + 2) * (2 * n + 2)) → ℝ) : FactorFields a where
  groups := (2 * n + 2) * (2 * n + 2) + 1
  weight := Fin.cases 1 fun k => M * termWeight n (finProdFinEquiv.symm k).1 *
    (M * termWeight n (finProdFinEquiv.symm k).2)
  factor := Fin.cases (fun x _ => u x) fun k x i =>
    -(u x * outerTerm n (finProdFinEquiv.symm k).1 x) *
      outerTerm n (finProdFinEquiv.symm k).2 (clamp (i / R))
  count := fun _ => G.count
  field := fun k j => Fin.cases (motive := fun _ => HiddenField a) (G.sup j)
    (fun k => HiddenField.mul (G.dis j) c P (cell χ M R n (G.place j) k)) k
  slope := Fin.cases 1 fun _ => 0
  base := Fin.cases base μ
  constant := 0

end LocalFields

theorem mul_value_le {a : Parameters} (b : Split a) (H : HiddenField a) (c : Fin a.n → ℝ) (P : ℝ)
    (hH : ∀ X, |H.test X| ≤ 1) {ι : Type*} (s : Finset ι) (w : ℝ → ℝ) (q : ι → ℝ)
    (v : ι → ℝ → ℝ) {δ : ℝ} (hδ : 0 ≤ δ) (h : ∀ y, |w y - ∑ ν ∈ s, q ν * v ν y| ≤ δ)
    (X : Row a.n) :
    |(HiddenField.mul H c P w).value b X - ∑ ν ∈ s, q ν * (HiddenField.mul H c P (v ν)).value b X|
      ≤ δ := by
  have e (w : ℝ → ℝ) : (HiddenField.mul H c P w).value b X =
      𝔼 Y ∈ H.conditionalRows b X, w (score c Y / P) * H.test Y :=
    (expect_eq_sum_div_card _ _).symm
  simp only [e, mul_expect]
  rw [← expect_sum_comm, ← expect_sub_distrib]
  rcases (H.conditionalRows b X).eq_empty_or_nonempty with h0 | h0
  · rw [h0]; simpa using hδ
  · refine (abs_expect_le _ _).trans ((expect_le_expect (g := fun _ => δ) fun Y _ => ?_).trans_eq
      (expect_const h0 _))
    have : w (score c Y / P) * H.test Y - ∑ ν ∈ s, q ν * (v ν (score c Y / P) * H.test Y) =
        (w (score c Y / P) - ∑ ν ∈ s, q ν * v ν (score c Y / P)) * H.test Y := by
      rw [sub_mul, sum_mul]; congr 1; exact sum_congr rfl fun _ _ => by ring
    rw [this, abs_mul]
    exact (mul_le_mul (h _) (hH Y) (abs_nonneg _) hδ).trans_eq (mul_one _)

/-- Bounds on the cutoffs. -/
structure Cutoffs (χ χ' u : ℝ → ℝ) (A : ℝ) : Prop where
  deriv : ∀ x, HasDerivAt χ (χ' x) x
  deriv_lip : ∀ x y, |χ' x - χ' y| ≤ A * |x - y|
  le : ∀ x, |χ x| ≤ A
  deriv_le : ∀ x, |χ' x| ≤ A
  outer_le : ∀ x, |u x| ≤ A
  outer_lip : ∀ x y, |u x - u y| ≤ A * |x - y|
  outer_zero : ∀ x, 1 < |x| → u x = 0

section
variable {a : Parameters} {b : Split a} {G : LocalFields a} {χ χ' u : ℝ → ℝ} {A : ℝ}

theorem Cutoffs.inner_le (h : Cutoffs χ χ' u A) (hA : 1 ≤ A) {n : ℕ} (hn : 0 < n) (ν : ℕ) (y : ℝ) :
    |innerTerm χ n ν y| ≤ 2 * A := by
  have := innerTerm_le χ χ' hn h.deriv h.deriv_lip h.le h.deriv_le ν y
  rwa [max_eq_right (by linarith)] at this

theorem mul_value_bound (H : HiddenField a) (c : Fin a.n → ℝ) (P : ℝ)
    (hH : ∀ X, |H.test X| ≤ 1) (w : ℝ → ℝ) {B : ℝ} (hB : 0 ≤ B) (hw : ∀ y, |w y| ≤ B)
    (X : Row a.n) : |(HiddenField.mul H c P w).value b X| ≤ B := by
  have := mul_value_le b H c P hH (∅ : Finset ℕ) w (fun _ => 0) (fun _ _ => 0) hB
    (fun y => by simpa using hw y) X
  simpa using this

theorem mul_value_smul (H : HiddenField a) (c : Fin a.n → ℝ) (P : ℝ) (w : ℝ → ℝ) (t : ℝ)
    (X : Row a.n) : (HiddenField.mul H c P fun y => w y * t).value b X =
      (HiddenField.mul H c P w).value b X * t := by
  unfold HiddenField.value expectation
  change (∑ Y ∈ H.conditionalRows b X, w (score c Y / P) * t * H.test Y) / _ =
    (∑ Y ∈ H.conditionalRows b X, w (score c Y / P) * H.test Y) / _ * t
  rw [div_mul_eq_mul_div, sum_mul]
  congr 1
  exact sum_congr rfl fun _ _ => by ring

/-- One product of the mask and a local average against the double expansion. -/
theorem double_error {p q p' q' A δ : ℝ} (hA : 0 ≤ A) (hp : |p| ≤ A) (hq : |q| ≤ A)
    (hpp : |p - p'| ≤ δ) (hqq : |q - q'| ≤ δ) (hδ : δ ≤ A) : |p * q - p' * q'| ≤ 3 * A * δ := by
  have hδ0 : 0 ≤ δ := (abs_nonneg _).trans hpp
  have hp' : |p'| ≤ 2 * A := by
    have := abs_sub_abs_le_abs_sub p' p
    rw [abs_sub_comm] at this; linarith
  rw [show p * q - p' * q' = (p - p') * q + p' * (q - q') by ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul]
  have h1 := mul_le_mul hpp hq (abs_nonneg _) hδ0
  have h2 := mul_le_mul hp' hqq (abs_nonneg _) (by positivity)
  linarith

/-- The expansion agrees with the fields up to `3 A³ count / n²` on the rectangle. -/
theorem expand_error (h : Cutoffs χ χ' u A) (hA : 1 ≤ A) {n : ℕ} (hn : 0 < n)
    (hG : ∀ j X, |(G.dis j).test X| ≤ 1) (c : Fin a.n → ℝ) (P base : ℝ) {R : ℝ} (hR : 0 < R)
    (μ : Fin ((2 * n + 2) * (2 * n + 2)) → ℝ) (X : Row a.n) (hX : |(rowOffset b X : ℝ)| ≤ R) :
    |G.value b c P R χ u X - (G.expand c P R χ u (2 * A) n base μ).value b c P X| ≤
      A * (G.count * (3 * A * (A / n^2))) := by
  set x := score c X / P with hx
  set t := (rowOffset b X : ℝ) / R with ht
  have ht1 : |t| ≤ 1 := by rwa [ht, abs_div, abs_of_pos hR, div_le_one hR]
  have hA0 : (0:ℝ) < 2 * A := by linarith
  have hn1 : (1:ℝ) ≤ (n:ℝ)^2 := one_le_pow₀ (by exact_mod_cast hn)
  let V (ν : ℕ) (j : Fin G.count) :=
    (HiddenField.mul (G.dis j) c P fun y => innerTerm χ n ν y / (2 * A)).value b X
  let q (ν : ℕ) := 2 * A * termWeight n ν * outerTerm n ν x
  let q' (ν : ℕ) := 2 * A * termWeight n ν * outerTerm n ν t
  let I (ν : ℕ) (j : Fin G.count) := innerTerm χ n ν (G.place j / R) / (2 * A)
  have hE : (G.expand c P R χ u (2 * A) n base μ).value b c P X =
      u x * (∑ j, (G.sup j).value b X - ∑ j, (∑ ν ∈ range (2 * n + 2), q' ν * I ν j) *
        ∑ ν ∈ range (2 * n + 2), q ν * V ν j) := by
    unfold FactorFields.value
    change 0 + ∑ ν : Fin ((2 * n + 2) * (2 * n + 2) + 1), _ = _
    rw [Fin.sum_univ_succ, zero_add]
    change 1 * (u x * ∑ j, (G.sup j).value b X) + ∑ k : Fin ((2 * n + 2) * (2 * n + 2)),
      2 * A * termWeight n (finProdFinEquiv.symm k).1 *
        (2 * A * termWeight n (finProdFinEquiv.symm k).2) *
      (-(u x * outerTerm n (finProdFinEquiv.symm k).1 x) *
        outerTerm n (finProdFinEquiv.symm k).2 (clamp t) *
        ∑ j, (HiddenField.mul (G.dis j) c P
          (LocalFields.cell χ (2 * A) R n (G.place j) k)).value b X) = _
    rw [clamp_eq ht1]
    have hcell (k) (j) : (HiddenField.mul (G.dis j) c P
        (LocalFields.cell χ (2 * A) R n (G.place j) k)).value b X =
        V (finProdFinEquiv.symm k).1 j * I (finProdFinEquiv.symm k).2 j :=
      mul_value_smul (G.dis j) c P _ _ X
    simp only [hcell]
    rw [Equiv.sum_comp finProdFinEquiv.symm (fun k : Fin (2 * n + 2) × Fin (2 * n + 2) =>
      2 * A * termWeight n k.1 * (2 * A * termWeight n k.2) *
        (-(u x * outerTerm n k.1 x) * outerTerm n k.2 t * ∑ j, V k.1 j * I k.2 j)),
      Fintype.sum_prod_type]
    simp only [← Fin.sum_univ_eq_sum_range]
    rw [mul_sub, one_mul, sub_eq_add_neg]
    congr 1
    simp only [sum_mul_sum]
    simp only [mul_sum, ← sum_neg_distrib]
    refine (sum_congr rfl fun ν _ => sum_comm).trans (sum_comm.trans ?_)
    refine sum_congr rfl fun j _ => ?_
    refine sum_comm.trans ?_
    refine sum_congr rfl fun μ _ => sum_congr rfl fun ν _ => ?_
    unfold q q'; ring
  have hV : G.value b c P R χ u X = u x * (∑ j, (G.sup j).value b X -
    ∑ j, χ (t + G.place j / R) *
      (HiddenField.mul (G.dis j) c P fun y => χ (x + y)).value b X) := rfl
  rw [hE, hV, ← mul_sub, sub_sub_sub_cancel_left, abs_mul]
  have hδ : A / (n:ℝ)^2 ≤ A := div_le_self (by linarith) hn1
  by_cases h1 : 1 < |x|
  · rw [h.outer_zero x h1, abs_zero, zero_mul]; positivity
  refine mul_le_mul (h.outer_le x) ?_ (abs_nonneg _) (by linarith)
  rw [← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun j _ => ?_).trans_eq
    (by rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]))
  rw [abs_sub_comm]
  refine double_error (by linarith) (h.le _) (mul_value_bound (G.dis j) c P (hG j) _
    (by linarith) (fun y => h.le _) X) ?_ ?_ hδ
  · refine le_trans (le_of_eq ?_) (local_expansion χ χ' hn h.deriv h.deriv_lip ht1
      (G.place j / R))
    congr 2
    refine sum_congr rfl fun ν _ => ?_
    unfold q' I; field_simp
  · refine mul_value_le b (G.dis j) c P (hG j) (range (2 * n + 2)) _ q _ (by positivity) ?_ X
    intro y
    refine le_trans (le_of_eq ?_)
      (local_expansion χ χ' hn h.deriv h.deriv_lip (not_lt.mp h1) y)
    congr 2
    refine sum_congr rfl fun ν _ => ?_
    unfold q; field_simp

theorem mul_deviation_le (H : HiddenField a) (c : Fin a.n → ℝ) (P : ℝ) (w : ℝ → ℝ)
    (hw : ∀ y, |w y| ≤ 1) (hc : H.center = 0) :
    (HiddenField.mul H c P w).deviation b ≤ H.deviation b := by
  refine Real.sqrt_le_sqrt ?_
  change expectation (H.rows b) (fun X => (w (score c X / P) * H.test X - 0)^2) ≤ _
  unfold expectation
  refine div_le_div_of_nonneg_right (sum_le_sum fun X _ => ?_) (Nat.cast_nonneg _)
  rw [hc, sub_zero, sub_zero, mul_pow]
  exact mul_le_of_le_one_left (sq_nonneg _) ((sq_le_one_iff_abs_le_one _).mpr (hw _))

theorem cell_le (h : Cutoffs χ χ' u A) (hA : 1 ≤ A) {n : ℕ} (hn : 0 < n) (R : ℝ) (l : ℤ)
    (k : Fin ((2 * n + 2) * (2 * n + 2))) (y : ℝ) : |LocalFields.cell χ (2 * A) R n l k y| ≤ 1 := by
  have hA0 : (0:ℝ) < 2 * A := by linarith
  have hin (ν : ℕ) (y : ℝ) : |innerTerm χ n ν y / (2 * A)| ≤ 1 := by
    rw [abs_div, abs_of_pos hA0, div_le_one hA0]; exact h.inner_le hA hn ν y
  unfold LocalFields.cell
  rw [abs_mul]; exact mul_le_one_of_abs (hin _ _) (abs_nonneg _) (hin _ _)

theorem expand_good (h : Cutoffs χ χ' u A) (hA : 1 ≤ A) {n : ℕ} (hn : 0 < n) {C κ S R : ℝ}
    (hC : 1 ≤ C) (hR0 : 0 < R) (hG : G.Good b C κ S R) (c : Fin a.n → ℝ) (P base : ℝ)
    (μ : Fin ((2 * n + 2) * (2 * n + 2)) → ℝ) :
    (G.expand c P R χ u (2 * A) n base μ).Good b (65 * A^2 * C) κ S R := by
  have hA0 : (0:ℝ) < 2 * A := by linarith
  have hA2 : A ≤ A^2 := by nlinarith only [hA]
  have hAC : A^2 ≤ A^2 * C := le_mul_of_one_le_right (by positivity) hC
  have hCA : C ≤ A^2 * C := le_mul_of_one_le_left (by linarith) (by nlinarith only [hA])
  have hR : 0 ≤ C * R := (Nat.cast_nonneg _).trans hG.count_le
  have hS : 0 ≤ C * S := (sum_nonneg fun j _ => Real.sqrt_nonneg _).trans hG.dis_deviation
  have hle {t : ℝ} (ht : 0 ≤ C * t) : C * t ≤ 65 * A^2 * C * t := by nlinarith only [ht, hA, hA2]
  have hout := cutoff_outer h.outer_zero h.outer_le h.outer_lip n
  have ho2 (ν : ℕ) (i : ℤ) : |outerTerm n ν (clamp (i / R))| ≤ 2 := outerTerm_le (clamp_le _)
  constructor
  · intro k; refine Fin.cases ?_ (fun k => ?_) k
    · exact zero_le_one
    · exact mul_nonneg (mul_nonneg hA0.le (termWeight_nonneg n _))
        (mul_nonneg hA0.le (termWeight_nonneg n _))
  · refine (Fin.sum_univ_succ (n := (2 * n + 2) * (2 * n + 2)) _).trans_le ?_
    change 1 + ∑ k : Fin ((2 * n + 2) * (2 * n + 2)),
      2 * A * termWeight n (finProdFinEquiv.symm k).1 *
        (2 * A * termWeight n (finProdFinEquiv.symm k).2) ≤ _
    rw [Equiv.sum_comp finProdFinEquiv.symm (fun k : Fin (2 * n + 2) × Fin (2 * n + 2) =>
      2 * A * termWeight n k.1 * (2 * A * termWeight n k.2)), Fintype.sum_prod_type]
    dsimp only
    rw [← sum_mul_sum, Fin.sum_univ_eq_sum_range (fun ν => 2 * A * termWeight n ν), ← mul_sum,
      termWeight_sum hn]
    nlinarith only [hAC, hA, hA2]
  · intro k x i; refine Fin.cases ?_ (fun k => ?_) k
    · change |u x| ≤ _; linarith [h.outer_le x]
    · change |-(u x * outerTerm n _ x) * outerTerm n _ (clamp (i / R))| ≤ _
      rw [abs_mul, abs_neg]
      have := mul_le_mul ((hout (finProdFinEquiv.symm k).1).1 x)
        (ho2 (finProdFinEquiv.symm k).2 i) (abs_nonneg _) (by linarith)
      linarith
  · intro k x y i; refine Fin.cases ?_ (fun k => ?_) k
    · change |u x - u y| ≤ _
      exact (h.outer_lip x y).trans (mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _))
    · change |-(u x * outerTerm n _ x) * outerTerm n _ (clamp (i / R)) -
        -(u y * outerTerm n _ y) * outerTerm n _ (clamp (i / R))| ≤ _
      rw [← sub_mul, ← neg_sub', abs_mul, abs_neg]
      have := mul_le_mul ((hout (finProdFinEquiv.symm k).1).2 x y)
        (ho2 (finProdFinEquiv.symm k).2 i) (abs_nonneg _) (by positivity)
      refine this.trans ?_
      have h2 : 3 * A * 2 ≤ 65 * A^2 * C := by linarith
      calc 3 * A * |x - y| * 2 = 3 * A * 2 * |x - y| := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right h2 (abs_nonneg _)
  · intro k x i; refine Fin.cases ?_ (fun k => ?_) k
    · change |u x - u x| ≤ _; rw [sub_self, abs_zero]; positivity
    · change |-(u x * outerTerm n _ x) * outerTerm n _ (clamp ((i - 1 : ℤ) / R)) -
        -(u x * outerTerm n _ x) * outerTerm n _ (clamp (i / R))| ≤ _
      rw [← mul_sub, abs_mul, abs_neg]
      have h1 := (outerTerm_lip n (finProdFinEquiv.symm k).2 (clamp ((i - 1 : ℤ) / R))
        (clamp (i / R))).trans (clamp_lip _ _)
      have h2 : |((i - 1 : ℤ) : ℝ) / R - i / R| = 1 / R := by
        rw [← sub_div, abs_div, abs_of_pos hR0]; push_cast; simp
      rw [h2] at h1
      refine (mul_le_mul ((hout _).1 x) h1 (abs_nonneg _) (by linarith)).trans ?_
      rw [mul_one_div]
      exact div_le_div_of_nonneg_right (by linarith) hR0.le
  · intro k j; refine Fin.cases ?_ (fun k => ?_) k
    · exact (hG.mode j).2.2
    · rfl
  · intro k; refine Fin.cases ?_ (fun k => ?_) k
    · change |(1:ℝ)| ≤ _; rw [abs_one]; nlinarith only [hAC, hA, hA2]
    · change |(0:ℝ)| ≤ _; rw [abs_zero]; positivity
  · intro k; exact hG.count_le.trans (hle hR)
  · intro k; refine le_trans ?_ (hle hS)
    refine Fin.cases ?_ (fun k => ?_) k
    · exact hG.sup_deviation
    · exact (sum_le_sum fun j _ => mul_deviation_le (G.dis j) c P _
        (cell_le h hA hn R (G.place j) k) (hG.mode j).2.1).trans hG.dis_deviation
  · intro k j X; refine Fin.cases ?_ (fun k => ?_) k
    · exact (hG.test_le j X).1
    · change |LocalFields.cell χ (2 * A) R n (G.place j) k (score c X / P) * (G.dis j).test X| ≤ 1
      rw [abs_mul]
      exact mul_le_one_of_abs (cell_le h hA hn R _ k _) (abs_nonneg _) (hG.test_le j X).2
  · intro k j; refine Fin.cases ?_ (fun k => ?_) k
    · exact (hG.room j).1
    · exact (hG.room j).2

/-- Offset zero for the disjoint averages: every group is constant up to `disjointRate`. -/
theorem expand_central (h : Cutoffs χ χ' u A) (hA : 1 ≤ A) {n : ℕ} (hn : 0 < n) {C κ S R ρ : ℝ}
    (hG : G.Good b C κ S R) (c : Fin a.n → ℝ) (P base : ℝ) (hm : b.m ≤ a.n)
    (h₁ : 9 * b.K ≤ b.m) (h₂ : 9 * b.g ≤ b.N) (hK : 0 < b.K) (hg : 0 < b.g) (hρ : 0 ≤ ρ)
    (hrate : ∀ p q, p ≤ 2 * b.K → q ≤ 2 * b.g →
      2 * (disjointRate b.m b.K p + disjointRate b.N b.g q) ≤ ρ^2) :
    ∃ μ : Fin ((2 * n + 2) * (2 * n + 2)) → ℝ, ∀ ν : Fin ((2 * n + 2) * (2 * n + 2)),
      (G.expand c P R χ u (2 * A) n base μ).centralError b c ν.succ ≤ (ρ * (C * S))^2 := by
  let H (ν : Fin ((2 * n + 2) * (2 * n + 2))) (j : Fin G.count) :=
    HiddenField.mul (G.dis j) c P (LocalFields.cell χ (2 * A) R n (G.place j) ν)
  have hex (ν) (j) : ∃ μ : ℝ, 𝔼 o : ChainOrders b,
      ((H ν j).value b ((chainOfOrders o).row 0) - μ)^2 ≤ (ρ * (G.dis j).deviation b)^2 := by
    obtain ⟨s1, s2⟩ := hG.size j
    have s1' : (H ν j).insideSize ≤ 2 * b.K := s1
    have s2' : (H ν j).outsideSize ≤ 2 * b.g := s2
    obtain ⟨μ, hμ⟩ := avoiding_central_variance hm (H ν j) (hG.mode j).1 (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega)
    refine ⟨μ, hμ.trans ?_⟩
    rw [mul_pow]
    exact mul_le_mul (hrate _ _ s1' s2') (pow_le_pow_left₀ (Real.sqrt_nonneg _)
      (mul_deviation_le (G.dis j) c P _ (cell_le h hA hn R (G.place j) ν) (hG.mode j).2.1) 2) (sq_nonneg _) (sq_nonneg _)
  choose μ hμ using hex
  refine ⟨fun ν => ∑ j, μ ν j, fun ν => ?_⟩
  have h3 := expect_sum_sq_le (univ : Finset (ChainOrders b)) univ
    (fun j o => (H ν j).value b ((chainOfOrders o).row 0) - μ ν j)
    (fun j => (G.dis j).deviation b) hρ (fun j _ => Real.sqrt_nonneg _) (fun j _ => hμ ν j)
  have h4 : (G.expand c P R χ u (2 * A) n base fun ν => ∑ j, μ ν j).centralError b c ν.succ =
      𝔼 o : ChainOrders b, (∑ j, ((H ν j).value b ((chainOfOrders o).row 0) - μ ν j))^2 := by
    unfold FactorFields.centralError
    refine expect_congr rfl fun o _ => ?_
    rw [sum_sub_distrib]
    change ((∑ j, (H ν j).value b ((chainOfOrders o).row 0)) - (∑ j, μ ν j) - 0 * _)^2 = _
    rw [zero_mul, sub_zero]
  rw [h4]
  refine h3.trans (pow_le_pow_left₀ (mul_nonneg hρ (sum_nonneg fun _ _ => Real.sqrt_nonneg _))
    (mul_le_mul_of_nonneg_left hG.dis_deviation hρ) 2)

end

end WindowLong
