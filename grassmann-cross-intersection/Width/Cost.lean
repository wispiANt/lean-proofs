module

public import Width.Chords
public import Mathlib.Algebra.Ring.GeomSum

@[expose] public section

noncomputable section
open Finset Real FT
namespace Width
variable {q : ℝ} {d n r : ℕ}

lemma prod_linear (d : ℕ) (f g : ℕ → ℝ) (hp : ∀ i < d, 0 ≤ f i)
    (hg : ∀ i < d, 0 ≤ g i) (h : ∀ i < d, 1-g i ≤ f i) :
    1 - ∑ i ∈ range d, g i ≤ ∏ i ∈ range d, f i := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [sum_range_succ,prod_range_succ]
    have hl (i : ℕ) (hi : i < d) := Nat.lt_succ_of_lt hi
    have hh := ih (fun i hi => hp i (hl i hi)) (fun i hi => hg i (hl i hi))
      (fun i hi => h i (hl i hi))
    have pp := prod_nonneg (s := range d) (f := f) fun i hi => hp i (hl i (mem_range.mp hi))
    rcases le_total (g d) 1 with hd|hd
    · have hs := sum_nonneg (s := range d) (f := g) fun i hi => hg i (hl i (mem_range.mp hi))
      linarith only [mul_le_mul_of_nonneg_left (h d (by omega)) pp,
        mul_le_mul_of_nonneg_right hh (sub_nonneg.mpr hd),mul_nonneg hs (hg d (by omega))]
    · have hs := sum_nonneg (s := range d) (f := g) fun i hi => hg i (hl i (mem_range.mp hi))
      linarith [mul_nonneg pp (hp d (by omega))]

lemma mass_prod (hq : 1 < q) {x y : ℝ} (_hy : ↑d ≤ y) :
    mass q d y x = ∏ i ∈ range d, (q^x-q^i)/(q^y-q^i) := by
  rw [mass,B,B,← prod_div_distrib]
  refine prod_congr rfl fun i hi => ?_
  have h : 0 < q := by linarith
  rw [div_div_div_cancel_right₀ (qnum_pos hq (Nat.succ_pos i)).ne',bracket,bracket,
    div_div_div_cancel_right₀ (by linarith),rpow_sub h,rpow_sub h,rpow_natCast,
    div_sub_one (by positivity),div_sub_one (by positivity),
    div_div_div_cancel_right₀ (by positivity)]

lemma mass_nat (hq : 1 < q) (hn : d ≤ n) (k : ℕ) :
    mass q d n k = ∏ i ∈ range d, (q^k-q^i)/(q^n-q^i) := by
  rw [mass_prod hq (by exact_mod_cast hn : (d:ℝ) ≤ n)]
  simp only [rpow_natCast]

lemma geom_cost (hq : 2 ≤ q) (hd : 2 ≤ d) (hr : 3 ≤ r) (hn : n = r*d)
    (good : 3 ≤ d ∨ 4 ≤ r ∨ 3 ≤ q) :
    5 * (∑ i ∈ range d, q^i) ≤ q^(n-r) := by
  have hq1 : 1 < q := by linarith
  by_cases h : 3 ≤ d
  · have he : d+3 ≤ n-r := by apply Nat.le_sub_of_add_le; nlinarith
    have hg := geom_sum_mul q d
    have hp := sum_nonneg (s := range d) (f := fun i => q^i) fun i _ => pow_nonneg (by linarith) i
    refine le_trans ?_ (pow_le_pow_right₀ hq1.le he)
    rw [pow_add]
    have ht : 5 ≤ q^3 := by linarith [pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2) hq 3]
    linarith [mul_le_mul_of_nonneg_left ht (pow_nonneg (by linarith : 0 ≤ q) d),mul_nonneg hp (sub_nonneg.mpr hq)]
  have hd' : d = 2 := by omega
  subst d
  rw [sum_range_succ,sum_range_succ,sum_range_zero,pow_zero,pow_one,zero_add]
  rcases good with h'|h'|h'
  · omega
  · refine le_trans ?_ (pow_le_pow_right₀ hq1.le (show 4 ≤ n-r by omega))
    have ht := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2) hq 3
    nlinarith [mul_le_mul_of_nonneg_left ht (by linarith : 0 ≤ q)]
  · refine le_trans ?_ (pow_le_pow_right₀ hq1.le (show 3 ≤ n-r by omega))
    nlinarith [mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 3) h' 2)
      (by linarith : 0 ≤ q)]

lemma cost (hq : 2 ≤ q) (hd : 2 ≤ d) (hr : 3 ≤ r) (hn : n = r*d)
    (good : 3 ≤ d ∨ 4 ≤ r ∨ 3 ≤ q) :
    4/5 / q^n ≤ mass q d n (↑(n-r:ℕ)) := by
  have hq1 : 1 < q := by linarith
  have hp : 0 < q := by linarith
  have hnr : d ≤ n-r := by apply Nat.le_sub_of_add_le; nlinarith
  rw [mass_nat hq1 (by omega)]
  let g := fun i : ℕ => q^i / q^(n-r)
  have hg (i : ℕ) (_ : i < d) : 0 ≤ g i := by unfold g; positivity
  have hf (i : ℕ) (hi : i < d) : 0 ≤ 1 - g i :=
    sub_nonneg.mpr ((div_le_one (by positivity)).mpr (pow_le_pow_right₀ hq1.le (by omega)))
  have hh := prod_linear d (fun i => 1-g i) g hf hg (fun _ _ => le_rfl)
  have hs : (4:ℝ)/5 ≤ 1 - ∑ i ∈ range d, g i := by
    unfold g
    simp only [div_eq_mul_inv, ← sum_mul]
    rw [← div_eq_mul_inv (∑ i ∈ range d, q^i)]
    have h := (div_le_iff₀ (by positivity : 0 < q^(n-r))).mpr
      (show ∑ i ∈ range d, q^i ≤ 1/5 * q^(n-r) by linarith [geom_cost hq hd hr hn good])
    linarith
  refine le_trans (div_le_div_of_nonneg_right (hs.trans hh) (by positivity)) ?_
  have he : q^n = (∏ _i ∈ range d, q^r) := by rw [prod_const,card_range,← pow_mul,← hn]
  conv_lhs => rw [he,← prod_div_distrib]
  refine prod_le_prod₀ (fun i hi => div_nonneg (hf i (mem_range.mp hi)) (by positivity)) ?_
  intro i hi
  have hi' := mem_range.mp hi
  have hl := pow_lt_pow_right₀ hq1 (show i < n-r by omega)
  have hl' := pow_lt_pow_right₀ hq1 (show i < n by omega)
  unfold g
  rw [one_sub_div (by positivity),div_div]
  have e : q^(n-r)*q^r = q^n := by rw [← pow_add,Nat.sub_add_cancel (by omega)]
  rw [e]
  exact div_le_div_of_nonneg_left (sub_nonneg.mpr hl.le) (sub_pos.mpr hl')
    (sub_le_self _ (by positivity))

/-- The product in the definition used by Shimizu and Tokushige. -/
lemma gaussian_real (hq : 1 < q) (d : ℕ) (x : ℝ) :
    B q d x = ∏ i ∈ range d, (q^x-q^i)/(q^d-q^i) := by
  have e := mass_prod (x := x) hq (le_refl (d:ℝ))
  rwa [mass,diag hq,div_one,rpow_natCast] at e

end Width
