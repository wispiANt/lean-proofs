module

public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Joined.Designation
public import Joined.PairsInclusion

@[expose] public section

open Finset LastTools

namespace Window.Pairs

noncomputable section

private theorem tilted_log_derivative {α : Type*} [DecidableEq α]
    (M : Finset α) (n : ℕ) (hn : n ≤ M.card) (w z : α → ℝ)
    (hw : ∀ x ∈ M, 0 < w x) (t : ℝ) :
    HasDerivAt (fun s => Real.log (es M (fun x => w x * Real.exp (s * z x)) n))
      (∑ x ∈ M, z x * wincl M (fun i => w i * Real.exp (t * z i)) n {x}) t := by
  let v (s : ℝ) (x : α) := w x * Real.exp (s * z x)
  let Z (A : Finset α) := ∑ x ∈ A, z x
  have hprod (s : ℝ) (A : Finset α) :
      ∏ x ∈ A, v s x = (∏ x ∈ A, w x) * Real.exp (s * Z A) := by
    simp only [v, prod_mul_distrib, Z, mul_sum, Real.exp_sum]
  have hder :
      HasDerivAt (fun s => es M (v s) n)
        (∑ A ∈ M.powersetCard n, (∏ x ∈ A, v t x) * Z A) t := by
    unfold es
    simp_rw [hprod]
    apply HasDerivAt.fun_sum
    intro A _
    convert (((hasDerivAt_id t).mul_const (Z A)).exp.const_mul (∏ x ∈ A, w x)) using 1 <;> try rfl
    change (∏ x ∈ A, w x) * Real.exp (t * Z A) * Z A =
      (∏ x ∈ A, w x) * (Real.exp (t * Z A) * (1 * Z A))
    ring
  have hp : 0 < es M (v t) n :=
    es_pos (fun x hx => mul_pos (hw x hx) (Real.exp_pos _)) hn
  have hwm :
      wmean M (v t) n Z = ∑ x ∈ M, z x * wincl M (v t) n {x} := by
    have he (A : Finset α) (hA : A ⊆ M) :
        Z A = ∑ x ∈ M, z x * (if {x} ⊆ A then 1 else 0) := by
      simp only [Z, singleton_subset_iff, mul_ite, mul_one, mul_zero, sum_ite_mem, inter_eq_right.mpr hA]
    calc
      wmean M (v t) n Z =
          wmean M (v t) n (fun A => ∑ x ∈ M, z x * (if {x} ⊆ A then 1 else 0)) := by
        unfold wmean
        congr 1
        exact sum_congr rfl (fun A hA => congrArg _ (he A (mem_powersetCard.mp hA).1))
      _ = _ := by simp only [wmean_sum, wmean_mul_const, wincl]
  rw [← hwm]
  exact hder.log hp.ne'

private theorem exp_lipschitz_at_zero (x C : ℝ) (h : |x| ≤ C) :
    |Real.exp x - 1| ≤ Real.exp C * |x| := by
  have hc : 0 ≤ C := (abs_nonneg x).trans h
  have hm := (convex_Icc (-C) C).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := Real.exp) (f' := Real.exp)
    (fun y _ => (Real.hasDerivAt_exp y).hasDerivWithinAt)
    (fun y hy => by rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]; exact Real.exp_le_exp.mpr hy.2)
    (show (0 : ℝ) ∈ Set.Icc (-C) C from ⟨by linarith, hc⟩)
    (show x ∈ Set.Icc (-C) C from abs_le.mp h)
  simpa only [Real.norm_eq_abs, Real.exp_zero, sub_zero] using hm

private theorem tilted_weight_norm {α : Type*} (M : Finset α)
    (w z : α → ℝ) (R L s : ℝ) (hR : 0 ≤ R) (hs : |s| ≤ R)
    (_hL : 0 ≤ L) (hz : ∀ x ∈ M, |z x| ≤ L) :
    Real.sqrt (∑ x ∈ M, (w x * Real.exp (s * z x) - 1) ^ 2) ≤
      2 * Real.exp (R * L) *
        (Real.sqrt (∑ x ∈ M, (w x - 1) ^ 2) + R * Real.sqrt (∑ x ∈ M, z x ^ 2)) := by
  let E := Real.exp (R * L)
  let W := Real.sqrt (∑ x ∈ M, (w x - 1) ^ 2)
  let Z := Real.sqrt (∑ x ∈ M, z x ^ 2)
  have hpoint (x : α) (hx : x ∈ M) :
      |w x * Real.exp (s * z x) - 1| ≤ E * (|w x - 1| + R * |z x|) := by
    have hx' : |s * z x| ≤ R * L := by
      rw [abs_mul]
      exact mul_le_mul hs (hz x hx) (abs_nonneg _) hR
    have hxexp : Real.exp (s * z x) ≤ E :=
      Real.exp_le_exp.mpr ((le_abs_self _).trans hx')
    calc
      _ = |(w x - 1) * Real.exp (s * z x) + (Real.exp (s * z x) - 1)| := by congr 1; ring
      _ ≤ |(w x - 1) * Real.exp (s * z x)| + |Real.exp (s * z x) - 1| := abs_add_le _ _
      _ ≤ |w x - 1| * E + E * |s * z x| := by
        rw [abs_mul, abs_of_pos (Real.exp_pos _)]
        exact add_le_add (mul_le_mul_of_nonneg_left hxexp (abs_nonneg _))
          (exp_lipschitz_at_zero _ _ hx')
      _ ≤ _ := by
        rw [mul_add, mul_comm E |w x - 1|, abs_mul]
        gcongr
  have hsum : (∑ x ∈ M, (w x * Real.exp (s * z x) - 1) ^ 2) ≤
      2 * E ^ 2 * ((∑ x ∈ M, (w x - 1) ^ 2) + R ^ 2 * ∑ x ∈ M, z x ^ 2) := by
    rw [mul_add, mul_sum, ← mul_assoc, mul_sum, ← sum_add_distrib]
    apply sum_le_sum
    intro x hx
    have habs := hpoint x hx
    have hsq := pow_le_pow_left₀ (abs_nonneg _) habs (2 : ℕ)
    rw [sq_abs] at hsq
    refine hsq.trans ?_
    have h₁ : |w x - 1| ^ 2 = (w x - 1) ^ 2 := sq_abs _
    have h₂ : |z x| ^ 2 = z x ^ 2 := sq_abs _
    nlinarith [mul_nonneg (sq_nonneg E) (sq_nonneg (|w x - 1| - R * |z x|)),
      congrArg (fun t : ℝ => E ^ 2 * t) h₁,
      congrArg (fun t : ℝ => E ^ 2 * R ^ 2 * t) h₂]
  change _ ≤ 2 * E * (W + R * Z)
  apply (Real.sqrt_le_iff).2
  have hW : 0 ≤ W := Real.sqrt_nonneg _
  have hZ : 0 ≤ Z := Real.sqrt_nonneg _
  have hE : 0 < E := Real.exp_pos _
  refine ⟨by positivity, hsum.trans ?_⟩
  rw [← Real.sq_sqrt (sum_nonneg fun x _ => sq_nonneg (w x - 1)),
      ← Real.sq_sqrt (sum_nonneg fun x _ => sq_nonneg (z x))]
  change 2 * E ^ 2 * (W ^ 2 + R ^ 2 * Z ^ 2) ≤ (2 * E * (W + R * Z)) ^ 2
  nlinarith [mul_nonneg (sq_nonneg E) (mul_nonneg hW (mul_nonneg hR hZ)),
    sq_nonneg (E * W), sq_nonneg (E * R * Z)]

/-- The marked subset in §31.4a has a two-sided log moment bound with
an explicit constant. The sampling fraction is valid up to the full
population and the weights need only have a common positive floor. -/
theorem designation_marked_log_mgf {α : Type*} [DecidableEq α]
    (M : Finset α) (n : ℕ) (hn : n + 1 ≤ M.card)
    (w z : α → ℝ) (b R L : ℝ) (hb : 0 < b) (hR : 0 ≤ R) (hL : 0 ≤ L)
    (hw : ∀ x ∈ M, b ≤ w x) (hz : ∑ x ∈ M, z x = 0)
    (hbound : ∀ x ∈ M, |z x| ≤ L) (s : ℝ) (hs : |s| ≤ R) :
    let E := Real.exp (R * L)
    let Z := Real.sqrt (∑ x ∈ M, z x ^ 2)
    let W := Real.sqrt (∑ x ∈ M, (w x - 1) ^ 2)
    |Real.log (es M (fun x => w x * Real.exp (s * z x)) (n + 1)) -
      Real.log (es M w (n + 1))| ≤
      (4 * (((n : ℝ) + 1) / (((M.card : ℝ) - n) * (b / E))) * E *
        Z * (W + R * Z)) * |s| := by
  let v (t : ℝ) (x : α) := w x * Real.exp (t * z x)
  let E := Real.exp (R * L)
  let Z := Real.sqrt (∑ x ∈ M, z x ^ 2)
  let W := Real.sqrt (∑ x ∈ M, (w x - 1) ^ 2)
  let K := ((n : ℝ) + 1) / (((M.card : ℝ) - n) * (b / E))
  let C := (4 * K * E * Z * (W + R * Z))
  have hE : 0 < E := Real.exp_pos _
  have hbE : 0 < b / E := div_pos hb hE
  have hm : 0 < (M.card : ℝ) - n := by
    exact sub_pos.mpr (by exact_mod_cast (show n < M.card by omega))
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have hZ : 0 ≤ Z := Real.sqrt_nonneg _
  have hfloor (t : ℝ) (ht : |t| ≤ R) (x : α) (hx : x ∈ M) : b / E ≤ v t x := by
    have ht' : |t * z x| ≤ R * L := by
      rw [abs_mul]
      exact mul_le_mul ht (hbound x hx) (abs_nonneg _) hR
    have he : Real.exp (-(R * L)) ≤ Real.exp (t * z x) :=
      Real.exp_le_exp.mpr (abs_le.mp ht').1
    rw [div_eq_mul_inv, ← Real.exp_neg]
    exact mul_le_mul (hw x hx) he (Real.exp_pos _).le (hb.le.trans (hw x hx))
  have hdiff (t : ℝ) (ht : |t| ≤ R) (x : α) (hx : x ∈ M) (y : α) (hy : y ∈ M) :
      |wincl M (v t) (n + 1) {x} - wincl M (v t) (n + 1) {y}| ≤
        K * |v t x - v t y| := by
    by_cases hxy : x = y
    · simp [hxy]
    have hw' (i : α) (hi : i ∈ M) : 0 ≤ v t i := hbE.le.trans (hfloor t ht i hi)
    have hp : 0 < es M (v t) (n + 1) :=
      es_pos (fun i hi => hbE.trans_le (hfloor t ht i hi)) hn
    have hsub : (M.erase x).erase y ⊆ M := (erase_subset _ _).trans (erase_subset _ _)
    rw [inclusion_difference (v t) M n x y hx hy hxy, abs_div, abs_mul,
      abs_of_nonneg (es_nonneg (fun i hi => hw' i (hsub hi)) n), abs_of_pos hp,
      mul_div_assoc, mul_comm K]
    exact mul_le_mul_of_nonneg_left
      (inclusion_extension_factor (v t) M _ n hsub hn (b / E) hbE (hfloor t ht)) (abs_nonneg _)
  have hder (t : ℝ) :
      HasDerivAt (fun u => Real.log (es M (v u) (n + 1)))
        (∑ x ∈ M, z x * wincl M (v t) (n + 1) {x}) t :=
    tilted_log_derivative M (n + 1) hn w z (fun x hx => hb.trans_le (hw x hx)) t
  have hderbound (t : ℝ) (ht : |t| ≤ R) :
      |∑ x ∈ M, z x * wincl M (v t) (n + 1) {x}| ≤ C := by
    refine (designation_centered_bound M z (v t) _ K hK hz (hdiff t ht)).trans ?_
    have h := tilted_weight_norm M w z R L t hR ht hL hbound
    change 2 * K * Z * _ ≤ C
    calc
      _ ≤ 2 * K * Z * (2 * E * (W + R * Z)) :=
        mul_le_mul_of_nonneg_left h (by positivity)
      _ = C := by dsimp [C]; ring
  have hmv := (convex_Icc (-R) R).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun t _ => (hder t).hasDerivWithinAt)
    (fun t ht => by rw [Real.norm_eq_abs]; exact hderbound t (abs_le.mpr ht))
    (show (0 : ℝ) ∈ Set.Icc (-R) R from ⟨by linarith, hR⟩)
    (show s ∈ Set.Icc (-R) R from abs_le.mp hs)
  simpa only [v, zero_mul, Real.exp_zero, mul_one, Real.norm_eq_abs, sub_zero] using hmv

end
end Window.Pairs
