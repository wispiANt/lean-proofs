module

public import Mathlib.Algebra.Order.Round
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.Tactic

@[expose] public section

/-! Lemma 45, steps (4) and (5): the distance of the scores to the integers from the distances of the differences, and the characteristic
function of a sum of independent swaps. -/
open Finset

namespace Last.Sc

/-- the squared distance to the nearest integer -/
noncomputable def dz (x : ℝ) : ℝ := (x - round x) ^ 2

theorem dz_nonneg (x : ℝ) : 0 ≤ dz x := sq_nonneg _

theorem dz_le (x : ℝ) (z : ℤ) : dz x ≤ (x - z) ^ 2 := by unfold dz; rw [← sq_abs, ← sq_abs (x - z)]; exact pow_le_pow_left₀ (abs_nonneg _) (round_le x z) 2

theorem dz_le_sq (x : ℝ) : dz x ≤ x ^ 2 := by simpa using dz_le x 0

theorem dz_add (x y : ℝ) : dz (x + y) ≤ 2 * dz x + 2 * y ^ 2 := by
  refine (dz_le (x + y) (round x)).trans ?_
  unfold dz; nlinarith [sq_nonneg (x - round x - y)]

theorem dz_small {x : ℝ} (h : |x| ≤ 1 / 2) : dz x = x ^ 2 := by
  refine le_antisymm (dz_le_sq x) ?_
  unfold dz
  rcases eq_or_ne (round x) 0 with h0 | h0
  · rw [h0]; simp
  · have h1 : (1 : ℝ) ≤ |(round x : ℝ)| := by exact_mod_cast Int.one_le_abs h0
    have h2 := abs_sub_abs_le_abs_sub (round x : ℝ) x
    rw [abs_sub_comm] at h2
    rw [← sq_abs, ← sq_abs (x - _)]
    exact pow_le_pow_left₀ (abs_nonneg _) (by linarith) 2

variable {α : Type*} [DecidableEq α]

/-- **Lemma 45, step (5)** with explicit constants, for one side `M` with centred scores of square sum `q ≤ |M|/32`. -/
theorem dz_of_pairs {M : Finset α} (hM : M.Nonempty) {c : α → ℝ} {q D : ℝ} (hc : ∑ x ∈ M, c x = 0) (hq : ∑ x ∈ M, c x ^ 2 = q) (h32 : 32 * q ≤ M.card)
    (hD : ∑ x ∈ M, ∑ y ∈ M, dz (c x - c y) ≤ M.card * D) : ∑ x ∈ M, dz (c x) ≤ 4 * D + 96 * q ^ 2 / M.card := by
  have M0 : (0 : ℝ) < M.card := by exact_mod_cast hM.card_pos
  set G := M.filter fun x => |c x| ≤ 1 / 4 with hG
  set B := M.filter fun x => ¬|c x| ≤ 1 / 4 with hB
  have sp : ∀ f : α → ℝ, ∑ x ∈ G, f x + ∑ x ∈ B, f x = ∑ x ∈ M, f x := fun f => sum_filter_add_sum_filter_not M _ f
  have big : ∀ x ∈ B, |c x| ≤ 4 * c x ^ 2 ∧ 1 ≤ 16 * c x ^ 2 := fun x hx => by
    have h1 := not_le.mp (mem_filter.mp hx).2
    rw [← sq_abs]; constructor <;> nlinarith
  have small : ∀ x ∈ G, |c x| ≤ 1 / 4 := fun x hx => (mem_filter.mp hx).2
  set a := ∑ x ∈ G, c x ^ 2
  have a0 : 0 ≤ a := sum_nonneg fun _ _ => sq_nonneg _
  have qB : ∑ x ∈ B, c x ^ 2 ≤ q := by have := sp fun x => c x ^ 2; rw [hq] at this; linarith
  have cB : (B.card : ℝ) ≤ 16 * q := by
    calc (B.card : ℝ) = ∑ x ∈ B, (1 : ℝ) := by simp
      _ ≤ ∑ x ∈ B, 16 * c x ^ 2 := sum_le_sum fun x hx => (big x hx).2
      _ ≤ _ := by rw [← mul_sum]; linarith
  have cGB : (G.card : ℝ) + B.card = M.card := by have := sp fun _ => (1 : ℝ); simpa using this
  set s := ∑ x ∈ G, c x
  have hs : s ^ 2 ≤ 16 * q ^ 2 := by
    have h1 : |s| ≤ 4 * q := by
      have h2 := sp c
      rw [hc] at h2
      rw [show s = -∑ x ∈ B, c x by linarith, abs_neg]
      refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun x hx => (big x hx).1).trans ?_)
      rw [← mul_sum]; linarith
    rw [← sq_abs]
    calc |s| ^ 2 ≤ (4 * q) ^ 2 := by gcongr
      _ = _ := by ring
  set T := ∑ x ∈ G, ∑ y ∈ G, dz (c x - c y)
  set T' := ∑ x ∈ B, ∑ y ∈ G, dz (c x - c y)
  have T0' : 0 ≤ T' := sum_nonneg fun _ _ => sum_nonneg fun _ _ => dz_nonneg _
  have hT : T + T' ≤ M.card * D := by
    refine le_trans ?_ hD
    rw [← sp]
    refine add_le_add ?_ ?_ <;>
    exact sum_le_sum fun x _ => sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => dz_nonneg _
  have hTG : T = 2 * G.card * a - 2 * s ^ 2 := by
    have h1 : T = ∑ x ∈ G, ∑ y ∈ G, (c x ^ 2 + c y ^ 2 - 2 * (c x * c y)) := sum_congr rfl fun x hx => sum_congr rfl fun y hy => by
      rw [dz_small ((abs_sub _ _).trans (by linarith [small x hx, small y hy]))]; ring
    rw [h1]
    simp only [sum_sub_distrib, sum_add_distrib, sum_const, nsmul_eq_mul, ← mul_sum]
    rw [← sum_mul]; ring
  have hb : G.card * ∑ x ∈ B, dz (c x) ≤ 2 * T' + 2 * B.card * a := by
    have h1 : ∀ x ∈ B, G.card * dz (c x) ≤ 2 * ∑ y ∈ G, dz (c x - c y) + 2 * a := fun x _ => by
      rw [← nsmul_eq_mul, ← sum_const, mul_sum, mul_sum, ← sum_add_distrib]
      refine sum_le_sum fun y _ => ?_
      have := dz_add (c x - c y) (c y)
      rwa [sub_add_cancel] at this
    rw [mul_sum]
    refine (sum_le_sum h1).trans_eq ?_
    rw [sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul]; ring
  have ha : ∑ x ∈ G, dz (c x) ≤ a := sum_le_sum fun x _ => dz_le_sq _
  have Ba : (B.card : ℝ) * a ≤ G.card * a := mul_le_mul_of_nonneg_right (by linarith) a0
  have b0 : 0 ≤ ∑ x ∈ B, dz (c x) := sum_nonneg fun _ _ => dz_nonneg _
  rw [← sp, ← sub_nonneg]
  have T0 : 0 ≤ T := sum_nonneg fun _ _ => sum_nonneg fun _ _ => dz_nonneg _
  have e : (G.card : ℝ) * (a + ∑ x ∈ B, dz (c x)) ≤ 2 * (M.card * D) + 48 * q ^ 2 := by rw [mul_add]; linarith
  have e2 : (M.card : ℝ) * (a + ∑ x ∈ B, dz (c x)) ≤ 2 * (G.card * (a + ∑ x ∈ B, dz (c x))) := by
    rw [← mul_assoc]; gcongr; linarith
  have e3 : a + ∑ x ∈ B, dz (c x) ≤ (4 * (M.card * D) + 96 * q ^ 2) / M.card := by rw [le_div_iff₀ M0]; linarith
  have e4 : (4 * (M.card * D) + 96 * q ^ 2) / M.card = 4 * D + 96 * q ^ 2 / M.card := by field_simp
  linarith

/-! ### independent swaps -/

theorem cos_dz (a : ℝ) : Real.cos (2 * Real.pi * a) ≤ 1 - 8 * dz a := by
  have h1 : Real.cos (2 * Real.pi * a) = Real.cos (2 * (Real.pi * (a - round a))) := by
    rw [← Real.cos_sub_int_mul_two_pi _ (round a)]; congr 1; ring
  have h2 : |Real.pi * (a - round a)| ≤ Real.pi / 2 := by
    rw [abs_mul, abs_of_pos Real.pi_pos]
    have := abs_sub_round a
    nlinarith [Real.pi_pos]
  have h3 := Real.mul_abs_le_abs_sin h2
  rw [abs_mul, abs_of_pos Real.pi_pos] at h3
  have h4 : 2 / Real.pi * (Real.pi * |a - round a|) = 2 * |a - round a| := by field_simp
  rw [h4] at h3
  have h5 := pow_le_pow_left₀ (by positivity) h3 2
  rw [sq_abs, mul_pow, sq_abs] at h5
  have h6 := Real.cos_sq' (Real.pi * (a - round a))
  rw [h1, Real.cos_two_mul]; unfold dz; linarith

/-- the phase `e^{2πi a}` -/
noncomputable def ph (a : ℝ) : ℂ := Complex.exp ((2 * Real.pi * a : ℝ) * Complex.I)

theorem ph_add (a b : ℝ) : ph (a + b) = ph a * ph b := by unfold ph; rw [← Complex.exp_add]; congr 1; push_cast; ring

theorem ph_re (a : ℝ) : (ph a).re = Real.cos (2 * Real.pi * a) := Complex.exp_ofReal_mul_I_re _

theorem ph_im (a : ℝ) : (ph a).im = Real.sin (2 * Real.pi * a) := Complex.exp_ofReal_mul_I_im _

theorem ph_sum {ι : Type*} (s : Finset ι) (a : ι → ℝ) : ph (∑ i ∈ s, a i) = ∏ i ∈ s, ph (a i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [ph]
  | insert i s hi ih => rw [sum_insert hi, prod_insert hi, ph_add, ih]

/-- one swap with probability `p` -/
theorem one_swap {p : ℝ} (p0 : 0 ≤ p) (p1 : p ≤ 1 / 2) (a : ℝ) : ‖(p : ℂ) * ph a + ((1 - p : ℝ) : ℂ)‖ ≤ Real.exp (-(4 * p * dz a)) := by
  have h1 : ‖(p : ℂ) * ph a + ((1 - p : ℝ) : ℂ)‖ ^ 2 = 1 - 2 * p * (1 - p) * (1 - Real.cos (2 * Real.pi * a)) := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp only [Complex.add_re, Complex.add_im, Complex.re_ofReal_mul, Complex.im_ofReal_mul, Complex.ofReal_re, Complex.ofReal_im, ph_re, ph_im]
    have := Real.sin_sq_add_cos_sq (2 * Real.pi * a)
    linear_combination p ^ 2 * this
  have h2 := cos_dz a
  have d0 := dz_nonneg a
  have h0 : 0 ≤ p * (2 * (1 - p)) := mul_nonneg p0 (by linarith)
  have h3 : p * (8 * dz a) ≤ 2 * p * (1 - p) * (1 - Real.cos (2 * Real.pi * a)) := by
    calc p * (8 * dz a) = p * 1 * (8 * dz a) := by ring
      _ ≤ p * (2 * (1 - p)) * (1 - Real.cos (2 * Real.pi * a)) := by gcongr <;> linarith
      _ = _ := by ring
  refine le_of_sq_le_sq ?_ (Real.exp_pos _).le
  rw [h1, ← Real.exp_nat_mul]
  have := Real.add_one_le_exp (((2 : ℕ) : ℝ) * -(4 * p * dz a))
  push_cast at this ⊢
  linarith

/-- the weight of a set of swaps -/
noncomputable def wt {ι : Type*} [Fintype ι] [DecidableEq ι] (p : ℝ) (A : Finset ι) : ℝ := p ^ A.card * (1 - p) ^ (univ \ A).card

theorem wt_nonneg {ι : Type*} [Fintype ι] [DecidableEq ι] {p : ℝ} (p0 : 0 ≤ p) (p1 : p ≤ 1 / 2) (A : Finset ι) : 0 ≤ wt p A := by
  have : 0 ≤ 1 - p := by linarith
  unfold wt; positivity

theorem wt_sum {ι : Type*} [Fintype ι] [DecidableEq ι] (p : ℝ) : ∑ A : Finset ι, wt p A = 1 := by
  have h := prod_add (fun _ : ι => p) (fun _ => 1 - p) univ
  rw [powerset_univ] at h
  simp only [prod_const, add_sub_cancel, one_pow] at h
  exact h.symm

/-- **Lemma 45, step (4)**: independent swaps with probability `p` and score changes `a_i` -/
theorem swaps_cos {ι : Type*} [Fintype ι] [DecidableEq ι] {p : ℝ} (p0 : 0 ≤ p) (p1 : p ≤ 1 / 2) (a : ι → ℝ) :
    ∑ A : Finset ι, wt p A * Real.cos (2 * Real.pi * ∑ i ∈ A, a i) ≤ Real.exp (-(4 * p * ∑ i, dz (a i))) := by
  have h := prod_add (fun i : ι => (p : ℂ) * ph (a i)) (fun _ => ((1 - p : ℝ) : ℂ)) univ
  rw [powerset_univ] at h
  have h1 : (∑ A : Finset ι, (∏ i ∈ A, (p : ℂ) * ph (a i)) * ∏ i ∈ univ \ A, ((1 - p : ℝ) : ℂ)).re = ∑ A : Finset ι, wt p A * Real.cos (2 * Real.pi * ∑ i ∈ A, a i) := by
    rw [Complex.re_sum]
    refine sum_congr rfl fun A _ => ?_
    rw [prod_mul_distrib, prod_const, prod_const, ← ph_sum, ← ph_re, ← Complex.re_ofReal_mul]
    congr 1; unfold wt; push_cast; ring
  rw [← h1, ← h]
  refine (Complex.re_le_norm _).trans ?_
  rw [norm_prod]
  refine (show _ ≤ ∏ i, Real.exp (-(4 * p * dz (a i))) from by gcongr with i; exact one_swap p0 p1 (a i)).trans_eq ?_
  rw [← Real.exp_sum, sum_neg_distrib, ← mul_sum]

end Last.Sc
