module

public import TailUniform

@[expose] public section

/-! Uniform majorant for the ordinary early one-intersection terms.
The same sequence works on both sides of the join and for every rank ≥ 29929. -/
open Set Real
noncomputable section
namespace TwoColours.Tail

private def ordinaryD (j : ℕ) : ℝ :=
  if j = 0 then 0.20005 else if j < 3 then 0.0115 else 0.04914 * (1/2)^j

private lemma ordinary_sum {n : ℕ} (hn : 3 ≤ n) :
    (∑ j ∈ Finset.range n, ordinaryD j) ≤ 0.2354 := by
  have h : ∑ j ∈ Finset.range (n-3), (1/2:ℝ)^j ≤ 2 := by
    linarith only [geom_sum_mul (1/2:ℝ) (n-3),pow_nonneg (by norm_num : (0:ℝ) ≤ 1/2) (n-3)]
  rw [← Finset.sum_range_add_sum_Ico _ hn,Finset.sum_Ico_eq_sum_range]
  have h0 : ∑ j ∈ Finset.range 3, ordinaryD j = 0.22305 := by
    norm_num [Finset.sum_range_succ,ordinaryD]
  have hd (j : ℕ) : ordinaryD (3+j) = 0.0061425 * (1/2)^j := by
    rw [ordinaryD,ite_eq_right (by omega),ite_eq_right (by omega),pow_add]
    ring
  simp only [h0,hd,← Finset.mul_sum]
  linarith

private lemma small_moment {y : ℝ} (hy : y ∈ Icc (0:ℝ) 0.00071) {j : ℕ} (hj : j ≠ 0) :
    Binomial.moment j y ≤ 0.00142 * (1/2)^j := by
  have h0 := hy.1
  refine (Binomial.moment_factorial j y).trans ((div_le_self (pow_nonneg h0 j)
    (by exact_mod_cast Nat.factorial_pos j)).trans ?_)
  have h : (2*y)^j ≤ 0.00142 := by
    have hh := pow_le_pow_of_le_one (show 0 ≤ 2*y by positivity)
      (by linarith [hy.2]) (show 1 ≤ j by omega)
    rw [pow_one] at hh
    linarith [hy.2]
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right h (by positivity))
  rw [← mul_pow,show 2*y*(1/2) = y by ring]

variable {r : ℕ} {C : Clock r} {L : ℝ} {dh dy m : ℝ → ℝ}

private lemma ordinary_bound (hr : 29929 ≤ r) (hl : 173 ≤ L)
    (s : SmoothClock C dh dy m) (u : Uniform C m L)
    {j : ℕ} (hj : j < r-1) {v : ℝ} (hv : v ∈ Ioo (0:ℝ) 1) :
    singleM C m j v ≤ ordinaryD j := by
  have hr' : (29929:ℝ) ≤ r := by exact_mod_cast hr
  have hL : 0 < L := by linarith
  have hp : (0:ℝ) < r := by linarith
  have ht : (r:ℝ)/↑(r-1:ℕ) ≤ 1.00004 := by
    rw [Nat.cast_sub (by omega : 1 ≤ r),Nat.cast_one,div_le_iff₀ (by linarith)]
    linarith
  have hb := s.scale_nn 1 hv
  have ha : 0 ≤ (r:ℝ)/↑(r-1:ℕ) := by positivity
  refine (s.singleM_moment hj hv).trans ?_
  change _ * Binomial.moment j (x C v) ≤ _
  rcases lt_or_ge v (1/2) with hv'|hv'
  · obtain ⟨hb',hx,_⟩ := u.left v ⟨hv.1,hv'⟩
    by_cases h : j < 3
    · refine (mul_le_of_le_one_right (mul_nonneg ha hb) (Binomial.moment_one j _)).trans ?_
      refine (mul_le_mul ht hb' hb (by norm_num)).trans ?_
      have h1 : 1.00004*(2/(L+1)) ≤ 0.0115 := by
        rw [← mul_div_assoc,div_le_iff₀ (by positivity)]; linarith
      unfold ordinaryD
      split
      · linarith
      · exact h1
    rw [ordinaryD,ite_eq_right (by omega),ite_eq_right h]
    refine (mul_le_mul_of_nonneg_left (Binomial.moment_exp _ _) (mul_nonneg ha hb)).trans ?_
    rw [one_div,inv_pow,← div_eq_mul_inv,← mul_div_assoc,mul_assoc]
    apply div_le_div_of_nonneg_right _ (by positivity)
    refine (mul_le_mul ht hx (mul_nonneg hb (exp_pos _).le) (by norm_num)).trans ?_
    rw [← mul_div_assoc,div_le_iff₀ hL]
    linarith
  · obtain ⟨hb',_,hx,_⟩ := u.right v ⟨hv',hv.2⟩
    have h1 : (r:ℝ)/↑(r-1:ℕ) * scaleB C m 1 v ≤ 0.20005 := by
      refine (mul_le_mul ht hb' hb (by norm_num)).trans ?_
      have h9 : 9/(r:ℝ) ≤ 0.00031 := by rw [div_le_iff₀ hp]; linarith
      linarith
    rw [ordinaryD]
    split
    · exact (mul_le_of_le_one_right (mul_nonneg ha hb) (Binomial.moment_one j _)).trans h1
    next hj0 =>
      have h0 : 0 ≤ x C v := mul_nonneg (Nat.cast_nonneg _) (eta_nn C hv)
      have hx' : x C v ≤ 0.00071 := hx.trans (by rw [div_le_iff₀ hp]; linarith)
      refine (mul_le_mul_of_nonneg_left (small_moment ⟨h0,hx'⟩ hj0) (mul_nonneg ha hb)).trans ?_
      refine (mul_le_mul_of_nonneg_right h1 (by positivity)).trans ?_
      rw [← mul_assoc]
      split
      · linarith only [pow_le_one₀ (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num) (n := j)]
      · exact mul_le_mul_of_nonneg_right (by norm_num) (by positivity)

theorem ordinary (hr : 29929 ≤ r) (hl : 173 ≤ L) (_he : L^2 = r)
    (s : SmoothClock C dh dy m) (u : Uniform C m L) :
    ∃ D : ℕ → ℝ, (∀ j < r-1, 0 ≤ D j ∧ ∀ v ∈ Ioo (0:ℝ) 1, singleM C m j v ≤ D j) ∧
      (∑ j ∈ Finset.range (r-1), D j) ≤ 0.2354 := by
  refine ⟨ordinaryD,?_,ordinary_sum (by omega)⟩
  intro j hj
  refine ⟨?_,fun _ hv => ordinary_bound hr hl s u hj hv⟩
  unfold ordinaryD
  split_ifs <;> positivity

end TwoColours.Tail
