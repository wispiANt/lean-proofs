module
public import Mathlib

@[expose] public section
/-! Case analysis of the two cosine products in the first-level bound. -/
namespace FangHuang
open Finset Real

theorem cos_le_exp {v : ℝ} (hv : |v| ≤ π/2) : cos v ≤ exp (-(v^2/2)) := by
  wlog h0 : 0 ≤ v generalizing v
  · have := this (v := -v) (by rwa [abs_neg]) (by linarith)
    rwa [cos_neg, neg_sq] at this
  rw [abs_of_nonneg h0] at hv
  have hd (x : ℝ) : HasDerivAt (fun x => cos x * exp (x^2/2)) (exp (x^2/2) * (x * cos x - sin x)) x := by
    have : HasDerivAt (fun x => cos x * exp (x^2/2)) _ x :=
      (hasDerivAt_cos x).mul (((hasDerivAt_pow 2 x).div_const 2).exp)
    refine this.congr_deriv ?_
    push_cast; ring
  have m : AntitoneOn (fun x => cos x * exp (x^2/2)) (Set.Icc 0 (π/2)) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc _ _)
      (fun x _ => (hd x).continuousAt.continuousWithinAt)
      (fun x _ => (hd x).differentiableAt.differentiableWithinAt)
    intro x hx
    rw [interior_Icc] at hx
    rw [(hd x).deriv]
    have hc : 0 < cos x := cos_pos_of_mem_Ioo ⟨by linarith [hx.1], hx.2⟩
    have ht := le_tan hx.1.le hx.2
    rw [tan_eq_sin_div_cos, le_div_iff₀ hc] at ht
    exact mul_nonpos_of_nonneg_of_nonpos (exp_pos _).le (by linarith)
  have := m ⟨le_rfl, by positivity⟩ ⟨h0, hv⟩ h0
  simp only [cos_zero] at this
  norm_num at this
  rw [exp_neg, ← one_div, le_div_iff₀ (exp_pos _)]
  exact this

theorem prod_le_mean {ι : Type*} (s : Finset ι) (hs : 0 < s.card) (z : ι → ℝ)
    (hz : ∀ i ∈ s, 0 ≤ z i) : ∏ i ∈ s, z i ≤ ((∑ i ∈ s, z i) / s.card) ^ s.card := by
  have h := geom_mean_le_arith_mean s (fun _ => 1) z (by simp) (by simpa using hs) hz
  simp only [rpow_one, one_mul, sum_const, nsmul_eq_mul, mul_one] at h
  have hp : 0 ≤ ∏ i ∈ s, z i := prod_nonneg hz
  have := pow_le_pow_left₀ (rpow_nonneg hp _) h s.card
  rwa [rpow_inv_natCast_pow hp (by omega)] at this

section
variable {n : ℕ} (a : Fin n → ℝ)

/-- Coordinates above one half. -/
noncomputable def big : Finset (Fin n) := univ.filter fun i => 1/2 < a i
noncomputable def near (i : Fin n) : ℝ := if 1/2 < a i then 1 else 0
noncomputable def off : ℝ := ∑ i, (a i - near a i)^2
noncomputable def prodA : ℝ := ∏ i, cos (π * a i / 2)
noncomputable def prodB : ℝ := ∏ i, cos (π * a i)

variable (h0 : ∀ i, 0 ≤ a i) (h1 : ∀ i, a i ≤ 1)
include h0 h1

theorem half_cos_nonneg (i : Fin n) : 0 ≤ cos (π * a i / 2) := by
  have := pi_pos
  exact cos_nonneg_of_mem_Icc ⟨by nlinarith [h0 i, mul_nonneg this.le (h0 i)], by nlinarith [h1 i]⟩

theorem prodA_nonneg : 0 ≤ prodA a := prod_nonneg fun i _ => half_cos_nonneg a h0 h1 i

theorem prodA_exp : prodA a ≤ exp (-(π^2/8 * ∑ i, a i ^ 2)) := by
  have pp := pi_pos
  have : -(π^2/8 * ∑ i, a i ^ 2) = ∑ i, -((π * a i / 2)^2/2) := by
    rw [mul_sum, ← sum_neg_distrib]; exact sum_congr rfl fun i _ => by ring
  rw [this, exp_sum]
  refine prod_le_prod₀ (fun i _ => half_cos_nonneg a h0 h1 i) fun i _ => cos_le_exp ?_
  rw [abs_of_nonneg (by have := h0 i; positivity)]
  nlinarith [h1 i]

theorem prodB_split : ∃ c, 0 ≤ c ∧ c ≤ exp (-(π^2/2 * off a)) ∧
    prodB a = (-1)^(big a).card * c := by
  have pp := pi_pos
  have hr (i) : |π * (a i - near a i)| ≤ π/2 := by
    rw [abs_mul, abs_of_pos pp]
    have : |a i - near a i| ≤ 1/2 := by
      unfold near
      split
      · rw [abs_le]; constructor <;> linarith [h1 i]
      · rw [abs_le]; constructor <;> linarith [h0 i]
    nlinarith
  refine ⟨∏ i, cos (π * (a i - near a i)), prod_nonneg fun i _ => ?_, ?_, ?_⟩
  · have := abs_le.mp (hr i)
    exact cos_nonneg_of_mem_Icc ⟨this.1, this.2⟩
  · have : -(π^2/2 * off a) = ∑ i, -((π * (a i - near a i))^2/2) := by
      rw [off, mul_sum, ← sum_neg_distrib]; exact sum_congr rfl fun i _ => by ring
    rw [this, exp_sum]
    refine prod_le_prod₀ (fun i _ => ?_) fun i _ => cos_le_exp (hr i)
    have := abs_le.mp (hr i)
    exact cos_nonneg_of_mem_Icc ⟨this.1, this.2⟩
  · unfold prodB big
    rw [← prod_const, prod_filter, ← prod_mul_distrib]
    refine prod_congr rfl fun i _ => ?_
    unfold near
    split
    · rw [show π * (a i - 1) = π * a i - π by ring, cos_sub_pi]; ring
    · simp

theorem prodA_le (Q : Finset (Fin n)) : prodA a ≤ ∏ i ∈ Q, (π/2 * (1 - a i)) := by
  have pp := pi_pos
  have h2 (i) : cos (π * a i / 2) ≤ π/2 * (1 - a i) := by
    rw [show π * a i / 2 = π/2 - π/2 * (1 - a i) by ring, cos_pi_div_two_sub]
    exact sin_le (mul_nonneg (by positivity) (by linarith [h1 i]))
  calc prodA a = (∏ i ∈ Q, cos (π * a i / 2)) * ∏ i ∈ Qᶜ, cos (π * a i / 2) :=
        (prod_mul_prod_compl Q _).symm
    _ ≤ (∏ i ∈ Q, cos (π * a i / 2)) * 1 := by
        refine mul_le_mul_of_nonneg_left (prod_le_one₀ (fun i _ => half_cos_nonneg a h0 h1 i)
          fun i _ => cos_le_one _) (prod_nonneg fun i _ => half_cos_nonneg a h0 h1 i)
    _ ≤ _ := by
        rw [mul_one]
        exact prod_le_prod₀ (fun i _ => half_cos_nonneg a h0 h1 i) fun i _ => h2 i

theorem prodA_mean (Q : Finset (Fin n)) (hQ : 0 < Q.card) :
    prodA a ≤ (π/2 * ((Q.card - ∑ i ∈ Q, a i) / Q.card)) ^ Q.card := by
  refine (prodA_le a h0 h1 Q).trans ((prod_le_mean Q hQ _ fun i _ => ?_).trans (le_of_eq ?_))
  · exact mul_nonneg (by have := pi_pos; positivity) (by linarith [h1 i])
  · rw [← mul_sum, sum_sub_distrib]; simp [mul_div_assoc]

omit h0 h1 in
theorem off_eq : off a = ∑ i, a i ^ 2 - 2 * ∑ i ∈ big a, a i + (big a).card := by
  have : ((big a).card : ℝ) = ∑ i, near a i := by simp [big, near]
  rw [this, big, sum_filter, mul_sum, ← sum_sub_distrib, ← sum_add_distrib, off]
  refine sum_congr rfl fun i _ => ?_
  unfold near; split <;> ring

omit h0 h1 in
theorem big_sq_le : ∑ i ∈ big a, (1 - a i)^2 ≤ off a := by
  calc _ = ∑ i ∈ big a, (a i - near a i)^2 := by
        refine sum_congr rfl fun i hi => ?_
        rw [near, ite_eq_left (mem_filter.mp hi).2]; ring
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => sq_nonneg _

theorem prodA_sq (hQ : 0 < (big a).card) :
    prodA a ^ 2 ≤ (π^2/4 * (off a / (big a).card)) ^ (big a).card := by
  have h := prodA_le a h0 h1 (big a)
  have hA := prodA_nonneg a h0 h1
  calc prodA a ^ 2 ≤ (∏ i ∈ big a, (π/2 * (1 - a i)))^2 := pow_le_pow_left₀ hA h 2
    _ = ∏ i ∈ big a, (π^2/4 * (1 - a i)^2) := by
        rw [← prod_pow]; exact prod_congr rfl fun i _ => by ring
    _ ≤ _ := prod_le_mean _ hQ _ fun i _ => by positivity
    _ ≤ _ := by
        rw [← mul_sum, mul_div_assoc]
        gcongr
        exact big_sq_le a

omit h0 h1 in
/-- Lower bound for the distance to the cube through the number of large coordinates. -/
theorem off_lower (θ : ℝ) (hθ : 0 < θ) :
    (∑ i, a i ^ 2) * (1 - θ) + (big a).card * (1 - 1/θ) ≤ off a := by
  rw [off_eq]
  have sub : ∑ i ∈ big a, a i ^ 2 ≤ ∑ i, a i ^ 2 :=
    sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => sq_nonneg _
  have sub' := mul_le_mul_of_nonneg_left sub hθ.le
  have : 2 * ∑ i ∈ big a, a i ≤ θ * ∑ i ∈ big a, a i ^ 2 + (big a).card * (1/θ) := by
    have e : ((big a).card : ℝ) * (1/θ) = ∑ _i ∈ big a, 1/θ := by simp
    rw [e, mul_sum, mul_sum, ← sum_add_distrib]
    refine sum_le_sum fun i _ => ?_
    have h : 0 ≤ (θ * a i - 1)^2 / θ := by positivity
    have : (θ * a i - 1)^2/θ = θ * a i^2 - 2 * a i + 1/θ := by field_simp; ring
    linarith
  linarith

end

theorem exp_neg_le (x0 c : ℝ) {x : ℝ} (h0 : 0 ≤ x0) (hc0 : 0 ≤ c)
    (hc : 1 ≤ c * ∑ k ∈ range 14, x0^k / k.factorial) (hx : x0 ≤ x) : exp (-x) ≤ c := by
  have h1 := sum_le_exp_of_nonneg h0 14
  have h2 : exp x0 ≤ exp x := exp_le_exp.mpr hx
  rw [exp_neg, ← one_div, div_le_iff₀ (exp_pos _)]
  exact hc.trans (mul_le_mul_of_nonneg_left (h1.trans h2) hc0)

set_option maxHeartbeats 1600000 in
-- many numerical cases in one statement
theorem products {n : ℕ} (a : Fin n → ℝ) (h0 : ∀ i, 0 ≤ a i) (h1 : ∀ i, a i ≤ 1)
    (W G : ℝ) (hW : W = ∑ i, a i ^ 2) (hW1 : 13/5 ≤ W) (hW2 : W ≤ 3)
    (hG : G = 27/200 * (1 + prodB a) - 4/π * prodA a) :
    0 ≤ G ∧ (2/25 ≤ G ∨ W ≤ 71/25 ∨ ((big a).card = 3 ∧ off a ≤ 11/50 ∧
      (3 - ∑ i ∈ big a, a i ≤ 1/10 ∨ 1/16 ≤ G ∨ 1/16 ≤ 3 - W))) := by
  have pp := pi_pos
  have p1 := pi_gt_d4
  have p2 := pi_lt_d4
  have k1 : 9.869 < π^2 := by nlinarith
  have k2 : π^2 < 9.8697 := by nlinarith
  have hA0 := prodA_nonneg a h0 h1
  have hAe := prodA_exp a h0 h1
  rw [← hW] at hAe
  have r1 : 4/π ≤ 1.2733 := by rw [div_le_iff₀ pp]; linarith
  set A' := 4/π * prodA a with hA'
  have hA'0 : 0 ≤ A' := by positivity
  have hA'1 {c : ℝ} (h : prodA a ≤ c) : A' ≤ 1.2733 * c := by
    rw [hA']; exact mul_le_mul r1 h hA0 (by norm_num)
  have A1 : A' ≤ 0.0516 := by
    refine (hA'1 (hAe.trans (exp_neg_le 3.207 0.0405 (by norm_num) (by norm_num) ?_ ?_))).trans
      (by norm_num)
    · norm_num [sum_range_succ, Nat.factorial]
    · nlinarith
  have A2 (h : 71/25 ≤ W) : A' ≤ 0.0385 := by
    refine (hA'1 (hAe.trans (exp_neg_le 3.503 0.0302 (by norm_num) (by norm_num) ?_ ?_))).trans
      (by norm_num)
    · norm_num [sum_range_succ, Nat.factorial]
    · nlinarith
  obtain ⟨c, hc0, hc1, hcB⟩ := prodB_split a h0 h1
  rcases Nat.even_or_odd (big a).card with he | ho
  · rw [he.neg_one_pow, one_mul] at hcB
    have : 2/25 ≤ G := by rw [hG, hcB]; linarith
    exact ⟨by linarith, Or.inl this⟩
  rw [ho.neg_one_pow] at hcB
  have hG' : G = 27/200 * (1 - c) - A' := by rw [hG, hcB]; ring
  clear hG hcB
  have u0 : 0 ≤ off a := sum_nonneg fun _ _ => sq_nonneg _
  have cb (x0 d : ℝ) (hx : 0 ≤ x0) (hd : 0 ≤ d)
      (h : 1 ≤ d * ∑ k ∈ range 14, (4.9345*x0)^k / k.factorial) (hu : x0 ≤ off a) : c ≤ d :=
    hc1.trans (exp_neg_le (4.9345*x0) d (by positivity) hd h (by nlinarith))
  have far (h : 0.45 ≤ off a) : 0 ≤ G ∧ (2/25 ≤ G ∨ W ≤ 71/25) := by
    have := cb 0.45 0.109 (by norm_num) (by norm_num)
      (by norm_num [sum_range_succ, Nat.factorial]) h
    refine ⟨by linarith, ?_⟩
    rcases le_total W (71/25) with h | h
    · exact Or.inr h
    · left; have := A2 h; linarith
  have wrap (h : 0 ≤ G ∧ (2/25 ≤ G ∨ W ≤ 71/25)) (P : Prop) :
      0 ≤ G ∧ (2/25 ≤ G ∨ W ≤ 71/25 ∨ P) :=
    ⟨h.1, h.2.elim Or.inl fun h => Or.inr (Or.inl h)⟩
  have low (θ : ℝ) (hθ : 0 < θ) := off_lower a θ hθ
  rw [← hW] at low
  obtain h | h | h | h : (big a).card = 1 ∨ (big a).card = 3 ∨ (big a).card = 5 ∨
      7 ≤ (big a).card := by
    obtain ⟨k, hk⟩ := ho; omega
  · -- one large coordinate
    have l := low 0.6 (by norm_num)
    rw [h] at l
    norm_num at l
    rcases le_total W (71/25) with hw | hw
    · have := cb 0.25 0.292 (by norm_num) (by norm_num)
        (by norm_num [sum_range_succ, Nat.factorial]) (by linarith)
      exact ⟨by linarith, Or.inr (Or.inl hw)⟩
    · exact wrap (far (by linarith)) _
  · -- three large coordinates
    have hs : off a = W - 2 * ∑ i ∈ big a, a i + 3 := by rw [off_eq, ← hW, h]; norm_num
    set s := 3 - ∑ i ∈ big a, a i with hsdef
    have hu : off a = 2 * s - (3 - W) := by rw [hs, hsdef]; ring
    have hs0 : 0 ≤ s := by linarith
    have hAm : prodA a ≤ (0.5237 * s)^3 := by
      have := prodA_mean a h0 h1 (big a) (by omega)
      rw [h] at this
      push_cast at this
      rw [← hsdef] at this
      refine this.trans (pow_le_pow_left₀ (by positivity) ?_ 3)
      nlinarith
    have hAs := prodA_sq a h0 h1 (by omega)
    rw [h] at hAs
    push_cast at hAs
    have hG0 : 0 ≤ G := by
      rcases le_total 0.15 (off a) with hh | hh
      · have := cb 0.15 0.478 (by norm_num) (by norm_num)
          (by norm_num [sum_range_succ, Nat.factorial]) hh
        linarith
      · set u := off a
        have e1 : c * (1 + 4.9345*u) ≤ 1 := by
          have e2 : 1 + 4.9345*u ≤ exp (π^2/2*u) := by
            have := add_one_le_exp (π^2/2*u); nlinarith
          calc _ ≤ exp (-(π^2/2*u)) * exp (π^2/2*u) := by gcongr
            _ = 1 := by rw [← exp_add]; simp
        have e3 : c ≤ 1 - 2.834*u := by
          have : (1 - 2.834*u - c) * (1 + 4.9345*u) ≥ 0 := by nlinarith
          have := nonneg_of_mul_nonneg_left this (by positivity)
          linarith
        have e4 : A' ≤ 0.3825 * u := by
          have q1 : prodA a ^2 ≤ (0.82248 * u)^3 := hAs.trans
            (pow_le_pow_left₀ (by positivity) (by nlinarith) 3)
          have q2 : A'^2 ≤ (0.3825*u)^2 := by
            have : A'^2 ≤ 1.2733^2 * (0.82248*u)^3 := by
              rw [hA', mul_pow]
              exact mul_le_mul (pow_le_pow_left₀ (by positivity) r1 2) q1 (sq_nonneg _) (by norm_num)
            nlinarith [mul_nonneg (sq_nonneg u) (sub_nonneg.mpr hh)]
          exact (sq_le_sq₀ hA'0 (by positivity)).mp q2
        linarith
    refine ⟨hG0, ?_⟩
    rcases le_total W (71/25) with hw | hw
    · exact Or.inr (Or.inl hw)
    rcases le_total 0.45 (off a) with h45 | h45
    · exact (far h45).2.elim Or.inl fun h => Or.inr (Or.inl h)
    rcases le_total (off a) (11/50) with h22 | h22
    · refine Or.inr (Or.inr ⟨h, h22, ?_⟩)
      by_cases hs1 : s ≤ 1/10
      · exact Or.inl hs1
      by_cases hw1 : 1/16 ≤ 3 - W
      · exact Or.inr (Or.inr hw1)
      right; left
      push Not at hs1 hw1
      have := cb 0.1375 0.508 (by norm_num) (by norm_num)
        (by norm_num [sum_range_succ, Nat.factorial]) (by linarith)
      have b := hA'1 (hAm.trans (pow_le_pow_left₀ (by positivity)
        (show 0.5237 * s ≤ 0.074 by linarith) 3))
      norm_num at b
      linarith
    · left
      have := cb 0.22 0.338 (by norm_num) (by norm_num)
        (by norm_num [sum_range_succ, Nat.factorial]) (by linarith)
      have b := hA'1 (hAm.trans (pow_le_pow_left₀ (by positivity)
        (show 0.5237 * s ≤ 0.16 by linarith) 3))
      norm_num at b
      linarith
  · -- five large coordinates
    have l := low 1.29 (by norm_num)
    rw [h] at l
    norm_num at l
    have h25 : 0.25 ≤ off a := by linarith
    have hAs := prodA_sq a h0 h1 (by omega)
    rw [h] at hAs
    push_cast at hAs
    have sqb (v d : ℝ) (hd : 0 ≤ d) (hv : off a ≤ v) (hdv : (0.4936 * v)^5 ≤ d^2) : prodA a ≤ d := by
      refine (sq_le_sq₀ hA0 hd).mp (hAs.trans ((pow_le_pow_left₀ (by positivity) ?_ 5).trans hdv))
      nlinarith
    refine wrap ?_ _
    rcases le_total 0.45 (off a) with h45 | h45
    · exact far h45
    have c25 := cb 0.25 0.292 (by norm_num) (by norm_num)
        (by norm_num [sum_range_succ, Nat.factorial]) h25
    refine ⟨by linarith, Or.inl ?_⟩
    rcases le_total (off a) 0.32 with h32 | h32
    · have := hA'1 (sqb 0.32 0.01 (by norm_num) h32 (by norm_num))
      norm_num at this; linarith
    have c32 := cb 0.32 0.2065 (by norm_num) (by norm_num)
        (by norm_num [sum_range_succ, Nat.factorial]) h32
    rcases le_total (off a) 0.40 with h40 | h40
    · have := hA'1 (sqb 0.40 0.0175 (by norm_num) h40 (by norm_num))
      norm_num at this; linarith
    have c40 := cb 0.40 0.1395 (by norm_num) (by norm_num)
        (by norm_num [sum_range_succ, Nat.factorial]) h40
    have := hA'1 (sqb 0.45 0.0235 (by norm_num) h45 (by norm_num))
    norm_num at this; linarith
  · -- at least seven
    have l := low 1.29 (by norm_num)
    have h7 : (7 : ℝ) ≤ (big a).card := by exact_mod_cast h
    norm_num at l
    exact wrap (far (by linarith)) _

end FangHuang
