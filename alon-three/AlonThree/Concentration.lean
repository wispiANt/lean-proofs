module

public import AlonThree.Amplify

@[expose] public section

/-!
# A finite exponential tail bound for list losses

A deviation of twice δ in the average of independent bounded centered
variables costs at most exp(-n δ²). This weaker constant than Hoeffding's
costs a single bit in the lower bound on the deviation.
-/

namespace AlonThree.Amplify
open Finset Real

variable {Ω C : Type} [Fintype Ω] [Fintype C]

theorem moment (p X : Ω → ℝ) (hp : ∀ w, 0 ≤ p w) (ht : ∑ w, p w = 1)
    (hb : ∀ w, |X w| ≤ 1) (hm : ∑ w, p w * X w ≤ 0) {δ : ℝ}
    (hd : 0 ≤ δ) (hd' : δ ≤ 1) :
    ∑ w, p w * exp (δ * X w) ≤ exp (δ^2) := by
  have point (w : Ω) : exp (δ * X w) ≤ 1 + δ^2 + X w * δ := by
    have h : |δ * X w| ≤ δ := by
      rw [abs_mul, abs_of_nonneg hd]
      exact mul_le_of_le_one_right hd (hb w)
    have he := (abs_le.mp (abs_exp_sub_one_sub_id_le (h.trans hd'))).2
    have sq : (δ * X w)^2 ≤ δ^2 := by
      simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) h 2
    linarith
  calc
    _ ≤ ∑ w, p w * (1 + δ^2 + X w * δ) :=
      sum_le_sum fun w _ => mul_le_mul_of_nonneg_left (point w) (hp w)
    _ = 1 + δ^2 + (∑ w, p w * X w) * δ := by
      simp_rw [mul_add, ← mul_assoc, sum_add_distrib, ← sum_mul, ht, one_mul]
    _ ≤ exp (δ^2) := by linarith [mul_nonpos_of_nonpos_of_nonneg hm hd, add_one_le_exp (δ^2)]

variable [DecidableEq C]

theorem concentration (p X : C → Ω → ℝ) (hp : ∀ c w, 0 ≤ p c w)
    (ht : ∀ c, ∑ w, p c w = 1) (hb : ∀ c w, |X c w| ≤ 1)
    (hm : ∀ c, ∑ w, p c w * X c w ≤ 0) {δ : ℝ} (hd : 0 ≤ δ) (hd' : δ ≤ 1)
    (E : Finset (C → Ω)) (he : ∀ w ∈ E, Fintype.card C * (2 * δ) ≤ ∑ c, X c (w c)) :
    ∑ w ∈ E, weight p w ≤ exp (-(Fintype.card C * δ^2)) := by
  let n : ℝ := Fintype.card C
  apply le_of_mul_le_mul_right _ (exp_pos (n * (2 * δ^2)))
  calc
    _ = ∑ w ∈ E, weight p w * exp (n * (2 * δ^2)) := sum_mul _ _ _
    _ ≤ ∑ w : C → Ω, ∏ c, p c (w c) * exp (δ * X c (w c)) := by
      refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (subset_univ E)
        (fun w _ _ => prod_nonneg fun _ _ => mul_nonneg (hp _ _) (exp_pos _).le))
      refine sum_le_sum fun w hw => ?_
      rw [prod_mul_distrib, ← exp_sum, ← mul_sum]
      apply mul_le_mul_of_nonneg_left _ (weight_nonneg hp _)
      rw [exp_le_exp]
      calc
        _ = δ * (n * (2 * δ)) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (he w hw) hd
    _ = ∏ c, ∑ w, p c w * exp (δ * X c w) :=
      (Fintype.prod_sum (fun c w => p c w * exp (δ * X c w))).symm
    _ ≤ ∏ _ : C, exp (δ^2) := prod_le_prod₀
      (fun c _ => sum_nonneg fun _ _ => mul_nonneg (hp _ _) (exp_pos _).le)
      (fun c _ => moment _ _ (hp c) (ht c) (hb c) (hm c) hd hd')
    _ = _ := by
      rw [prod_const, card_univ, ← exp_natCast_mul, ← exp_add]
      unfold n
      congr 1
      ring

variable [DecidableEq Ω]

/-- The upper tail for a physical list. Each coordinate may use its own
distribution and any criterion for declaring its block lost. -/
theorem upper_tail (p : C → Ω → ℝ) (hp : ∀ c w, 0 ≤ p c w)
    (ht : ∀ c, ∑ w, p c w = 1) (A : C → Finset Ω)
    {a δ : ℝ} (ha : 0 ≤ a) (ha' : a ≤ 1) (hd : 0 ≤ δ) (hd' : δ ≤ 1)
    (hm : ∀ c, ∑ w ∈ A c, p c w ≤ a) (E : Finset (C → Ω))
    (he : ∀ w ∈ E, Fintype.card C * (a + 2*δ) ≤
      ((univ.filter fun c => w c ∈ A c).card : ℝ)) :
    ∑ w ∈ E, weight p w ≤ exp (-(Fintype.card C * δ^2)) := by
  apply concentration p (fun c w => (if w ∈ A c then 1 else 0) - a) hp ht _ _ hd hd'
  · intro w hw
    rw [sum_sub_distrib, ← sum_filter, sum_const, sum_const, card_univ, nsmul_eq_mul,
      nsmul_eq_mul, mul_one]
    linarith [he w hw]
  · intro c w
    rw [abs_le]
    split <;> constructor <;> linarith
  · intro c
    have eq : ∑ w : Ω, p c w * (if w ∈ A c then 1 else 0) = ∑ w ∈ A c, p c w := by
      simp [mul_ite]
    simp_rw [mul_sub, sum_sub_distrib, eq, ← sum_mul, ht, one_mul]
    exact sub_nonpos.mpr (hm c)

/-- The lower tail gives domination of fixed presentation counts. -/
theorem lower_tail (p : C → Ω → ℝ) (hp : ∀ c w, 0 ≤ p c w)
    (ht : ∀ c, ∑ w, p c w = 1) (A : C → Finset Ω)
    {a δ : ℝ} (ha : 0 ≤ a) (ha' : a ≤ 1) (hd : 0 ≤ δ) (hd' : δ ≤ 1)
    (hm : ∀ c, a ≤ ∑ w ∈ A c, p c w) (E : Finset (C → Ω))
    (he : ∀ w ∈ E, ((univ.filter fun c => w c ∈ A c).card : ℝ)
      ≤ Fintype.card C * (a - 2*δ)) :
    ∑ w ∈ E, weight p w ≤ exp (-(Fintype.card C * δ^2)) := by
  apply concentration p (fun c w => a - (if w ∈ A c then 1 else 0)) hp ht _ _ hd hd'
  · intro w hw
    rw [sum_sub_distrib, ← sum_filter, sum_const, sum_const, card_univ, nsmul_eq_mul,
      nsmul_eq_mul, mul_one]
    linarith [he w hw]
  · intro c w
    rw [abs_le]
    split <;> constructor <;> linarith
  · intro c
    have eq : ∑ w : Ω, p c w * (if w ∈ A c then 1 else 0) = ∑ w ∈ A c, p c w := by
      simp [mul_ite]
    simp_rw [mul_sub, sum_sub_distrib, eq, ← sum_mul, ht, one_mul]
    exact sub_nonpos.mpr (hm c)

end AlonThree.Amplify
