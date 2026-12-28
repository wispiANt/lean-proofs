module

public import FixedProof.LargeT.Rows
public import FixedProof.LargeT.Absorb

@[expose] public section

open Finset
namespace LargeT
variable {r : ℕ} {c : ℝ} {n t d v j : ℕ} {ρ a b w : ℝ}

/-- a witness leaves room above it -/
theorem Par.room (P : Par r c n t d ρ a b w) {A : Fin r → Finset ℕ} (hA : ∀ i, A i ∈ Cn n d) (hv : v ≤ n)
    (h : ∑ i, sz v (A i) + t ≤ v) : (n:ℝ) + 1 ≤ r / c * (n - v + 1) := by
  have h1 : r * d ≤ ∑ i, sz v (A i) + r * (n - v) := by
    calc r * d = ∑ _i : Fin r, d := by simp
      _ ≤ ∑ i, (sz v (A i) + (n - v)) := sum_le_sum fun i _ => by
        rw [← sz_top (hA i)]; exact sz_le_add hv _
      _ = _ := by rw [sum_add_distrib]; simp
  have h2 : (r * d + t : ℝ) ≤ v + r * (n - v) := by
    have : r * d + t ≤ v + r * (n - v) := by omega
    have h3 : ((r * d + t : ℕ) : ℝ) ≤ ((v + r * (n - v) : ℕ) : ℝ) := by exact_mod_cast this
    push_cast [Nat.cast_sub hv] at h3; linarith
  have h3 := P.mar
  have hc := P.c0
  have hr := P.r3'
  have hc1 := P.c1
  have hv' : (v:ℝ) ≤ n := by exact_mod_cast hv
  rw [div_mul_eq_mul_div, le_div_iff₀ hc]
  nlinarith

theorem Par.wC (P : Par r c n t d ρ a b w) : w ≤ t / c := by
  rw [le_div_iff₀ P.c0, mul_comm]; exact P.whi

theorem Par.lc (P : Par r c n t d ρ a b w) : c / 2 ≤ Real.log ρ := by
  have h1 := P.c0; have h2 := P.c1
  have h3 := Real.one_sub_inv_le_log_of_pos (show 0 < ρ by linarith [P.rho1])
  have h4 : ρ⁻¹ ≤ (1 + c)⁻¹ := inv_anti₀ (by linarith) P.rlo
  have h5 : (1 + c)⁻¹ ≤ 1 - c / 2 := by
    rw [inv_le_iff_one_le_mul₀ (by linarith)]; nlinarith
  linarith

/-- a witness far from `w` -/
theorem tail_far (r : ℕ) {c ε : ℝ} (hc : 0 < c) (hε : 0 < ε) (hε1 : ε ≤ 1) : ∃ C κ : ℝ, 0 < C ∧ 0 < κ ∧
    ∀ n t d (ρ a b w : ℝ), Par r c n t d ρ a b w → ∀ v ≤ n, ((v:ℝ) < w - ε * t ∨ w + ε * t < v) →
    ∀ Q : Finset (Fin r → Finset ℕ), (∀ A ∈ Q, ∀ i, A i ∈ Cn n d) → (∀ A ∈ Q, ∑ i, sz v (A i) + t ≤ v) →
    (Q.card : ℝ) ≤ unit n t d ρ b ^ r * (C * Real.exp (-(κ * (v + t)))) := by
  obtain ⟨C, hC, hR⟩ := row_bound r hc
  have hC0 : 0 < C := by linarith
  by_cases hr3 : 3 ≤ r
  swap
  · exact ⟨1, 1, one_pos, one_pos, fun n t d ρ a b w P => absurd P.r3 hr3⟩
  have hr : (3:ℝ) ≤ r := by exact_mod_cast hr3
  set μ := c ^ 2 * ε / (4 * r) with hμ
  have μ0 : 0 < μ := by positivity
  refine ⟨(C * √(r / c)) ^ r, μ * c ^ 2 * ε / 8, by positivity, by positivity,
    fun n t d ρ a b w P v hv hfar Q hQ hW => ?_⟩
  have hc1 := P.c1
  have ht := P.t1'
  have w0 := P.w0
  have hu := P.unit_pos
  by_cases hQe : Q = ∅
  · rw [hQe, card_empty]; push_cast; positivity
  obtain ⟨A₀, hA₀⟩ := nonempty_iff_ne_empty.mpr hQe
  have hroom := P.room (hQ A₀ hA₀) hv (hW A₀ hA₀)
  have hcc : c ^ 2 ≤ c := by nlinarith
  have hcε : c * ε ≤ 1 := by nlinarith
  have hμr : 4 * r * μ = c ^ 2 * ε := by rw [hμ]; field_simp
  have μs : μ ≤ c / 2 := by
    have : c ^ 2 * ε ≤ c * 1 := by gcongr
    nlinarith
  have wC : c * w ≤ t := P.whi
  -- the sign
  obtain ⟨σ, hσ, hσ2⟩ : ∃ σ : ℝ, |σ| = 1 ∧
      σ * μ * ((1 - r * a) * (v - w)) + r * v * μ ^ 2 ≤ -(μ * c ^ 2 * ε / 8 * (v + t)) := by
    have hv0 : (0:ℝ) ≤ v := by positivity
    have h1ra : c ≤ 1 - r * a := by linarith [P.ahi]
    have e1 : r * v * μ ^ 2 = μ * (c ^ 2 * ε / 4 * v) := by rw [← hμr]; ring
    rcases hfar with h | h
    · refine ⟨1, abs_one, ?_⟩
      have h2 : (1 - r * a) * (v - w) ≤ -(c * (ε * t)) := by
        have := mul_le_mul h1ra (show ε * t ≤ w - v by linarith) (by positivity) (by linarith)
        linarith
      have h3 : c * v ≤ t := by
        have : 0 ≤ ε * t := by positivity
        exact (mul_le_mul_of_nonneg_left (by linarith) hc.le).trans wC
      have h4 : c ^ 2 * ε / 4 * v ≤ c * ε * t / 4 := by nlinarith [mul_pos hc hε]
      have h5 : c ^ 2 * ε / 8 * (v + t) ≤ c * ε * t / 4 := by
        nlinarith [mul_pos hc hε, mul_pos (mul_pos hc hε) (by linarith : (0:ℝ) < t)]
      rw [e1, one_mul, show -(μ * c ^ 2 * ε / 8 * (v + t)) = μ * (-(c ^ 2 * ε / 8 * (v + t))) by ring, ← mul_add]
      refine mul_le_mul_of_nonneg_left ?_ μ0.le
      have : 0 < c * ε * t := by positivity
      linarith
    · refine ⟨-1, by simp, ?_⟩
      have htv : (t:ℝ) ≤ v := by
        have : 0 < ε * t := by positivity
        linarith [P.tw]
      have h6 : c * ε * v / 2 ≤ v - w := by
        have h7 : c * ε * w ≤ ε * t := by nlinarith
        have h8 : c * ε * (v - w) ≤ 1 * (v - w) := by
          refine mul_le_mul_of_nonneg_right hcε ?_
          have : 0 < ε * t := by positivity
          linarith
        linarith
      have h2 : c * (c * ε * v / 2) ≤ (1 - r * a) * (v - w) :=
        mul_le_mul h1ra h6 (by positivity) (by linarith)
      rw [e1, show -(μ * c ^ 2 * ε / 8 * (v + t)) = μ * (-(c ^ 2 * ε / 8 * (v + t))) by ring,
        show -1 * μ * ((1 - r * a) * (v - w)) = μ * (-((1 - r * a) * (v - w))) by ring, ← mul_add]
      refine mul_le_mul_of_nonneg_left ?_ μ0.le
      have : c ^ 2 * ε / 8 * (v + t) ≤ c ^ 2 * ε / 8 * (v + v) := by gcongr
      nlinarith
  have hl : |-(σ * μ)| ≤ 1 := by
    rw [abs_neg, abs_mul, hσ, one_mul, abs_of_pos μ0]; linarith
  have hx := P.count_rows hv Q hQ (Real.exp_pos (σ * μ * (v - t))).le
    (fun _ A => Real.exp (-(σ * μ) * sz v A + 0 * ((sz v A : ℝ) - sz v A))) (fun _ _ => (Real.exp_pos _).le)
    (fun A hA => by
      rw [← Real.exp_sum, ← Real.exp_add]
      apply Real.exp_le_exp.mpr
      simp only [zero_mul, add_zero]
      rw [← mul_sum]
      have h1 : (∑ i, (sz v (A i) : ℝ)) + t ≤ v := by exact_mod_cast hW A hA
      have h2 : σ * μ * (v - t) + -(σ * μ) * ∑ i, (sz v (A i) : ℝ) - Real.log ρ * r * (∑ i, (sz v (A i) : ℝ) - v + t) =
        (σ * μ + Real.log ρ * r) * (v - t - ∑ i, (sz v (A i) : ℝ)) := by ring
      have h3 : 0 ≤ σ * μ + Real.log ρ * r := by
        have := (abs_le.mp hσ.le).1
        have := P.lc
        nlinarith
      have := mul_nonneg h3 (by linarith : 0 ≤ (v:ℝ) - t - ∑ i, (sz v (A i) : ℝ))
      linarith)
  refine hx.trans ?_
  have h1 := hR n t d ρ a b w P v v le_rfl hv (-(σ * μ)) 0 hl (by simp) (r / c) hroom
  rw [prod_const, card_univ, Fintype.card_fin, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have nn := P.rowE_nonneg v (f := fun A => Real.exp (-(σ * μ) * sz v A + 0 * ((sz v A : ℝ) - sz v A)))
    fun _ => (Real.exp_pos _).le
  calc _ ≤ Real.exp (σ * μ * (v - t)) * (C * √(r / c) * Real.exp (v * (a * -(σ * μ) + (-(σ * μ)) ^ 2) +
          (v - v) * (b * 0 + 0 ^ 2))) ^ r := by gcongr
    _ = (C * √(r / c)) ^ r * Real.exp (σ * μ * ((1 - r * a) * (v - w)) + r * v * μ ^ 2) := by
      rw [mul_pow, ← Real.exp_nat_mul, mul_left_comm, ← Real.exp_add]
      congr 2
      have : σ ^ 2 = 1 := by rw [← sq_abs, hσ]; norm_num
      have h5 := P.wt
      linear_combination (r * v * μ ^ 2) * this + (σ * μ) * h5
    _ ≤ _ := by gcongr

/-- one row off its mean at a witness near `w` -/
theorem tail_dev (r : ℕ) {c ε : ℝ} (hc : 0 < c) (hε : 0 < ε) (hε1 : ε ≤ 1) : ∃ C κ : ℝ, 0 < C ∧ 0 < κ ∧
    ∀ n t d (ρ a b w : ℝ), Par r c n t d ρ a b w → ∀ v ≤ n, (v:ℝ) ≤ w + ε * t →
    ∀ i₀ : Fin r, ∀ σ : ℝ, |σ| = 1 →
    ∀ Q : Finset (Fin r → Finset ℕ), (∀ A ∈ Q, ∀ i, A i ∈ Cn n d) → (∀ A ∈ Q, ∑ i, sz v (A i) + t ≤ v) →
    (∀ A ∈ Q, ε * t ≤ σ * (sz v (A i₀) - a * v)) →
    (Q.card : ℝ) ≤ unit n t d ρ b ^ r * (C * Real.exp (-(κ * (v + t)))) := by
  obtain ⟨C, hC, hR⟩ := row_bound r hc
  have hC0 : 0 < C := by linarith
  by_cases hr3 : 3 ≤ r
  swap
  · exact ⟨1, 1, one_pos, one_pos, fun n t d ρ a b w P => absurd P.r3 hr3⟩
  have hr : (3:ℝ) ≤ r := by exact_mod_cast hr3
  refine ⟨(C * √(r / c)) ^ r, (c * ε / 4) * (c * ε / 6), by positivity, by positivity,
    fun n t d ρ a b w P v hv hvw i₀ σ hσ Q hQ hW hdev => ?_⟩
  set μ := c * ε / 4 with hμ
  have μ0 : 0 < μ := by positivity
  have hc1 := P.c1
  have ht := P.t1'
  have hu := P.unit_pos
  by_cases hQe : Q = ∅
  · rw [hQe, card_empty]; push_cast; positivity
  obtain ⟨A₀, hA₀⟩ := nonempty_iff_ne_empty.mpr hQe
  have hroom := P.room (hQ A₀ hA₀) hv (hW A₀ hA₀)
  have hcε : c * ε ≤ 1 := by nlinarith
  have wC : c * w ≤ t := P.whi
  have hcv : c * v ≤ 2 * t := by
    have : c * (ε * t) ≤ 1 * t := by rw [← mul_assoc]; gcongr
    nlinarith
  have hl : |σ * μ| ≤ 1 := by rw [abs_mul, hσ, one_mul, abs_of_pos μ0]; linarith
  classical
  have hx := P.count_rows hv Q hQ (Real.exp_pos (-(σ * μ * (a * v)) - μ * (ε * t))).le
    (fun i A => Real.exp ((if i = i₀ then σ * μ else 0) * sz v A + 0 * ((sz v A : ℝ) - sz v A)))
    (fun _ _ => (Real.exp_pos _).le)
    (fun A hA => by
      rw [← Real.exp_sum, ← Real.exp_add]
      apply Real.exp_le_exp.mpr
      simp only [zero_mul, add_zero, ite_mul, sum_ite_eq', mem_univ, ite_true]
      have h1 : (∑ i, (sz v (A i) : ℝ)) + t ≤ v := by exact_mod_cast hW A hA
      have h2 := mul_le_mul_of_nonneg_left (hdev A hA) μ0.le
      have h3 : 0 < Real.log ρ * r := by have := P.l0; positivity
      nlinarith)
  refine hx.trans ?_
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have h1 : ∀ i : Fin r, rowE n d a b v (fun A =>
      Real.exp ((if i = i₀ then σ * μ else 0) * sz v A + 0 * ((sz v A : ℝ) - sz v A))) ≤
      C * √(r / c) * Real.exp (if i = i₀ then v * (a * (σ * μ) + (σ * μ) ^ 2) else 0) := fun i => by
    refine (hR n t d ρ a b w P v v le_rfl hv (if i = i₀ then σ * μ else 0) 0 (by split; exacts [hl, by simp]) (by simp)
      (r / c) hroom).trans (le_of_eq ?_)
    congr 2; split <;> simp
  have nn : ∀ i : Fin r, 0 ≤ rowE n d a b v (fun A =>
      Real.exp ((if i = i₀ then σ * μ else 0) * sz v A + 0 * ((sz v A : ℝ) - sz v A))) := fun i =>
    P.rowE_nonneg v fun _ => (Real.exp_pos _).le
  calc _ ≤ Real.exp (-(σ * μ * (a * v)) - μ * (ε * t)) *
        ∏ i, (C * √(r / c) * Real.exp (if i = i₀ then v * (a * (σ * μ) + (σ * μ) ^ 2) else 0)) := by
        refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
        exact prod_le_prod₀ (fun i _ => nn i) fun i _ => h1 i
    _ = (C * √(r / c)) ^ r * Real.exp (v * μ ^ 2 - μ * (ε * t)) := by
      rw [prod_mul_distrib, prod_const, card_univ, Fintype.card_fin, ← Real.exp_sum, sum_ite_eq' univ i₀,
        mul_left_comm, ← Real.exp_add]
      simp only [mem_univ, ite_true]
      congr 2
      have : σ ^ 2 = 1 := by rw [← sq_abs, hσ]; norm_num
      linear_combination (v * μ ^ 2) * this
    _ ≤ _ := by
      gcongr
      have h2 : μ * (v * μ) ≤ μ * (ε * t / 2) := by
        gcongr; rw [hμ]; nlinarith
      have h3 : μ * (c * ε / 6 * (v + t)) ≤ μ * (ε * t / 2) := by
        gcongr
        have : c * (v + t) ≤ 3 * t := by nlinarith
        nlinarith
      nlinarith

theorem Par.drift (P : Par r c n t d ρ a b w) {ε : ℝ} (hε : 0 < ε) (hcε : c * ε ≤ 1) (hvw : (v:ℝ) ≤ w + c * ε / 4 * t)
    (hjw : w + ε * t ≤ (j:ℝ)) (hvj' : (v:ℝ) ≤ j) :
    (1 - r * a) * (v - w) - (r * b - 1) * (j - v) ≤ -(c ^ 2 * ε / 4 * j) := by
  have hc := P.c0
  have hc1 := P.c1
  have ht := P.t1'
  have hr := P.r3'
  have wC : c * w ≤ t := P.whi
  have εt : 0 < ε * t := by positivity
  have h1 : (1 - r * a) * (v - w) ≤ c * ε / 4 * t := by
    by_cases h : 0 ≤ (v:ℝ) - w
    · calc _ ≤ 1 * ((v:ℝ) - w) := by
            gcongr; have := mul_nonneg (by linarith : (0:ℝ) ≤ r) P.a0.le; linarith
        _ ≤ _ := by linarith
    · push Not at h
      have : 0 ≤ 1 - r * a := by linarith [P.ahi]
      have := mul_nonpos_of_nonneg_of_nonpos this h.le
      have : 0 < c * ε / 4 * t := by positivity
      linarith
  have h2 : c * (j - v) ≤ (r * b - 1) * (j - v) := by
    refine mul_le_mul_of_nonneg_right (by linarith [P.blo]) (by linarith)
  have h3 : c * ε * j / 2 ≤ j - w := by
    have h7 : c * ε * w ≤ ε * t := by nlinarith
    have h8 : c * ε * (j - w) ≤ 1 * (j - w) := mul_le_mul_of_nonneg_right hcε (by linarith)
    linarith
  have h4 : c * (c * ε / 4 * t) ≤ c * ε / 4 * t := by
    have : 0 < c * ε / 4 * t := by positivity
    nlinarith
  have h5 : c * ((c * ε) * j / 2) ≤ c * (j - w) := mul_le_mul_of_nonneg_left h3 hc.le
  have h6 : c * (j - v) ≥ c * (j - w) - c * (c * ε / 4 * t) := by nlinarith
  have h7 : c * (ε * t) ≤ c * (j - w) := mul_le_mul_of_nonneg_left (by linarith) hc.le
  nlinarith

set_option maxHeartbeats 600000 in
/-- one row with too few labels below some `j ≥ w + ε t` -/
theorem tail_high (r : ℕ) {c ε : ℝ} (hc : 0 < c) (hε : 0 < ε) (hε1 : ε ≤ 1) : ∃ C κ : ℝ, 0 < C ∧ 0 < κ ∧
    ∀ n t d (ρ a b w : ℝ), Par r c n t d ρ a b w → ∀ v ≤ n, (v:ℝ) ≤ w + c * ε / 4 * t →
    ∀ j ≤ n, w + ε * t ≤ (j:ℝ) → ∀ i₀ : Fin r,
    ∀ Q : Finset (Fin r → Finset ℕ), (∀ A ∈ Q, ∀ i, A i ∈ Cn n d) → (∀ A ∈ Q, ∑ i, sz v (A i) + t ≤ v) →
    (∀ A ∈ Q, r * sz j (A i₀) + t ≤ j) →
    (Q.card : ℝ) ≤ unit n t d ρ b ^ r * (C * Real.exp (-(κ * (v + t))) * Real.exp (-(κ * j))) := by
  obtain ⟨C, hC, hR⟩ := row_bound r hc
  have hC0 : 0 < C := by linarith
  by_cases hr3 : 3 ≤ r
  swap
  · exact ⟨1, 1, one_pos, one_pos, fun n t d ρ a b w P => absurd P.r3 hr3⟩
  have hr : (3:ℝ) ≤ r := by exact_mod_cast hr3
  obtain ⟨μ, hμ⟩ : ∃ μ, μ = c ^ 2 * ε / (8 * r ^ 2) := ⟨_, rfl⟩
  have μ0 : 0 < μ := by rw [hμ]; positivity
  obtain ⟨κ, hκ⟩ : ∃ κ, κ = μ * (c ^ 2 * ε / 8) := ⟨_, rfl⟩
  have κ0 : 0 < κ := by rw [hκ]; positivity
  obtain ⟨S, hS, hS2⟩ := sqrt_absorb κ0
  refine ⟨(C * √(r / c)) ^ (r - 1) * (C * S), κ / 6, by positivity, by positivity,
    fun n t d ρ a b w P v hv hvw j hj hjw i₀ Q hQ hW hdev => ?_⟩
  have hc1 := P.c1
  have ht := P.t1'
  have hu := P.unit_pos
  by_cases hQe : Q = ∅
  · rw [hQe, card_empty]; push_cast; positivity
  obtain ⟨A₀, hA₀⟩ := nonempty_iff_ne_empty.mpr hQe
  have hroom := P.room (hQ A₀ hA₀) hv (hW A₀ hA₀)
  have hcε : c * ε ≤ 1 := by nlinarith
  have wC : c * w ≤ t := P.whi
  have hμr : 8 * r ^ 2 * μ = c ^ 2 * ε := by rw [hμ]; field_simp
  have εt : 0 < ε * t := by positivity
  have hvj' : (v:ℝ) ≤ j := by nlinarith
  have hvj : v ≤ j := by exact_mod_cast hvj'
  have htv : t ≤ v := by have := hW A₀ hA₀; omega
  have htv' : (t:ℝ) ≤ v := by exact_mod_cast htv
  have hl : |-(r * μ)| ≤ 1 := by
    rw [abs_neg, abs_of_pos (by positivity)]
    have : c ^ 2 * ε ≤ 1 := by nlinarith
    nlinarith
  have drift := P.drift hε hcε hvw hjw hvj'
  classical
  have hx := P.count_rows hv Q hQ (Real.exp_pos (μ * (j - t))).le
    (fun i A => Real.exp ((if i = i₀ then -(r * μ) else 0) * sz v A +
      (if i = i₀ then -(r * μ) else 0) * ((sz j A : ℝ) - sz v A)))
    (fun _ _ => (Real.exp_pos _).le)
    (fun A hA => by
      rw [← Real.exp_sum, ← Real.exp_add]
      apply Real.exp_le_exp.mpr
      have e : ∑ i, ((if i = i₀ then -(r * μ) else 0) * (sz v (A i) : ℝ) +
          (if i = i₀ then -(r * μ) else 0) * ((sz j (A i) : ℝ) - sz v (A i))) = -(r * μ) * sz j (A i₀) := by
        rw [sum_eq_single_of_mem i₀ (mem_univ _) (fun i _ hi => by simp [hi])]
        simp only [ite_true]; ring
      rw [e]
      have h1 : (∑ i, (sz v (A i) : ℝ)) + t ≤ v := by exact_mod_cast hW A hA
      have h2 : (r:ℝ) * sz j (A i₀) + t ≤ j := by exact_mod_cast hdev A hA
      have h2 := mul_le_mul_of_nonneg_left h2 μ0.le
      have h3 : 0 < Real.log ρ * r := by have := P.l0; positivity
      nlinarith)
  refine hx.trans ?_
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  obtain ⟨R, hRd⟩ : ∃ R : Fin r → ℝ, R = fun i => rowE n d a b v (fun A =>
    Real.exp ((if i = i₀ then -(r * μ) else 0) * sz v A +
      (if i = i₀ then -(r * μ) else 0) * ((sz j A : ℝ) - sz v A))) := ⟨_, rfl⟩
  have nn : ∀ i : Fin r, 0 ≤ R i := fun i => by
    rw [hRd]; exact P.rowE_nonneg v fun _ => (Real.exp_pos _).le
  have h0 : ∀ i ∈ univ.erase i₀, R i ≤ C * √(r / c) := fun i hi => by
    have hi := ne_of_mem_erase hi
    have := hR n t d ρ a b w P v v le_rfl hv 0 0 (by simp) (by simp) (r / c) hroom
    simpa [hRd, hi] using this
  have h1 : R i₀ ≤ C * √((j:ℝ) + 1) *
      Real.exp (v * (a * -(r * μ) + (-(r * μ)) ^ 2) + (j - v) * (b * -(r * μ) + (-(r * μ)) ^ 2)) := by
    have hq : (n:ℝ) + 1 ≤ (j + 1) * (n - j + 1) := by
      have : (0:ℝ) ≤ j := by positivity
      have : (j:ℝ) ≤ n := by exact_mod_cast hj
      nlinarith
    have := hR n t d ρ a b w P v j hvj hj (-(r * μ)) (-(r * μ)) hl hl (j + 1) hq
    simpa [hRd] using this
  have hprod : ∏ i, R i ≤ (C * √(r / c)) ^ (r - 1) * (C * √((j:ℝ) + 1) *
      Real.exp (v * (a * -(r * μ) + (-(r * μ)) ^ 2) + (j - v) * (b * -(r * μ) + (-(r * μ)) ^ 2))) := by
    rw [← mul_prod_erase univ R (mem_univ i₀), mul_comm]
    refine mul_le_mul ?_ h1 (nn i₀) (by positivity)
    refine (prod_le_prod₀ (fun i _ => nn i) h0).trans (le_of_eq ?_)
    rw [prod_const, card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin]
  have hRi : ∀ i, rowE n d a b v (fun A =>
    Real.exp ((if i = i₀ then -(r * μ) else 0) * sz v A +
      (if i = i₀ then -(r * μ) else 0) * ((sz j A : ℝ) - sz v A))) = R i := fun i => by rw [hRd]
  simp only [hRi]
  calc _ ≤ Real.exp (μ * (j - t)) * ((C * √(r / c)) ^ (r - 1) * (C * √((j:ℝ) + 1) *
      Real.exp (v * (a * -(r * μ) + (-(r * μ)) ^ 2) + (j - v) * (b * -(r * μ) + (-(r * μ)) ^ 2)))) := by gcongr
    _ = (C * √(r / c)) ^ (r - 1) * (C * (√((j:ℝ) + 1) *
        Real.exp (μ * ((1 - r * a) * (v - w) - (r * b - 1) * (j - v)) + r ^ 2 * μ ^ 2 * j))) := by
      have : Real.exp (μ * (j - t)) * Real.exp (v * (a * -(r * μ) + (-(r * μ)) ^ 2) +
          (j - v) * (b * -(r * μ) + (-(r * μ)) ^ 2)) =
          Real.exp (μ * ((1 - r * a) * (v - w) - (r * b - 1) * (j - v)) + r ^ 2 * μ ^ 2 * j) := by
        rw [← Real.exp_add]; congr 1
        linear_combination μ * P.wt
      rw [← this]; ring
    _ ≤ (C * √(r / c)) ^ (r - 1) * (C * (√((j:ℝ) + 1) * Real.exp (-(κ * j)))) := by
      gcongr
      have h2 := mul_le_mul_of_nonneg_left drift μ0.le
      have h3 : r ^ 2 * μ ^ 2 * j = μ * (c ^ 2 * ε / 8 * j) := by rw [← hμr]; ring
      rw [h3, hκ]; linarith
    _ ≤ (C * √(r / c)) ^ (r - 1) * (C * (S * Real.exp (-(κ / 2 * j)))) := by 
      have := hS2 j; gcongr
    _ ≤ (C * √(r / c)) ^ (r - 1) * (C * (S * (Real.exp (-(κ / 6 * (v + t))) * Real.exp (-(κ / 6 * j))))) := by
      gcongr
      rw [← Real.exp_add]; apply Real.exp_le_exp.mpr
      nlinarith
    _ = _ := by ring

end LargeT
