module

public import CancellativeFive.Links
public import CancellativeFive.Small

@[expose] public section

/-! Numeric close of `t = 18` and of `t = 17` with `s ≥ 1/17 + 7/5000`.
From `link_main`, with `e₃ = (1−3s+2r)/6`, `e₄ = (1−6s+3s²+8r−6q)/24`,
`q ≥ s²/t` and the padded bound `r ≤ 2cs − c² + (s−2c+tc²)/5` at
`c = 1/t`, an explicit cubic in `s` is positive, a contradiction even at
`λ = 1/3125`. -/
set_option linter.unusedSectionVars false

namespace CancellativeFive.Weighted

open Finset

variable {V : Type*} [Fintype V] [DecidableEq V]

theorem newton4 (A : Finset V) (x : V → ℝ) :
    24 * esym A 4 x = (∑ i ∈ A, x i) ^ 4 - 6 * (∑ i ∈ A, x i) ^ 2 * (∑ i ∈ A, x i ^ 2)
      + 3 * (∑ i ∈ A, x i ^ 2) ^ 2 + 8 * (∑ i ∈ A, x i) * (∑ i ∈ A, x i ^ 3)
      - 6 * ∑ i ∈ A, x i ^ 4 := by
  induction A using Finset.induction_on with
  | empty => simp [esym_empty]
  | insert j A hj ih =>
    obtain ⟨h1, h2, h3⟩ := newton A x
    rw [esym_insert hj, sum_insert hj, sum_insert hj, sum_insert hj, sum_insert hj]
    linear_combination ih + 4 * x j * h3

/-- Padded cube bound: for any `c`, `r ≤ 2cs − c² + (s − 2c + tc²)/5`. -/
theorem cube_pad {H : Finset (Finset V)} (h5 : ∀ E ∈ H, E.card = 5) {x : V → ℝ}
    (hx : IsMax H x) (hpos : 0 < poly H x) (c : ℝ) :
    ∑ i, x i ^ 3 ≤ 2 * c * ∑ i, x i ^ 2 - c ^ 2
      + (∑ i, x i ^ 2 - 2 * c + (supp x).card * c ^ 2) / 5 := by
  have x0 := hx.1.1
  have cp := cap h5 hx hpos
  set S := supp x
  have S1 : ∑ i ∈ S, x i = 1 := by
    have := sum_supp x id rfl; simp only [id] at this; rw [this, hx.1.2]
  have S2 : ∑ i ∈ S, x i ^ 2 = ∑ i, x i ^ 2 := sum_supp x (fun v => v ^ 2) (by norm_num)
  have S3 : ∑ i ∈ S, x i ^ 3 = ∑ i, x i ^ 3 := sum_supp x (fun v => v ^ 3) (by norm_num)
  have q : ∑ i ∈ S, (x i - c) ^ 2 = ∑ i, x i ^ 2 - 2 * c + S.card * c ^ 2 := by
    have : ∀ i ∈ S, (x i - c) ^ 2 = x i ^ 2 - 2 * c * x i + c ^ 2 := fun i _ => by ring
    rw [sum_congr rfl this, sum_add_distrib, sum_sub_distrib, ← mul_sum, S1, S2, sum_const,
      nsmul_eq_mul]
    ring
  have q3 : ∑ i ∈ S, x i * (x i - c) ^ 2 = ∑ i, x i ^ 3 - 2 * c * ∑ i, x i ^ 2 + c ^ 2 := by
    have : ∀ i ∈ S, x i * (x i - c) ^ 2 = x i ^ 3 - 2 * c * x i ^ 2 + c ^ 2 * x i :=
      fun i _ => by ring
    rw [sum_congr rfl this, sum_add_distrib, sum_sub_distrib, ← mul_sum, ← mul_sum, S1, S2, S3]
    ring
  have le : ∑ i ∈ S, x i * (x i - c) ^ 2 ≤ (1/5) * ∑ i ∈ S, (x i - c) ^ 2 := by
    rw [mul_sum]
    exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (cp i) (sq_nonneg _)
  rw [q3, q] at le
  linarith

/-- `q = ∑xᵢ⁴ ≥ s²/t`. -/
theorem quart_ge {x : V → ℝ} (hx : x ∈ Simplex V) :
    (∑ i, x i ^ 2) ^ 2 ≤ (supp x).card * ∑ i, x i ^ 4 := by
  have h := sum_sq_le_sum_mul_sum_of_sq_le_mul (supp x) (r := fun i => x i ^ 2)
    (f := fun _ => (1 : ℝ)) (g := fun i => x i ^ 4) (fun _ _ => zero_le_one)
    (fun i _ => by positivity) (fun i _ => le_of_eq (by ring))
  rw [sum_supp x (fun v => v ^ 2) (by norm_num), sum_supp x (fun v => v ^ 4) (by norm_num),
    sum_const, nsmul_eq_mul, mul_one] at h
  exact h

/-- Abstract close: the cubic certificate at support size `t`. -/
theorem close_core {t s r q lam e3 e4 F : ℝ} (ht : 0 < t) (he3 : e3 = (1 - 3*s + 2*r) / 6)
    (he4 : e4 = (1 - 6*s + 3*s^2 + 8*r - 6*q) / 24) (hq : s^2 ≤ t * q)
    (hr : r ≤ 2 * (1/t) * s - (1/t)^2 + (s - 2 * (1/t) + t * (1/t)^2) / 5)
    (hl : 1/3125 ≤ lam) (he30 : 0 ≤ e3)
    (h : 100 * lam ≤ e3 * (10 * s^2 + 160 * (e4 - 5 * t * lam)))
    (hF : F = 600/3125 - (1 - 3*s + 2*(2 * (1/t) * s - (1/t)^2 + (s - 2 * (1/t) + t * (1/t)^2) / 5))
      * (10*s^2 + 160*((1 - 6*s + 3*s^2 + 8*(2 * (1/t) * s - (1/t)^2
        + (s - 2 * (1/t) + t * (1/t)^2) / 5) - 6*(s^2/t))/24) - 800*t/3125)) :
    F ≤ 0 := by
  set R := 2 * (1/t) * s - (1/t)^2 + (s - 2 * (1/t) + t * (1/t)^2) / 5
  have hq' : s^2 / t ≤ q := by rw [div_le_iff₀ ht]; linarith
  set B := 10 * s^2 + 160 * (e4 - 5 * t * lam)
  set Bb := 10*s^2 + 160*((1 - 6*s + 3*s^2 + 8*R - 6*(s^2/t))/24) - 800*t/3125
  have Bp : 0 < B := by
    by_contra hB
    have : e3 * B ≤ 0 := mul_nonpos_of_nonneg_of_nonpos he30 (not_lt.mp hB)
    linarith
  have BB : B ≤ Bb := by
    simp only [B, Bb, he4]
    nlinarith
  have EE : e3 ≤ (1 - 3*s + 2*R) / 6 := by rw [he3]; linarith
  have : e3 * B ≤ (1 - 3*s + 2*R) / 6 * Bb :=
    mul_le_mul EE BB Bp.le (he30.trans EE)
  rw [hF]
  nlinarith

theorem cubic18 {s : ℝ} (s0 : 1/18 ≤ s) (s1 : s ≤ 1/5) :
    0 < 600/3125 - (1 - 3*s + 2*(2 * (1/18) * s - (1/18)^2 + (s - 2 * (1/18) + 18 * (1/18)^2) / 5))
      * (10*s^2 + 160*((1 - 6*s + 3*s^2 + 8*(2 * (1/18) * s - (1/18)^2
        + (s - 2 * (1/18) + 18 * (1/18)^2) / 5) - 6*(s^2/18))/24) - 800*18/3125) := by
  obtain ⟨u, u0, rfl⟩ : ∃ u, 0 ≤ u ∧ s = 1/18 + u := ⟨s - 1/18, by linarith, by ring⟩
  have uw : u ≤ 13/90 := by linarith
  have e : 600/3125 - (1 - 3*(1/18+u) + 2*(2 * (1/18) * (1/18+u) - (1/18)^2
      + ((1/18+u) - 2 * (1/18) + 18 * (1/18)^2) / 5))
      * (10*(1/18+u)^2 + 160*((1 - 6*(1/18+u) + 3*(1/18+u)^2 + 8*(2 * (1/18) * (1/18+u)
        - (1/18)^2 + ((1/18+u) - 2 * (1/18) + 18 * (1/18)^2) / 5) - 6*((1/18+u)^2/18))/24)
        - 800*18/3125)
      = 5350/81*u^3 - 261122/3645*u^2 + 141602419/8201250*u + 879398/7381125 := by ring
  rw [e]
  nlinarith [mul_nonneg u0 (sub_nonneg.mpr uw), pow_nonneg u0 3]

theorem cubic17 {s : ℝ} (s0 : 1/17 + 7/5000 ≤ s) (s1 : s ≤ 1/5) :
    0 < 600/3125 - (1 - 3*s + 2*(2 * (1/17) * s - (1/17)^2 + (s - 2 * (1/17) + 17 * (1/17)^2) / 5))
      * (10*s^2 + 160*((1 - 6*s + 3*s^2 + 8*(2 * (1/17) * s - (1/17)^2
        + (s - 2 * (1/17) + 17 * (1/17)^2) / 5) - 6*(s^2/17))/24) - 800*17/3125) := by
  obtain ⟨u, u0, rfl⟩ : ∃ u, 0 ≤ u ∧ s = 1/17 + 7/5000 + u := ⟨s - (1/17 + 7/5000), by linarith,
    by ring⟩
  have uw : u ≤ 11881/85000 := by linarith
  have e : 600/3125 - (1 - 3*(1/17 + 7/5000 + u) + 2*(2 * (1/17) * (1/17 + 7/5000 + u)
      - (1/17)^2 + ((1/17 + 7/5000 + u) - 2 * (1/17) + 17 * (1/17)^2) / 5))
      * (10*(1/17 + 7/5000 + u)^2 + 160*((1 - 6*(1/17 + 7/5000 + u) + 3*(1/17 + 7/5000 + u)^2
        + 8*(2 * (1/17) * (1/17 + 7/5000 + u) - (1/17)^2 + ((1/17 + 7/5000 + u) - 2 * (1/17)
        + 17 * (1/17)^2) / 5) - 6*((1/17 + 7/5000 + u)^2/17))/24) - 800*17/3125)
      = 18894/289*u^3 - 853889421/12282500*u^2 + 17565656540901/1044012500000*u
        + 1311344976155073/88741062500000000 := by ring
  rw [e]
  nlinarith [mul_nonneg u0 (sub_nonneg.mpr uw), pow_nonneg u0 3]

/-- `s ≥ 1/t` by Cauchy on the support. -/
theorem sq_ge {x : V → ℝ} (hx : x ∈ Simplex V) : 1 ≤ (supp x).card * ∑ i, x i ^ 2 := by
  have h := sum_sq_le_sum_mul_sum_of_sq_le_mul (supp x) (r := fun i => x i)
    (f := fun _ => (1 : ℝ)) (g := fun i => x i ^ 2) (fun _ _ => zero_le_one)
    (fun i _ => by positivity) (fun i _ => le_of_eq (by ring))
  have S1 : ∑ i ∈ supp x, x i = 1 := by
    have := sum_supp x id rfl; simp only [id] at this; rw [this, hx.2]
  rw [S1, sum_supp x (fun v => v ^ 2) (by norm_num), sum_const, nsmul_eq_mul, mul_one] at h
  simpa using h

/-- Common data for the close at support size `t`. -/
theorem close_at {H : Finset (Finset V)} (hc : Canc H) {x : V → ℝ} (hx : IsCovMax H x)
    (hl : 1 ≤ 3125 * poly H x) {F : ℝ}
    (hF : F = 600/3125 - (1 - 3*(∑ i, x i ^ 2) + 2*(2 * (1/((supp x).card : ℝ)) * (∑ i, x i ^ 2)
      - (1/((supp x).card : ℝ))^2 + ((∑ i, x i ^ 2) - 2 * (1/((supp x).card : ℝ))
      + ((supp x).card : ℝ) * (1/((supp x).card : ℝ))^2) / 5))
      * (10*(∑ i, x i ^ 2)^2 + 160*((1 - 6*(∑ i, x i ^ 2) + 3*(∑ i, x i ^ 2)^2
        + 8*(2 * (1/((supp x).card : ℝ)) * (∑ i, x i ^ 2) - (1/((supp x).card : ℝ))^2
        + ((∑ i, x i ^ 2) - 2 * (1/((supp x).card : ℝ)) + ((supp x).card : ℝ)
          * (1/((supp x).card : ℝ))^2) / 5) - 6*((∑ i, x i ^ 2)^2/((supp x).card : ℝ)))/24)
        - 800*((supp x).card : ℝ)/3125)) :
    F ≤ 0 := by
  have hpos : 0 < poly H x := by linarith
  have x0 := hx.1.1.1
  have hx1 := hx.1.1.2
  have tpos : (0 : ℝ) < (supp x).card := by
    have sg := sq_ge hx.1.1
    by_contra h
    have h0 : ((supp x).card : ℝ) = 0 := le_antisymm (not_lt.mp h) (Nat.cast_nonneg _)
    rw [h0, zero_mul] at sg
    linarith
  have lm := link_main hc hx hpos
  have e3 := (newton univ x).2.2
  rw [hx1] at e3
  have e4 := newton4 (supp x) x
  have S1 : ∑ i ∈ supp x, x i = 1 := by
    have := sum_supp x id rfl; simp only [id] at this; rw [this, hx1]
  rw [S1, sum_supp x (fun v => v ^ 2) (by norm_num), sum_supp x (fun v => v ^ 3) (by norm_num),
    sum_supp x (fun v => v ^ 4) (by norm_num)] at e4
  have e30 : 0 ≤ esym univ 3 x := sum_nonneg fun T _ => prod_nonneg fun k _ => x0 k
  exact close_core tpos (by linarith) (by linarith) (quart_ge hx.1.1)
    (cube_pad hc.1 hx.1 hpos _) (by linarith) e30 lm hF

/-- **No minimal-support maximiser with `3125λ ≥ 1` has support size 18.** -/
theorem not18 {H : Finset (Finset V)} (hc : Canc H) {x : V → ℝ} (hx : IsCovMax H x)
    (hl : 1 ≤ 3125 * poly H x) (ht : (supp x).card = 18) : False := by
  have hpos : 0 < poly H x := by linarith
  have c := close_at hc hx hl rfl
  have s0 := sq_ge hx.1.1
  obtain ⟨-, -, s1⟩ := moments hc.1 hx.1 hpos
  rw [ht] at c s0
  push_cast at c s0
  have := cubic18 (s := ∑ i, x i ^ 2) (by linarith) s1
  linarith

/-- **Support size 17 forces `s < 1/17 + 7/5000`.** -/
theorem near17 {H : Finset (Finset V)} (hc : Canc H) {x : V → ℝ} (hx : IsCovMax H x)
    (hl : 1 ≤ 3125 * poly H x) (ht : (supp x).card = 17) : ∑ i, x i ^ 2 < 1/17 + 7/5000 := by
  have hpos : 0 < poly H x := by linarith
  have c := close_at hc hx hl rfl
  obtain ⟨-, -, s1⟩ := moments hc.1 hx.1 hpos
  rw [ht] at c
  push_cast at c
  by_contra h
  have := cubic17 (s := ∑ i, x i ^ 2) (not_lt.mp h) s1
  linarith

end CancellativeFive.Weighted
