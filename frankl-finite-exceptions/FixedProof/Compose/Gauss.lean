module

public import FixedProof.Compose.Weight

@[expose] public section

/-! The Gaussian weight `exp(-a Σ x_l²)` and its derivatives: decay `1 / (1 + ‖x‖²)` (used for Corollary 59). -/
open Finset
open scoped BigOperators

namespace Last.Comp
variable {ι : Type*} [Fintype ι]

/-- polynomial growth of degree `k` of a function and of its derivatives up to order `n` -/
def Poly : ℕ → ℕ → ℝ → ((ι → ℝ) → ℝ) → Prop
  | 0, k, C, p => ∀ x, |p x| ≤ C * (1 + ‖x‖) ^ k
  | n + 1, k, C, p => (∀ x, |p x| ≤ C * (1 + ‖x‖) ^ k) ∧ Differentiable ℝ p ∧ ∀ ν : ι → ℝ, ‖ν‖ ≤ 1 → Poly n k C (fun x => fderiv ℝ p x ν)

theorem Poly.b {n k : ℕ} {C : ℝ} {p : (ι → ℝ) → ℝ} (h : Poly n k C p) (x : ι → ℝ) : |p x| ≤ C * (1 + ‖x‖) ^ k := by
  cases n with
  | zero => exact h x
  | succ n => exact h.1 x

theorem Poly.down : ∀ {n k : ℕ} {C : ℝ} {p : (ι → ℝ) → ℝ}, Poly (n + 1) k C p → Poly n k C p
  | 0, _, _, _, h => h.1
  | _ + 1, _, _, _, h => ⟨h.1, h.2.1, fun ν hν => (h.2.2 ν hν).down⟩

theorem Poly.mono {C C' : ℝ} (hC : C ≤ C') {k k' : ℕ} (hk : k ≤ k') : ∀ {n : ℕ} {p : (ι → ℝ) → ℝ}, Poly n k C p → Poly n k' C' p := by
  have key : ∀ (p : (ι → ℝ) → ℝ), (∀ x, |p x| ≤ C * (1 + ‖x‖) ^ k) → ∀ x, |p x| ≤ C' * (1 + ‖x‖) ^ k' := fun p h x => by
    have h1 : (1 : ℝ) ≤ 1 + ‖x‖ := by have := norm_nonneg x; linarith
    have h2 : (1 + ‖x‖) ^ k ≤ (1 + ‖x‖) ^ k' := pow_le_pow_right₀ h1 hk
    have C0 : 0 ≤ C := by have := (abs_nonneg _).trans (h x); exact nonneg_of_mul_nonneg_left this (by positivity)
    calc |p x| ≤ C * (1 + ‖x‖) ^ k := h x
      _ ≤ C' * (1 + ‖x‖) ^ k' := mul_le_mul hC h2 (by positivity) (C0.trans hC)
  intro n
  induction n with
  | zero => exact fun {p} h => key p h
  | succ n ih => exact fun {p} h => ⟨key p h.1, h.2.1, fun ν hν => ih (h.2.2 ν hν)⟩

theorem Poly.add {k : ℕ} {C C' : ℝ} : ∀ {n : ℕ} {p q : (ι → ℝ) → ℝ}, Poly n k C p → Poly n k C' q → Poly n k (C + C') (fun x => p x + q x)
  | 0, _, _, h, h' => fun x => (abs_add_le _ _).trans (by have := h x; have := h' x; linarith)
  | n + 1, p, q, h, h' => ⟨fun x => (abs_add_le _ _).trans (by have := h.1 x; have := h'.1 x; linarith), h.2.1.add h'.2.1, fun ν hν => by
      have : (fun x => fderiv ℝ (fun x => p x + q x) x ν) = fun x => fderiv ℝ p x ν + fderiv ℝ q x ν := by
        funext x; rw [fderiv_fun_add (h.2.1 x) (h'.2.1 x)]; rfl
      rw [this]; exact (h.2.2 ν hν).add (h'.2.2 ν hν)⟩

theorem Poly.mul {k k' : ℕ} : ∀ {n : ℕ} {C C' : ℝ} {p q : (ι → ℝ) → ℝ}, Poly n k C p → Poly n k' C' q → Poly n (k + k') (2 ^ n * C * C') (fun x => p x * q x)
  | 0, C, C', p, q, h, h' => fun x => by
      rw [abs_mul, pow_add]
      have C0 : 0 ≤ C := by have := (abs_nonneg _).trans (h x); exact nonneg_of_mul_nonneg_left this (by positivity)
      calc |p x| * |q x| ≤ (C * (1 + ‖x‖) ^ k) * (C' * (1 + ‖x‖) ^ k') := mul_le_mul (h x) (h' x) (abs_nonneg _) (by positivity)
        _ = _ := by ring
  | n + 1, C, C', p, q, h, h' => by
      have C0 : 0 ≤ C := by have := (abs_nonneg _).trans (h.1 0); exact nonneg_of_mul_nonneg_left this (by positivity)
      have C0' : 0 ≤ C' := by have := (abs_nonneg _).trans (h'.1 0); exact nonneg_of_mul_nonneg_left this (by positivity)
      refine ⟨fun x => ?_, h.2.1.mul h'.2.1, fun ν hν => ?_⟩
      · rw [abs_mul, pow_add]
        have : (1 : ℝ) ≤ 2 ^ (n + 1) := one_le_pow₀ (by norm_num)
        calc |p x| * |q x| ≤ (C * (1 + ‖x‖) ^ k) * (C' * (1 + ‖x‖) ^ k') := mul_le_mul (h.1 x) (h'.1 x) (abs_nonneg _) (by positivity)
          _ = 1 * C * C' * ((1 + ‖x‖) ^ k * (1 + ‖x‖) ^ k') := by ring
          _ ≤ 2 ^ (n + 1) * C * C' * ((1 + ‖x‖) ^ k * (1 + ‖x‖) ^ k') := by gcongr
          _ = _ := by ring
      · have e : (fun x => fderiv ℝ (fun x => p x * q x) x ν) = fun x => fderiv ℝ p x ν * q x + p x * fderiv ℝ q x ν := by
          funext x; rw [fderiv_fun_mul (h.2.1 x) (h'.2.1 x)]; simp only [_root_.add_apply, _root_.smul_apply, smul_eq_mul]; ring
        rw [e]
        have := ((h.2.2 ν hν).mul h'.down).add (h.down.mul (h'.2.2 ν hν))
        refine this.mono (le_of_eq (by ring)) le_rfl

theorem Poly.const (c : ℝ) : ∀ {n : ℕ}, Poly n 0 |c| (fun _ : ι → ℝ => c)
  | 0 => fun _ => by simp
  | n + 1 => ⟨fun _ => by simp, differentiable_const c, fun ν _ => by
      have : (fun x : ι → ℝ => fderiv ℝ (fun _ : ι → ℝ => c) x ν) = fun _ => 0 := by funext x; simp
      rw [this]; exact (by simpa using (Poly.const 0 (n := n)) : Poly n 0 0 fun _ => (0 : ℝ)).mono (abs_nonneg c) le_rfl⟩

theorem abs_dot_le (x ν : ι → ℝ) (hν : ‖ν‖ ≤ 1) : |∑ l, x l * ν l| ≤ Fintype.card ι * ‖x‖ := by
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc ∑ l, |x l * ν l| ≤ ∑ _l : ι, ‖x‖ := sum_le_sum fun l _ => by
        rw [abs_mul]
        have h1 : |x l| ≤ ‖x‖ := by have := norm_le_pi_norm x l; rwa [Real.norm_eq_abs] at this
        have h2 : |ν l| ≤ 1 := by have := (norm_le_pi_norm ν l).trans hν; rwa [Real.norm_eq_abs] at this
        nlinarith [abs_nonneg (x l), abs_nonneg (ν l)]
    _ = _ := by rw [sum_const, card_univ, nsmul_eq_mul]

theorem hasFDerivAt_dot (ν : ι → ℝ) (x : ι → ℝ) : HasFDerivAt (fun x : ι → ℝ => ∑ l, x l * ν l) (∑ l, ν l • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι => ℝ) l) x := by
  have : (fun x : ι → ℝ => ∑ l, x l * ν l) = ⇑(∑ l, ν l • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι => ℝ) l) := by
    funext x; simp [mul_comm]
  rw [this]; exact ContinuousLinearMap.hasFDerivAt _

theorem fderiv_dot (ν μ x : ι → ℝ) : fderiv ℝ (fun x : ι → ℝ => ∑ l, x l * ν l) x μ = ∑ l, μ l * ν l := by
  rw [(hasFDerivAt_dot ν x).fderiv]; simp [mul_comm]

theorem Poly.dot (ν : ι → ℝ) (hν : ‖ν‖ ≤ 1) : ∀ {n : ℕ}, Poly n 1 (Fintype.card ι) (fun x : ι → ℝ => ∑ l, x l * ν l)
  | 0 => fun x => (abs_dot_le x ν hν).trans (by rw [pow_one]; have := norm_nonneg x; gcongr; linarith)
  | n + 1 => ⟨fun x => (abs_dot_le x ν hν).trans (by rw [pow_one]; have := norm_nonneg x; gcongr; linarith),
      fun x => (hasFDerivAt_dot ν x).differentiableAt, fun μ hμ => by
      have e : (fun x => fderiv ℝ (fun x : ι → ℝ => ∑ l, x l * ν l) x μ) = fun _ => ∑ l, μ l * ν l := by funext x; rw [fderiv_dot]
      rw [e]
      have c := Poly.const (ι := ι) (∑ l, μ l * ν l) (n := n)
      refine c.mono ?_ (by norm_num)
      have := abs_dot_le μ ν hν
      have : Fintype.card ι * ‖μ‖ ≤ Fintype.card ι := mul_le_of_le_one_right (by positivity) hμ
      linarith⟩

/-- the Gaussian factor -/
noncomputable def gw (a : ℝ) (x : ι → ℝ) : ℝ := Real.exp (-a * ∑ l, x l ^ 2)

theorem hasFDerivAt_gw (a : ℝ) (x : ι → ℝ) : HasFDerivAt (gw a) (gw a x • (-a * 2) • ∑ l, x l • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι => ℝ) l) x := by
  have h : HasFDerivAt (fun x : ι → ℝ => ∑ l, x l ^ 2) (∑ l, (2 * x l) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι => ℝ) l) x := by
    refine HasFDerivAt.fun_sum (𝕜 := ℝ) (u := univ) (A := fun l (x : ι → ℝ) => x l ^ 2) fun l _ => ?_
    have := (hasFDerivAt_apply (𝕜 := ℝ) (F' := fun _ : ι => ℝ) l x).pow 2
    convert this using 1; ext y; simp
  have := (h.const_mul (-a)).exp
  unfold gw
  convert this using 1
  ext y; simp [Finset.mul_sum]; ring_nf

theorem fderiv_gw (a : ℝ) (x ν : ι → ℝ) : fderiv ℝ (gw a) x ν = gw a x * (-a * 2) * ∑ l, x l * ν l := by
  rw [(hasFDerivAt_gw a x).fderiv]; simp [mul_assoc]

theorem sq_norm_le (x : ι → ℝ) : ‖x‖ ^ 2 ≤ ∑ l, x l ^ 2 := by
  have h : ‖x‖ ≤ √(∑ l, x l ^ 2) := (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).mpr fun l => by
    rw [Real.norm_eq_abs, ← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt (single_le_sum (f := fun l => x l ^ 2) (fun _ _ => sq_nonneg _) (mem_univ l))
  have := pow_le_pow_left₀ (norm_nonneg x) h 2
  rwa [Real.sq_sqrt (sum_nonneg fun _ _ => sq_nonneg _)] at this

/-- the constant of the decay -/
noncomputable def kd (k : ℕ) (a : ℝ) : ℝ := 4 ^ (k + 1) * (1 + (k + 1).factorial / a ^ (k + 1))

theorem decay {a : ℝ} (ha : 0 < a) (k : ℕ) (t : ℝ) (ht : 0 ≤ t) : (1 + t) ^ k * Real.exp (-a * t ^ 2) ≤ kd k a / (1 + t ^ 2) := by
  set j := k + 1 with hj
  have e0 := Real.exp_pos (a * t ^ 2)
  have h1 : (1 + t) ^ k * (1 + t ^ 2) ≤ (1 + t) ^ (2 * j) := by
    have : (1 + t ^ 2) ≤ (1 + t) ^ 2 := by nlinarith
    calc (1 + t) ^ k * (1 + t ^ 2) ≤ (1 + t) ^ k * (1 + t) ^ 2 := by gcongr
      _ = (1 + t) ^ (k + 2) := by ring
      _ ≤ _ := pow_le_pow_right₀ (by linarith) (by omega)
  have h2 : (1 + t) ^ (2 * j) ≤ 2 ^ j * (1 + t ^ 2) ^ j := by
    rw [pow_mul, ← mul_pow]; exact pow_le_pow_left₀ (by positivity) (by nlinarith [sq_nonneg (1 - t)]) j
  have h3 : (1 + t ^ 2) ^ j ≤ 2 ^ j * (1 + j.factorial / a ^ j) * Real.exp (a * t ^ 2) := by
    have s1 : (1 + t ^ 2) ^ j ≤ 2 ^ j * (1 + (t ^ 2) ^ j) := by
      rcases le_total (t ^ 2) 1 with h | h
      · have : (1 + t ^ 2) ^ j ≤ 2 ^ j := pow_le_pow_left₀ (by positivity) (by linarith) j
        nlinarith [pow_nonneg (sq_nonneg t) j, pow_pos (two_pos : (0:ℝ) < 2) j]
      · have : (1 + t ^ 2) ^ j ≤ (2 * t ^ 2) ^ j := pow_le_pow_left₀ (by positivity) (by linarith) j
        rw [mul_pow] at this; nlinarith [pow_pos (two_pos : (0:ℝ) < 2) j]
    have s2 : (t ^ 2) ^ j ≤ j.factorial / a ^ j * Real.exp (a * t ^ 2) := by
      have := Real.pow_div_factorial_le_exp (a * t ^ 2) (by positivity) j
      rw [div_le_iff₀ (by positivity), mul_pow] at this
      rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]; linarith
    have s3 : 1 ≤ Real.exp (a * t ^ 2) := Real.one_le_exp (by positivity)
    have : (0 : ℝ) ≤ j.factorial / a ^ j := by positivity
    calc _ ≤ 2 ^ j * (1 + (t ^ 2) ^ j) := s1
      _ ≤ 2 ^ j * (Real.exp (a * t ^ 2) + j.factorial / a ^ j * Real.exp (a * t ^ 2)) := by gcongr
      _ = _ := by ring
  rw [le_div_iff₀ (by positivity)]
  have ee : Real.exp (-a * t ^ 2) * Real.exp (a * t ^ 2) = 1 := by rw [← Real.exp_add]; simp
  have key : (1 + t) ^ k * (1 + t ^ 2) ≤ kd k a * Real.exp (a * t ^ 2) := by
    unfold kd
    calc _ ≤ 2 ^ j * (2 ^ j * (1 + j.factorial / a ^ j) * Real.exp (a * t ^ 2)) := h1.trans (h2.trans (by gcongr))
      _ = _ := by rw [show (4 : ℝ) ^ (k + 1) = 2 ^ j * 2 ^ j by rw [hj, ← mul_pow]; norm_num]; ring
  calc (1 + t) ^ k * Real.exp (-a * t ^ 2) * (1 + t ^ 2) = (1 + t) ^ k * (1 + t ^ 2) * Real.exp (-a * t ^ 2) := by ring
    _ ≤ kd k a * Real.exp (a * t ^ 2) * Real.exp (-a * t ^ 2) := mul_le_mul_of_nonneg_right key (Real.exp_nonneg _)
    _ = kd k a := by rw [mul_assoc, mul_comm (Real.exp _), ee, mul_one]

theorem gw_le {a : ℝ} (ha : 0 < a) (x : ι → ℝ) : gw a x ≤ Real.exp (-a * ‖x‖ ^ 2) := by
  unfold gw; exact Real.exp_le_exp.mpr (by nlinarith [sq_norm_le x])

/-- a polynomial times the Gaussian factor has decaying derivatives -/
theorem poly_wt {a : ℝ} (ha : 0 < a) : ∀ n k : ℕ, ∃ K : ℝ, 0 ≤ K ∧ ∀ (C : ℝ) (p : (ι → ℝ) → ℝ), 0 ≤ C → Poly n k C p → Wt n (fun x => p x * gw a x) (K * C) := by
  have top : ∀ (k : ℕ) (C : ℝ) (p : (ι → ℝ) → ℝ), (∀ x, |p x| ≤ C * (1 + ‖x‖) ^ k) → ∀ x, |p x * gw a x| ≤ kd k a * C / (1 + ‖x‖ ^ 2) := fun k C p h x => by
    have g0 : 0 ≤ gw a x := (Real.exp_pos _).le
    have C0 : 0 ≤ C := by have := (abs_nonneg _).trans (h x); exact nonneg_of_mul_nonneg_left this (by positivity)
    rw [abs_mul, abs_of_nonneg g0]
    calc |p x| * gw a x ≤ C * (1 + ‖x‖) ^ k * Real.exp (-a * ‖x‖ ^ 2) := mul_le_mul (h x) (gw_le ha x) g0 (by positivity)
      _ = C * ((1 + ‖x‖) ^ k * Real.exp (-a * ‖x‖ ^ 2)) := by ring
      _ ≤ C * (kd k a / (1 + ‖x‖ ^ 2)) := mul_le_mul_of_nonneg_left (decay ha k _ (norm_nonneg x)) C0
      _ = _ := by ring
  have kd0 : ∀ k, 0 ≤ kd k a := fun k => by unfold kd; positivity
  intro n
  induction n with
  | zero => exact fun k => ⟨kd k a, kd0 k, fun C p _ h => top k C p h⟩
  | succ n ih =>
    intro k
    obtain ⟨K', K0, hK'⟩ := ih (k + 1)
    set c₁ : ℝ := 1 + 2 ^ n * 2 ^ n * (a * 2) * Fintype.card ι
    have c₁0 : 0 ≤ c₁ := by positivity
    refine ⟨max (kd k a) (K' * c₁), le_max_of_le_left (kd0 k), fun C p C0 h => ⟨fun x => (top k C p h.1 x).trans ?_,
      fun x => (h.2.1 x).mul (hasFDerivAt_gw a x).differentiableAt, fun ν hν => ?_⟩⟩
    · exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _) C0) (by positivity)
    · have e : (fun x => fderiv ℝ (fun x => p x * gw a x) x ν) = fun x => (fderiv ℝ p x ν + (-(a * 2)) * (p x * ∑ l, x l * ν l)) * gw a x := by
        funext x
        rw [fderiv_fun_mul (h.2.1 x) (hasFDerivAt_gw a x).differentiableAt]
        simp only [_root_.add_apply, _root_.smul_apply, smul_eq_mul]
        rw [fderiv_gw]; ring
      rw [e]
      have q1 : Poly n (k + 1) C (fun x => fderiv ℝ p x ν) := (h.2.2 ν hν).mono le_rfl (by omega)
      have q2 : Poly n (k + 1) (2 ^ n * |-(a * 2)| * (2 ^ n * C * Fintype.card ι)) (fun x => -(a * 2) * (p x * ∑ l, x l * ν l)) := by
        have := (@Poly.const ι _ (-(a * 2)) n).mul (h.down.mul (Poly.dot ν hν (n := n)))
        exact this.mono le_rfl (by omega)
      have q3 := q1.add q2
      have := hK' _ _ (by positivity) q3
      refine this.mono ?_
      rw [abs_neg, abs_of_pos (by positivity : (0 : ℝ) < a * 2)]
      calc K' * (C + 2 ^ n * (a * 2) * (2 ^ n * C * Fintype.card ι)) = K' * c₁ * C := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) C0

/-- the Gaussian factor has three decaying derivatives -/
theorem gw_wt {a : ℝ} (ha : 0 < a) : ∃ K : ℝ, Wt 3 (gw (ι := ι) a) K := by
  obtain ⟨K, _, hK⟩ := poly_wt (ι := ι) ha 3 0
  have := hK 1 (fun _ => 1) zero_le_one (by simpa using Poly.const (ι := ι) 1 (n := 3))
  exact ⟨K * 1, by simpa using this⟩

end Last.Comp
