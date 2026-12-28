module

public import FixedProof.Locate.Tilt1

@[expose] public section

/-!
# Moments of linear functions of the holes and repeats in a tilted design
-/

open Finset LastTools
open scoped BigOperators

namespace Locate

variable {n h g : ℕ}

lemma one_add_pow_le_exp {x : ℝ} (hx : -1 ≤ x) (k : ℕ) : (1 + x) ^ k ≤ Real.exp (k * x) := by
  rw [Real.exp_nat_mul]
  exact pow_le_pow_left₀ (by linarith) (by linarith [Real.add_one_le_exp x]) k

namespace Wt
variable {f w : Fin n → ℝ} {A z : ℝ}

/-- tilting further by `φ` on the holes and `ψ` on the repeats -/
theorem tw_exp (W : Wt n h g f w A z) {H P : Finset (Fin n)} (hHP : Disjoint H P) (cH : H.card = h) (cP : P.card = g) (h2 : 2 * h ≤ n)
    {φ ψ : Fin n → ℝ} (hφ : ∀ x, 0 ≤ φ x) (hψ : ∀ x, 0 ≤ ψ x) :
    𝔼 σ, tw H P f w σ * ((∏ x ∈ H, φ (σ x)) * ∏ x ∈ P, ψ (σ x)) ≤
      Real.exp ((h : ℝ) / n * ∑ x, f x * (φ x - 1) + (g : ℝ) / n * ∑ x, w x * (ψ x - 1) + 2 * h * g / n) := by
  have n0 : (0 : ℝ) < n := by exact_mod_cast W.n0
  have h2' : 2 * (h : ℝ) ≤ n := by exact_mod_cast h2
  have hn : h < n := by have := W.n0; omega
  have e : ∀ σ : Equiv.Perm (Fin n), tw H P f w σ * ((∏ x ∈ H, φ (σ x)) * ∏ x ∈ P, ψ (σ x)) =
      (∏ x ∈ H, (fun y => f y * φ y) (σ x)) * ∏ x ∈ P, (fun y => w y * ψ y) (σ x) := fun σ => by
    unfold tw; rw [prod_mul_distrib, prod_mul_distrib]; ring
  simp only [e]
  have b := place_le hHP (by rw [Fintype.card_fin, cH]; exact hn) (f := fun y => f y * φ y) (g := fun y => w y * ψ y)
    (fun x => mul_nonneg (W.f0 x) (hφ x)) (fun x => mul_nonneg (W.w0 x) (hψ x))
  rw [Fintype.card_fin, cH, cP] at b
  refine b.trans ?_
  have tf : ∑ x, f x = n := by have := W.sf; rw [sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at this; linarith
  have tw' : ∑ x, w x = n := by have := W.sw; rw [sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at this; linarith
  have a1 : (∑ x, f x * φ x) / n = 1 + (∑ x, f x * (φ x - 1)) / n := by
    rw [show ∑ x, f x * (φ x - 1) = ∑ x, f x * φ x - ∑ x, f x by rw [← sum_sub_distrib]; exact sum_congr rfl fun x _ => by ring, tf]; field_simp; ring
  have a2 : (∑ x, w x * ψ x) / ((n : ℝ) - h) = (n / (n - h)) * (1 + (∑ x, w x * (ψ x - 1)) / n) := by
    rw [show ∑ x, w x * (ψ x - 1) = ∑ x, w x * ψ x - ∑ x, w x by rw [← sum_sub_distrib]; exact sum_congr rfl fun x _ => by ring, tw']
    have : (n : ℝ) - h ≠ 0 := by linarith
    field_simp; ring
  have p1 : 0 ≤ ∑ x, f x * φ x := sum_nonneg fun x _ => mul_nonneg (W.f0 x) (hφ x)
  have p2 : 0 ≤ ∑ x, w x * ψ x := sum_nonneg fun x _ => mul_nonneg (W.w0 x) (hψ x)
  have q1 : -1 ≤ (∑ x, f x * (φ x - 1)) / n := by
    have : 0 ≤ (∑ x, f x * φ x) / n := by positivity
    linarith
  have q2 : -1 ≤ (∑ x, w x * (ψ x - 1)) / n := by
    have : 0 ≤ (∑ x, w x * ψ x) / n := by positivity
    rw [show ∑ x, w x * (ψ x - 1) = ∑ x, w x * ψ x - ∑ x, w x by rw [← sum_sub_distrib]; exact sum_congr rfl fun x _ => by ring, tw', sub_div, div_self n0.ne']
    linarith
  have nh : (0 : ℝ) < n - h := by linarith
  have r1 : (n : ℝ) / (n - h) ≤ Real.exp (2 * h / n) := by
    refine le_trans ?_ (Real.add_one_le_exp _)
    rw [div_le_iff₀ nh]
    have hh : (0 : ℝ) ≤ h := Nat.cast_nonneg h
    have : 2 * (h : ℝ) / n * (n - h) = 2 * h - 2 * h * h / n := by field_simp
    have h3 : 2 * (h : ℝ) * h / n ≤ h := by rw [div_le_iff₀ n0]; nlinarith
    nlinarith
  rw [a1, a2, mul_pow, Real.exp_add, Real.exp_add]
  have b1 := one_add_pow_le_exp q1 h
  have b2 := one_add_pow_le_exp q2 g
  have b3 : ((n : ℝ) / (n - h)) ^ g ≤ Real.exp (2 * h * g / n) := by
    refine (pow_le_pow_left₀ (by positivity) r1 g).trans_eq ?_
    rw [← Real.exp_nat_mul]; congr 1; ring
  have e1 : (h : ℝ) * ((∑ x, f x * (φ x - 1)) / n) = h / n * ∑ x, f x * (φ x - 1) := by ring
  have e2 : (g : ℝ) * ((∑ x, w x * (ψ x - 1)) / n) = g / n * ∑ x, w x * (ψ x - 1) := by ring
  rw [e1] at b1; rw [e2] at b2
  calc _ ≤ Real.exp ((h : ℝ) / n * ∑ x, f x * (φ x - 1)) * (Real.exp (2 * h * g / n) * Real.exp ((g : ℝ) / n * ∑ x, w x * (ψ x - 1))) :=
        mul_le_mul b1 (mul_le_mul b3 b2 (pow_nonneg (by linarith) _) (Real.exp_nonneg _)) (mul_nonneg (pow_nonneg (by positivity) _) (pow_nonneg (by linarith) _)) (Real.exp_nonneg _)
    _ = _ := by ring

lemma exp_quad {x : ℝ} (hx : |x| ≤ 1) : Real.exp x - 1 ≤ x + x ^ 2 := by
  have := (abs_le.1 (Real.abs_exp_sub_one_sub_id_le hx)).2; linarith

/-- the linear and quadratic part of a tilt by `e^{λ c}` -/
lemma tilt_terms {m : ℕ} {u : Fin n → ℝ} (hu0 : ∀ x, 0 ≤ u x) (su : ∑ x, (u x - 1) = 0) {b : ℝ} (hb : 0 < b)
    (V : ((m : ℝ) / n) ^ 2 * ∑ x, (u x - 1) ^ 2 ≤ b ^ 2) (M : ∀ x, (m : ℝ) / n * u x ≤ b ^ 2) (hm : 0 ≤ (m : ℝ) / n)
    {c : Fin n → ℝ} {γ : ℝ} (hc : ∑ x, c x = 0) (hc2 : ∑ x, c x ^ 2 ≤ 1) (hγ : ∀ x, |c x| ≤ γ) (γb : γ ≤ b) (s : ℝ) (hs : |s| = 1) :
    (m : ℝ) / n * ∑ x, u x * (Real.exp (s / b * c x) - 1) ≤ 2 := by
  have l1 : ∀ x, |s / b * c x| ≤ 1 := fun x => by
    rw [abs_mul, abs_div, hs, abs_of_pos hb, div_mul_eq_mul_div, one_mul, div_le_one hb]; exact (hγ x).trans γb
  have t1 : ∑ x, u x * (Real.exp (s / b * c x) - 1) ≤ ∑ x, u x * (s / b * c x + (s / b * c x) ^ 2) :=
    sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (exp_quad (l1 x)) (hu0 x)
  have t2 : ∑ x, u x * (s / b * c x + (s / b * c x) ^ 2) = s / b * ∑ x, (u x - 1) * c x + (1 / b ^ 2) * ∑ x, u x * c x ^ 2 := by
    have : ∑ x, u x * c x = ∑ x, (u x - 1) * c x := by
      rw [show ∑ x, (u x - 1) * c x = ∑ x, u x * c x - ∑ x, c x by rw [← sum_sub_distrib]; exact sum_congr rfl fun x _ => by ring, hc, sub_zero]
    have hs2 : s ^ 2 = 1 := by rw [← sq_abs, hs, one_pow]
    rw [← this, mul_sum, mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun x _ => ?_
    rw [mul_pow, div_pow, hs2]; ring
  have cs : (∑ x, (u x - 1) * c x) ^ 2 ≤ (∑ x, (u x - 1) ^ 2) * ∑ x, c x ^ 2 := sum_mul_sq_le_sq_mul_sq _ _ _
  have t3 : (m : ℝ) / n * (s / b * ∑ x, (u x - 1) * c x) ≤ 1 := by
    have q : ((m : ℝ) / n * ∑ x, (u x - 1) * c x) ^ 2 ≤ b ^ 2 := by
      rw [mul_pow]
      calc _ ≤ ((m : ℝ) / n) ^ 2 * ((∑ x, (u x - 1) ^ 2) * 1) := by
            gcongr; exact cs.trans (mul_le_mul_of_nonneg_left hc2 (sum_nonneg fun _ _ => sq_nonneg _))
        _ ≤ _ := by rw [mul_one]; exact V
    have q2 := abs_le_of_sq_le_sq q hb.le
    have : (m : ℝ) / n * (s / b * ∑ x, (u x - 1) * c x) = s / b * ((m : ℝ) / n * ∑ x, (u x - 1) * c x) := by ring
    rw [this]
    calc _ ≤ |s / b * ((m : ℝ) / n * ∑ x, (u x - 1) * c x)| := le_abs_self _
      _ = 1 / b * |(m : ℝ) / n * ∑ x, (u x - 1) * c x| := by rw [abs_mul, abs_div, hs, abs_of_pos hb]
      _ ≤ 1 / b * b := by gcongr
      _ = 1 := by field_simp
  have t4 : (m : ℝ) / n * ((1 / b ^ 2) * ∑ x, u x * c x ^ 2) ≤ 1 := by
    have : (m : ℝ) / n * ∑ x, u x * c x ^ 2 ≤ b ^ 2 := by
      rw [mul_sum]
      calc _ ≤ ∑ x, b ^ 2 * c x ^ 2 := sum_le_sum fun x _ => by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right (M x) (sq_nonneg _)
        _ ≤ b ^ 2 * 1 := by rw [← mul_sum]; exact mul_le_mul_of_nonneg_left hc2 (sq_nonneg _)
        _ = _ := mul_one _
    rw [mul_left_comm, div_mul_eq_mul_div, one_mul, div_le_one (by positivity)]; exact this
  calc _ ≤ (m : ℝ) / n * ∑ x, u x * (s / b * c x + (s / b * c x) ^ 2) := mul_le_mul_of_nonneg_left t1 hm
    _ = _ := by rw [t2, mul_add]
    _ ≤ 2 := by linarith

lemma sq_le_cosh (x : ℝ) : x ^ 2 ≤ 2 * (Real.exp x + Real.exp (-x)) := by
  rcases le_total 0 x with hx | hx
  · have := Real.quadratic_le_exp_of_nonneg hx
    have := Real.add_one_le_exp (-x)
    nlinarith
  · have := Real.quadratic_le_exp_of_nonneg (neg_nonneg.2 hx)
    have := Real.add_one_le_exp x
    nlinarith

lemma one_add_sum_le_prod {ι : Type*} [DecidableEq ι] (K : Finset ι) {a : ι → ℝ} (ha : ∀ i, 0 ≤ a i) : 1 + ∑ i ∈ K, a i ≤ ∏ i ∈ K, (1 + a i) := by
  induction K using Finset.induction_on with
  | empty => simp
  | insert x K hx ih =>
    rw [sum_insert hx, prod_insert hx]
    have p0 : 1 ≤ ∏ i ∈ K, (1 + a i) := le_trans (by linarith [sum_nonneg fun i (_ : i ∈ K) => ha i]) ih
    nlinarith [ha x]

/-- the smallness needed below -/
structure Sm (A z b γ : ℝ) : Prop where
  b0 : 0 < b
  bb : b ^ 2 = A * z ^ 2
  γb : γ ≤ b
  b1 : 384 * b ^ 2 ≤ 1

/-- second moments of `Σ_K c(σ x)` and `Σ_K c(σ x)²`, `K` the holes or the repeats -/
theorem tw_moments (W : Wt n h g f w A z) {H P : Finset (Fin n)} (hHP : Disjoint H P) (cH : H.card = h) (cP : P.card = g)
    {c : Fin n → ℝ} {γ b : ℝ} (hc : ∑ x, c x = 0) (hc2 : ∑ x, c x ^ 2 ≤ 1) (hγ : ∀ x, |c x| ≤ γ) (B : Sm A z b γ) :
    𝔼 σ, tw H P f w σ * (∑ x ∈ H, c (σ x)) ^ 2 ≤ 84 * b ^ 2 ∧ 𝔼 σ, tw H P f w σ * (∑ x ∈ P, c (σ x)) ^ 2 ≤ 84 * b ^ 2 ∧
    𝔼 σ, tw H P f w σ * ∑ x ∈ H, c (σ x) ^ 2 ≤ 21 * b ^ 2 ∧ 𝔼 σ, tw H P f w σ * ∑ x ∈ P, c (σ x) ^ 2 ≤ 21 * b ^ 2 := by
  have n0 : (0 : ℝ) < n := by exact_mod_cast W.n0
  have b0 := B.b0
  have hgn : 2 * (h : ℝ) * g / n ≤ 1 / 96 := by
    have := W.hg; rw [← B.bb] at this
    have : 2 * (h : ℝ) * g / n = 2 * ((h : ℝ) * g / n) := by ring
    linarith [B.b1]
  have h2 : 2 * h ≤ n := by
    have := W.hh; rw [← B.bb, div_le_iff₀ n0] at this
    have : 2 * (h : ℝ) ≤ n := by nlinarith [B.b1]
    exact_mod_cast this
  have Vf : ((h : ℝ) / n) ^ 2 * ∑ x, (f x - 1) ^ 2 ≤ b ^ 2 := B.bb ▸ W.Vf
  have Vw : ((g : ℝ) / n) ^ 2 * ∑ x, (w x - 1) ^ 2 ≤ b ^ 2 := B.bb ▸ W.Vw
  have Mf : ∀ x, (h : ℝ) / n * f x ≤ b ^ 2 := fun x => B.bb ▸ W.mf x
  have Mw : ∀ x, (g : ℝ) / n * w x ≤ b ^ 2 := fun x => B.bb ▸ W.mw x
  have e3 : Real.exp 3 ≤ 21 := by
    have := Real.exp_one_lt_d9
    have h3 : Real.exp 3 = Real.exp 1 ^ 3 := by rw [← Real.exp_nat_mul]; norm_num
    rw [h3]
    calc Real.exp 1 ^ 3 ≤ (2.7182818286 : ℝ) ^ 3 := pow_le_pow_left₀ (Real.exp_pos 1).le this.le 3
      _ ≤ 21 := by norm_num
  have tw0 := tw_nonneg (H := H) (P := P) W.f0 W.w0
  have one : ∀ x : Fin n, (1 : ℝ) - 1 = 0 := fun _ => sub_self 1
  -- linear functions
  have lin : ∀ (K : Finset (Fin n)) (m : ℕ) (u : Fin n → ℝ), (∀ x, 0 ≤ u x) → ∑ x, (u x - 1) = 0 →
      ((m : ℝ) / n) ^ 2 * ∑ x, (u x - 1) ^ 2 ≤ b ^ 2 → (∀ x, (m : ℝ) / n * u x ≤ b ^ 2) →
      (∀ s : ℝ, |s| = 1 → 𝔼 σ, tw H P f w σ * Real.exp (s / b * ∑ x ∈ K, c (σ x)) ≤
        Real.exp ((m : ℝ) / n * ∑ x, u x * (Real.exp (s / b * c x) - 1) + 2 * h * g / n)) →
      𝔼 σ, tw H P f w σ * (∑ x ∈ K, c (σ x)) ^ 2 ≤ 84 * b ^ 2 := by
    intro K m u u0 su V M ex
    have t : ∀ s : ℝ, |s| = 1 → 𝔼 σ, tw H P f w σ * Real.exp (s / b * ∑ x ∈ K, c (σ x)) ≤ Real.exp 3 := fun s hs => by
      refine (ex s hs).trans (Real.exp_le_exp.2 ?_)
      have := tilt_terms u0 su b0 V M (by positivity) hc hc2 hγ B.γb s hs
      linarith
    have t1 := t 1 (by norm_num)
    have t2 := t (-1) (by norm_num)
    have pt : ∀ σ, tw H P f w σ * (∑ x ∈ K, c (σ x)) ^ 2 ≤ 2 * b ^ 2 * (tw H P f w σ * Real.exp (1 / b * ∑ x ∈ K, c (σ x)) + tw H P f w σ * Real.exp (-1 / b * ∑ x ∈ K, c (σ x))) := fun σ => by
      have := sq_le_cosh (1 / b * ∑ x ∈ K, c (σ x))
      have e : -(1 / b * ∑ x ∈ K, c (σ x)) = -1 / b * ∑ x ∈ K, c (σ x) := by ring
      rw [e, mul_pow, div_pow, one_pow] at this
      have := mul_le_mul_of_nonneg_left this (mul_nonneg (tw0 σ) (sq_nonneg b))
      have e2 : tw H P f w σ * b ^ 2 * (1 / b ^ 2 * (∑ x ∈ K, c (σ x)) ^ 2) = tw H P f w σ * (∑ x ∈ K, c (σ x)) ^ 2 := by field_simp
      rw [e2] at this; linarith
    refine (ex_mono pt).trans ?_
    rw [ex_mul, ex_add]
    nlinarith [sq_nonneg b]
  have ps : ∀ (K : Finset (Fin n)) (v : Fin n → ℝ) (σ : Equiv.Perm (Fin n)), ∏ x ∈ K, Real.exp (v (σ x)) = Real.exp (∑ x ∈ K, v (σ x)) := fun K v σ =>
    (Real.exp_sum K fun x => v (σ x)).symm
  refine ⟨lin H h f W.f0 W.sf Vf Mf fun s hs => ?_, lin P g w W.w0 W.sw Vw Mw fun s hs => ?_, ?_, ?_⟩
  · have := W.tw_exp hHP cH cP h2 (φ := fun y => Real.exp (s / b * c y)) (ψ := fun _ => 1) (fun _ => (Real.exp_pos _).le) (fun _ => zero_le_one)
    simp only [prod_const_one, mul_one, sub_self, mul_zero, sum_const_zero, add_zero] at this
    simpa only [← Real.exp_sum, mul_sum] using this
  · have := W.tw_exp hHP cH cP h2 (φ := fun _ => 1) (ψ := fun y => Real.exp (s / b * c y)) (fun _ => zero_le_one) (fun _ => (Real.exp_pos _).le)
    simp only [prod_const_one, one_mul, sub_self, mul_zero, sum_const_zero, zero_add] at this
    simpa only [← Real.exp_sum, mul_sum] using this
  · have := W.tw_exp hHP cH cP h2 (φ := fun y => 1 + c y ^ 2 / b ^ 2) (ψ := fun _ => 1) (fun _ => by positivity) (fun _ => zero_le_one)
    simp only [prod_const_one, mul_one, sub_self, mul_zero, sum_const_zero, add_zero, add_sub_cancel_left] at this
    have q : (h : ℝ) / n * ∑ x, f x * (c x ^ 2 / b ^ 2) ≤ 1 := by
      have : (h : ℝ) / n * ∑ x, f x * c x ^ 2 ≤ b ^ 2 := by
        rw [mul_sum]
        calc _ ≤ ∑ x, b ^ 2 * c x ^ 2 := sum_le_sum fun x _ => by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right (Mf x) (sq_nonneg _)
          _ ≤ b ^ 2 * 1 := by rw [← mul_sum]; exact mul_le_mul_of_nonneg_left hc2 (sq_nonneg _)
          _ = _ := mul_one _
      have e : (h : ℝ) / n * ∑ x, f x * (c x ^ 2 / b ^ 2) = ((h : ℝ) / n * ∑ x, f x * c x ^ 2) / b ^ 2 := by
        rw [mul_div_assoc, sum_div]; congr 1; exact sum_congr rfl fun x _ => by ring
      rw [e, div_le_one (by positivity)]; exact this
    have t := this.trans (Real.exp_le_exp.2 (show _ ≤ (3 : ℝ) by linarith))
    have pt : ∀ σ, tw H P f w σ * ∑ x ∈ H, c (σ x) ^ 2 ≤ b ^ 2 * (tw H P f w σ * ∏ x ∈ H, (1 + c (σ x) ^ 2 / b ^ 2)) := fun σ => by
      have := one_add_sum_le_prod H (a := fun x => c (σ x) ^ 2 / b ^ 2) fun x => by positivity
      have e : ∑ x ∈ H, c (σ x) ^ 2 / b ^ 2 = (∑ x ∈ H, c (σ x) ^ 2) / b ^ 2 := (sum_div _ _ _).symm
      rw [e] at this
      have := mul_le_mul_of_nonneg_left this (mul_nonneg (tw0 σ) (sq_nonneg b))
      have e2 : tw H P f w σ * b ^ 2 * (1 + (∑ x ∈ H, c (σ x) ^ 2) / b ^ 2) = tw H P f w σ * b ^ 2 + tw H P f w σ * ∑ x ∈ H, c (σ x) ^ 2 := by field_simp
      nlinarith [mul_nonneg (tw0 σ) (sq_nonneg b)]
    refine (ex_mono pt).trans ?_
    rw [ex_mul]; nlinarith [sq_nonneg b]
  · have := W.tw_exp hHP cH cP h2 (φ := fun _ => 1) (ψ := fun y => 1 + c y ^ 2 / b ^ 2) (fun _ => zero_le_one) (fun _ => by positivity)
    simp only [prod_const_one, one_mul, sub_self, mul_zero, sum_const_zero, zero_add, add_sub_cancel_left] at this
    have q : (g : ℝ) / n * ∑ x, w x * (c x ^ 2 / b ^ 2) ≤ 1 := by
      have : (g : ℝ) / n * ∑ x, w x * c x ^ 2 ≤ b ^ 2 := by
        rw [mul_sum]
        calc _ ≤ ∑ x, b ^ 2 * c x ^ 2 := sum_le_sum fun x _ => by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right (Mw x) (sq_nonneg _)
          _ ≤ b ^ 2 * 1 := by rw [← mul_sum]; exact mul_le_mul_of_nonneg_left hc2 (sq_nonneg _)
          _ = _ := mul_one _
      have e : (g : ℝ) / n * ∑ x, w x * (c x ^ 2 / b ^ 2) = ((g : ℝ) / n * ∑ x, w x * c x ^ 2) / b ^ 2 := by
        rw [mul_div_assoc, sum_div]; congr 1; exact sum_congr rfl fun x _ => by ring
      rw [e, div_le_one (by positivity)]; exact this
    have t := this.trans (Real.exp_le_exp.2 (show _ ≤ (3 : ℝ) by linarith))
    have pt : ∀ σ, tw H P f w σ * ∑ x ∈ P, c (σ x) ^ 2 ≤ b ^ 2 * (tw H P f w σ * ∏ x ∈ P, (1 + c (σ x) ^ 2 / b ^ 2)) := fun σ => by
      have := one_add_sum_le_prod P (a := fun x => c (σ x) ^ 2 / b ^ 2) fun x => by positivity
      have e : ∑ x ∈ P, c (σ x) ^ 2 / b ^ 2 = (∑ x ∈ P, c (σ x) ^ 2) / b ^ 2 := (sum_div _ _ _).symm
      rw [e] at this
      have := mul_le_mul_of_nonneg_left this (mul_nonneg (tw0 σ) (sq_nonneg b))
      have e2 : tw H P f w σ * b ^ 2 * (1 + (∑ x ∈ P, c (σ x) ^ 2) / b ^ 2) = tw H P f w σ * b ^ 2 + tw H P f w σ * ∑ x ∈ P, c (σ x) ^ 2 := by field_simp
      nlinarith [mul_nonneg (tw0 σ) (sq_nonneg b)]
    refine (ex_mono pt).trans ?_
    rw [ex_mul]; nlinarith [sq_nonneg b]

end Wt

end Locate
