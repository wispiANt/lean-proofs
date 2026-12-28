module

public import FixedProof.Compose.Layer
public import FixedProof.Greedy.CoreB

@[expose] public section

/-! Tails of a cutoff with bounded sixteenth moment, summed over the clip. -/
open Finset
open scoped BigOperators Pointwise

namespace Last.Comp
open Greedy
variable {M M' : ℕ} {Δ : Type*} [Fintype Δ] {ω : Δ → ℝ}

theorem Ew_Av (Φ : Δ → Equiv.Perm (Fin M) → Equiv.Perm (Fin M') → ℝ) : Ew M M' ω Φ = ∑ δ, ω δ * Av (Φ δ) := rfl

/-- the L⁴ norms of single designations -/
theorem sum_m4 (h0 : ∀ δ, 0 ≤ ω δ) (h1 : ∑ δ, ω δ ≤ 1) (f : Δ → Equiv.Perm (Fin M) → Equiv.Perm (Fin M') → ℝ) :
    ∑ δ, ω δ * m4 (f δ) ≤ √√(Ew M M' ω fun δ π π' => f δ π π' ^ 4) := by
  have := sum_two h0 h1 (fun _ => 1) (fun δ => Av fun π π' => f δ π π' ^ 4) (fun _ => zero_le_one) fun δ => Av_nonneg fun _ _ => by positivity
  simp only [Real.sqrt_one, one_mul, mul_one] at this
  exact this.trans (mul_le_of_le_one_left (Real.sqrt_nonneg _) (Real.sqrt_le_one.mpr h1))

theorem Ew_sq_le (h0 : ∀ δ, 0 ≤ ω δ) (h1 : ∑ δ, ω δ ≤ 1) (f : Δ → Equiv.Perm (Fin M) → Equiv.Perm (Fin M') → ℝ) :
    Ew M M' ω f ≤ √(Ew M M' ω fun δ π π' => f δ π π' ^ 2) := by
  have key := Real.sum_sqrt_mul_sqrt_le univ (f := ω) (g := fun δ => ω δ * Av fun π π' => f δ π π' ^ 2) h0 fun δ => mul_nonneg (h0 δ) (Av_nonneg fun _ _ => sq_nonneg _)
  refine (sum_le_sum fun δ _ => ?_).trans (key.trans (mul_le_of_le_one_left (Real.sqrt_nonneg _) (Real.sqrt_le_one.mpr h1)))
  rw [Real.sqrt_mul (h0 δ), ← mul_assoc, Real.mul_self_sqrt (h0 δ)]
  refine mul_le_mul_of_nonneg_left (Real.le_sqrt_of_sq_le ?_) (h0 δ)
  exact (avg_sq_le _).trans (avg_mono fun π _ => avg_sq_le _)

/-- the constant of the tails -/
noncomputable def ct (Q : ℝ) : ℝ := 16 * (1 + √√√Q) ^ 2

theorem ct_pos (Q : ℝ) : 0 < ct Q := by unfold ct; positivity

theorem tail4 {S Q x : ℝ} (hS : 1 ≤ S) (hQ : 0 ≤ Q) (q : ℕ) (h1 : x ≤ 1) (h2 : ((q : ℝ) + 1) ^ 16 * x ≤ Q * S ^ 16) :
    √√x ≤ ct Q * S ^ 4 * (1 / (S + q) ^ 4) := by
  have s0 : 0 < S := by linarith
  have h3 : ((q : ℝ) + 1) ^ 4 * √√x ≤ √√Q * S ^ 4 := by
    have := Real.sqrt_le_sqrt (Real.sqrt_le_sqrt h2)
    rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity), Real.sqrt_mul hQ, Real.sqrt_mul (Real.sqrt_nonneg _),
      show ((q : ℝ) + 1) ^ 16 = (((q : ℝ) + 1) ^ 8) ^ 2 by ring, Real.sqrt_sq (by positivity), show ((q : ℝ) + 1) ^ 8 = (((q : ℝ) + 1) ^ 4) ^ 2 by ring, Real.sqrt_sq (by positivity),
      show S ^ 16 = (S ^ 8) ^ 2 by ring, Real.sqrt_sq (by positivity), show S ^ 8 = (S ^ 4) ^ 2 by ring, Real.sqrt_sq (by positivity)] at this
    exact this
  have h4 := sqrt_tail hS (Real.sqrt_nonneg √Q) q (Real.sqrt_le_one.mpr (Real.sqrt_le_one.mpr h1)) h3
  have h5 := pow_le_pow_left₀ (Real.sqrt_nonneg _) h4 2
  rw [Real.sq_sqrt (Real.sqrt_nonneg _)] at h5
  refine h5.trans_eq ?_
  unfold ct; field_simp; ring

theorem tails4 {S Q : ℝ} (hS : 1 ≤ S) (hQ : 0 ≤ Q) (N : ℕ) (x : ℕ → ℝ) (h1 : ∀ q, x q ≤ 1) (h2 : ∀ q : ℕ, ((q : ℝ) + 1) ^ 16 * x q ≤ Q * S ^ 16) :
    ∑ q ∈ range N, √√(x q) ≤ 2 * ct Q * S ∧ ∑ q ∈ range N, ((q : ℝ) + 1) * √√(x q) ≤ 2 * ct Q * S ^ 2 := by
  have s0 : 0 < S := by linarith
  have c0 := ct_pos Q
  have b : ∀ q : ℕ, (0 : ℝ) < S + q := fun q => by positivity
  constructor
  · calc _ ≤ ∑ q ∈ range N, ct Q * S ^ 2 * (1 / (S + q) ^ 2) := sum_le_sum fun q _ => (tail4 hS hQ q (h1 q) (h2 q)).trans (by
          rw [mul_assoc, mul_assoc]; refine mul_le_mul_of_nonneg_left ?_ c0.le
          have := b q
          rw [mul_one_div, mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
          have : S ^ 2 ≤ (S + q) ^ 2 := pow_le_pow_left₀ s0.le (by linarith [show (0 : ℝ) ≤ q by positivity]) 2
          calc S ^ 4 * (S + q) ^ 2 = S ^ 2 * S ^ 2 * (S + q) ^ 2 := by ring
            _ ≤ S ^ 2 * (S + q) ^ 2 * (S + q) ^ 2 := by gcongr
            _ = _ := by ring)
      _ = ct Q * S ^ 2 * ∑ q ∈ range N, 1 / (S + q) ^ 2 := (mul_sum _ _ _).symm
      _ ≤ ct Q * S ^ 2 * (2 / S) := by gcongr; exact sum_inv_sq hS N
      _ = _ := by field_simp
  · calc _ ≤ ∑ q ∈ range N, ct Q * S ^ 3 * (1 / (S + q) ^ 2) := sum_le_sum fun q _ => (mul_le_mul_of_nonneg_left (tail4 hS hQ q (h1 q) (h2 q)) (by positivity)).trans (by
          have := b q
          have q0 : (0 : ℝ) ≤ q := by positivity
          have : S ^ 4 * (((q : ℝ) + 1) * (1 / (S + q) ^ 4)) ≤ S ^ 3 * (1 / (S + q) ^ 2) := by
            rw [mul_one_div, mul_div, mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
            have h3 : S * (q + 1) ≤ (S + q) ^ 2 := by nlinarith
            calc S ^ 4 * ((q : ℝ) + 1) * (S + q) ^ 2 = S ^ 3 * (S * (q + 1)) * (S + q) ^ 2 := by ring
              _ ≤ S ^ 3 * (S + q) ^ 2 * (S + q) ^ 2 := by gcongr
              _ = _ := by ring
          calc _ = ct Q * (S ^ 4 * (((q : ℝ) + 1) * (1 / (S + q) ^ 4))) := by ring
            _ ≤ ct Q * (S ^ 3 * (1 / (S + q) ^ 2)) := mul_le_mul_of_nonneg_left this c0.le
            _ = _ := by ring)
      _ = ct Q * S ^ 3 * ∑ q ∈ range N, 1 / (S + q) ^ 2 := (mul_sum _ _ _).symm
      _ ≤ ct Q * S ^ 3 * (2 / S) := by gcongr; exact sum_inv_sq hS N
      _ = _ := by field_simp

/-- the difference of two indicators -/
noncomputable def ind (l T : ℤ) : ℝ := (if l ≤ T then 1 else 0) - if l ≤ 0 then 1 else 0

theorem ind_four (l T : ℤ) : ind l T ^ 4 = ind l T ^ 2 := by unfold ind; split <;> split <;> norm_num

theorem ind_tail {l T : ℤ} {q : ℕ} (h : l = -(q : ℤ) ∨ l = (q + 1 : ℕ)) : ((q : ℝ) + 1) ^ 16 * ind l T ^ 2 ≤ (T : ℝ) ^ 16 := by
  by_cases h0 : (l ≤ T ↔ l ≤ 0)
  · have : ind l T = 0 := by unfold ind; simp [h0]
    rw [this]; simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero]
    exact Even.pow_nonneg (by decide) _
  · have h1 : (q : ℤ) + 1 ≤ |T| := by rw [le_abs]; push_cast at h; omega
    have h2 : (q : ℝ) + 1 ≤ |(T : ℝ)| := by exact_mod_cast h1
    have h3 : ind l T ^ 2 ≤ 1 := (Law.ind_sq (l ≤ T) (l ≤ 0)).1
    calc _ ≤ ((q : ℝ) + 1) ^ 16 * 1 := by gcongr
      _ ≤ |(T : ℝ)| ^ 16 := by rw [mul_one]; gcongr
      _ = _ := Even.pow_abs (by decide) _

/-- the sums over the clip -/
theorem sum_ind (h0 : ∀ δ, 0 ≤ ω δ) (h1 : ∑ δ, ω δ ≤ 1) {S Q : ℝ} (hS : 1 ≤ S) (hQ : 0 ≤ Q) (T : Δ → Equiv.Perm (Fin M) → Equiv.Perm (Fin M') → ℤ)
    (hT : Ew M M' ω (fun δ π π' => (T δ π π' : ℝ) ^ 16) ≤ Q * S ^ 16) (B L : ℕ) :
    ∑ l ∈ Ioc (-(B : ℤ)) L, √√(Ew M M' ω fun δ π π' => ind l (T δ π π') ^ 4) ≤ 4 * ct Q * S ∧
    ∑ l ∈ Ioc (-(B : ℤ)) L, |(l : ℝ)| * √√(Ew M M' ω fun δ π π' => ind l (T δ π π') ^ 4) ≤ 4 * ct Q * S ^ 2 := by
  simp only [ind_four]
  have e1 : Ew M M' ω (fun _ _ _ => 1) ≤ 1 := by unfold Ew; simp only [avg_const, mul_one]; exact h1
  set x : ℤ → ℝ := fun l => Ew M M' ω fun δ π π' => ind l (T δ π π') ^ 2 with hx
  have x1 : ∀ l, x l ≤ 1 := fun l => (Ew_mono h0 fun δ _ π π' => (Law.ind_sq (l ≤ T δ π π') (l ≤ 0)).1).trans e1
  have x2 : ∀ (l : ℤ) (q : ℕ), (l = -(q : ℤ) ∨ l = (q + 1 : ℕ)) → ((q : ℝ) + 1) ^ 16 * x l ≤ Q * S ^ 16 := fun l q h => by
    rw [hx]; dsimp only; rw [← Ew_mul]; exact (Ew_mono h0 fun δ _ π π' => ind_tail h).trans hT
  obtain ⟨a1, a2⟩ := tails4 hS hQ B (fun q => x (-(q : ℤ))) (fun _ => x1 _) fun q => x2 _ q (.inl rfl)
  obtain ⟨b1, b2⟩ := tails4 hS hQ L (fun q => x ((q + 1 : ℕ) : ℤ)) (fun _ => x1 _) fun q => x2 _ q (.inr rfl)
  constructor
  · refine (Law.sum_clip (fun l => √√(x l)) a1 b1).trans_eq (by ring)
  · refine (Law.sum_clip (fun l => |(l : ℝ)| * √√(x l)) (le_trans (sum_le_sum fun q _ => ?_) a2) (le_trans (sum_le_sum fun q _ => ?_) b2)).trans_eq (by ring)
    · refine mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg _)
      push_cast; rw [abs_neg, abs_of_nonneg (by positivity)]; linarith
    · refine mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg _)
      push_cast; rw [abs_of_nonneg (by positivity)]

/-- the fourth moment from the sixteenth -/
theorem four_of (h0 : ∀ δ, 0 ≤ ω δ) (h1 : ∑ δ, ω δ ≤ 1) {S Q : ℝ} (hS : 1 ≤ S) (hQ : 0 ≤ Q) (T : Δ → Equiv.Perm (Fin M) → Equiv.Perm (Fin M') → ℤ)
    (hT : Ew M M' ω (fun δ π π' => (T δ π π' : ℝ) ^ 16) ≤ Q * S ^ 16) : Ew M M' ω (fun δ π π' => (T δ π π' : ℝ) ^ 4) ≤ √√Q * S ^ 4 := by
  have a1 := Ew_sq_le h0 h1 fun δ (π : Equiv.Perm (Fin M)) (π' : Equiv.Perm (Fin M')) => (T δ π π' : ℝ) ^ 4
  have a2 := Ew_sq_le h0 h1 fun δ (π : Equiv.Perm (Fin M)) (π' : Equiv.Perm (Fin M')) => (T δ π π' : ℝ) ^ 8
  simp only [← pow_mul] at a1 a2
  norm_num at a1 a2
  refine a1.trans ((Real.sqrt_le_sqrt (a2.trans (Real.sqrt_le_sqrt hT))).trans_eq ?_)
  have : (0 : ℝ) < S := by linarith
  rw [Real.sqrt_mul hQ, Real.sqrt_mul (Real.sqrt_nonneg _), show S ^ 16 = (S ^ 8) ^ 2 by ring, Real.sqrt_sq (by positivity), show S ^ 8 = (S ^ 4) ^ 2 by ring, Real.sqrt_sq (by positivity)]

end Last.Comp
