module

public import EvenHulls.TriangleRound

@[expose] public section
noncomputable section
namespace EvenHulls.Triangle
open Real

lemma projIdeal_six (c : Fin 6 → ℕ) : projIdeal c =
    ((c 1:ℝ) + c 5)/4 + ((c 2:ℝ) + c 4)*√3/4 + (c 3:ℝ)/2 := by
  norm_num [projIdeal, ideal, Fin.sum_univ_succ]
  rw [show 2 * (π/6) = π/3 by ring, show 3 * (π/6) = π/2 by ring,
    show 4 * (π/6) = π-π/3 by ring, show 5 * (π/6) = π-π/6 by ring,
    sin_pi_sub, sin_pi_sub, sin_pi_div_two, sin_pi_div_six, sin_pi_div_three]
  ring

lemma ideal_five (q : ℕ) : IdealBound (5*q+5) := by
  refine ⟨6, ![0,q+1,q+1,q+1,q+1,q+1], ?_, ?_⟩
  · simp [Fin.sum_univ_succ]
    omega
  rw [Six.pair_formula, projIdeal_six]
  norm_num
  have h := Six.root_bounds.1
  linarith only [h, Nat.cast_nonneg (α := ℝ) q, sq_nonneg (q:ℝ),
    mul_le_mul_of_nonneg_right h.le (Nat.cast_nonneg q),
    mul_le_mul_of_nonneg_right h.le (sq_nonneg (q:ℝ))]

lemma ideal_six (q : ℕ) : IdealBound (5*q+6) := by
  refine ⟨6, ![0,q+2,q+1,q+1,q+1,q+1], ?_, ?_⟩
  · simp [Fin.sum_univ_succ]
    omega
  rw [Six.pair_formula, projIdeal_six]
  norm_num
  have h := Six.root_bounds.1
  linarith only [h, Nat.cast_nonneg (α := ℝ) q, sq_nonneg (q:ℝ),
    mul_le_mul_of_nonneg_right h.le (Nat.cast_nonneg q),
    mul_le_mul_of_nonneg_right h.le (sq_nonneg (q:ℝ))]

lemma ideal_seven (q : ℕ) : IdealBound (5*q+7) := by
  refine ⟨6, ![0,q+1,q+2,q+1,q+1,q+2], ?_, ?_⟩
  · simp [Fin.sum_univ_succ]
    omega
  rw [Six.pair_formula, projIdeal_six]
  norm_num
  have h := Six.root_bounds.1
  linarith only [h, Nat.cast_nonneg (α := ℝ) q, sq_nonneg (q:ℝ),
    mul_le_mul_of_nonneg_right h.le (Nat.cast_nonneg q),
    mul_le_mul_of_nonneg_right h.le (sq_nonneg (q:ℝ))]

lemma ideal_eight (q : ℕ) : IdealBound (5*q+8) := by
  refine ⟨6, ![0,q+2,q+1,q+2,q+1,q+2], ?_, ?_⟩
  · simp [Fin.sum_univ_succ]
    omega
  rw [Six.pair_formula, projIdeal_six]
  norm_num
  have h := Six.root_bounds.1
  linarith only [h, Nat.cast_nonneg (α := ℝ) q, sq_nonneg (q:ℝ),
    mul_le_mul_of_nonneg_right h.le (Nat.cast_nonneg q),
    mul_le_mul_of_nonneg_right h.le (sq_nonneg (q:ℝ))]

lemma ideal_nine (q : ℕ) : IdealBound (5*q+9) := by
  refine ⟨6, ![0,q+2,q+2,q+1,q+2,q+2], ?_, ?_⟩
  · simp [Fin.sum_univ_succ]
    omega
  rw [Six.pair_formula, projIdeal_six]
  norm_num
  have h := Six.root_bounds.1
  linarith only [h, Nat.cast_nonneg (α := ℝ) q, sq_nonneg (q:ℝ),
    mul_le_mul_of_nonneg_right h.le (Nat.cast_nonneg q),
    mul_le_mul_of_nonneg_right h.le (sq_nonneg (q:ℝ))]

lemma ideal_three : IdealBound 3 := by
  refine ⟨4, ![0,1,1,1], by decide, ?_⟩
  norm_num [pairScore, projIdeal, ideal, Fin.sum_univ_succ]
  rw [show 2*(π/4) = π/2 by ring, show 3*(π/4) = π-π/4 by ring,
    sin_pi_sub, sin_pi_div_four, sin_pi_div_two, abs_one, abs_of_nonneg (by positivity : 0 ≤ √2/2)]
  have h : 1.414 < √2 := (lt_sqrt (by norm_num)).2 (by norm_num)
  linarith

lemma ideal_four : IdealBound 4 := by
  refine ⟨5, ![0,1,1,1,1], by decide, ?_⟩
  norm_num [pairScore, projIdeal, ideal, Fin.sum_univ_succ]
  rw [show 3*(π/5) = π-2*(π/5) by ring, show 4*(π/5) = π-π/5 by ring,
    sin_pi_sub, sin_pi_sub]
  have h₁ : 0.809 ≤ cos (π/5) := by
    rw [cos_pi_div_five]
    have h : 2.236 < √5 := (lt_sqrt (by norm_num)).2 (by norm_num)
    linarith
  have h₂ : cos (π/5) ≤ 0.810 := by
    rw [cos_pi_div_five]
    have h : √5 < 2.24 := (sqrt_lt (by norm_num) (by norm_num)).2 (by norm_num)
    linarith
  have hs : 0.586 ≤ sin (π/5) := by
    apply le_of_sq_le_sq _ (sin_nonneg_of_nonneg_of_le_pi (by positivity) (by linarith [pi_pos]))
    linarith only [sin_sq_add_cos_sq (π/5), pow_le_pow_left₀ (by linarith : 0 ≤ cos (π/5)) h₂ 2]
  have ht : 0.948 ≤ sin (2*(π/5)) := by
    rw [sin_two_mul]
    linarith only [mul_le_mul hs h₁ (by norm_num) (by linarith)]
  rw [abs_of_nonneg (by linarith : 0 ≤ sin (π/5)),
    abs_of_nonneg (by linarith : 0 ≤ sin (2*(π/5)))]
  linarith

theorem ideal_bound {s : ℕ} (hs : 3 ≤ s) : IdealBound s := by
  let q := (s-5)/5
  have h : s=3 ∨ s=4 ∨ s=5*q+5 ∨ s=5*q+6 ∨ s=5*q+7 ∨ s=5*q+8 ∨ s=5*q+9 := by
    unfold q
    omega
  rcases h with h | h | h | h | h | h | h <;> rw [h]
  · exact ideal_three
  · exact ideal_four
  · exact ideal_five _
  · exact ideal_six _
  · exact ideal_seven _
  · exact ideal_eight _
  · exact ideal_nine _

theorem large_bound {s m : ℕ} (hm : 1024 ≤ m) (hs : 3 ≤ s) :
    ∃ t ∈ scores m s, √3*((s:ℝ)^2/12 + radius m*s) ≤ base m*s + t :=
  round_bound hm (ideal_bound hs)

theorem large_triangle {a b c m : ℕ} (hm : 1024 ≤ m)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    {f : Point → ℝ} {t : ℝ}
    (hf : ∀ u, ∃ p ∈ cell m (radius m) 0 t, f u ≤ det u p)
    {x y z : Point} (hx : dot x x = (a:ℝ)^2) (hy : dot y y = (b:ℝ)^2)
    (hz : dot z z = (c:ℝ)^2) :
    ∃ q ∈ scores m (a+b+c), det (x-y) (y-z) / 2 + f (x-y) + f (y-z) + f (z-x) ≤
      base m * ↑(a+b+c) + q := by
  obtain ⟨q,hq,h⟩ := large_bound hm (show 3 ≤ a+b+c by omega)
  exact ⟨q,hq,(integral_bound (by omega) ha hb hc hf hx hy hz).trans h⟩

end EvenHulls.Triangle
