module

public import EvenHulls.TriangleCompare

@[expose] public section
noncomputable section
namespace EvenHulls.Triangle
open Real

def Comparison (m s : ℕ) :=
  ∃ t ∈ scores m s, √3*((s:ℝ)^2/12 + radius m*s) ≤ base m*s + t

def Template (C R : ℝ) (s : ℕ) :=
  ∃ n : ℕ, ∃ c : Fin n → ℕ, (∑ i, c i) = s ∧
    1.73206*((s:ℝ)^2/12 + R*s) ≤ (s:ℝ)/2 + C^2 * pairScore c c + projIdeal c

lemma pi_upper : π ≤ 3.15 := by
  by_contra! h
  have hu := sin_le_sin_of_le_of_le_pi_div_two (x := 0.525) (y := π/6)
    (by linarith) (by linarith) (by linarith)
  rw [sin_pi_div_six] at hu
  have hl := sin_bound (show |(0.525:ℝ)| ≤ 1 by norm_num)
  rw [abs_le,abs_of_pos (by norm_num : (0:ℝ) < 0.525)] at hl
  linarith

lemma template_bound {m s : ℕ} {C R d : ℝ} (hm : 4 ≤ m) (_hd : 0 ≤ d) (hd' : d ≤ 1)
    (ha : 3.15 ≤ d*(2*m)) (hc : 0 < C) (hc' : C ≤ 1-d^2/2 - d^4*(5/96))
    (hr : 1 ≤ R*(2*C)) (h : Template C R s) : Comparison m s := by
  have hm' : 0 < m := by omega
  have hx : |alpha m| ≤ d := by
    rw [abs_of_nonneg (by unfold alpha; positivity : 0 ≤ alpha m)]
    unfold alpha
    rw [div_le_iff₀ (by positivity : 0 < 2*(m:ℝ))]
    exact pi_upper.trans ha
  have hy := cos_bound (hx.trans hd')
  have h₂ := pow_le_pow_left₀ (abs_nonneg _) hx 2
  have h₄ := pow_le_pow_left₀ (abs_nonneg _) hx 4
  rw [sq_abs] at h₂
  rw [abs_le] at hy
  have hC : C ≤ cos (alpha m) := by linarith
  have hp : 0 < 2*cos (alpha m) := by linarith
  have hR : radius m ≤ R := by
    unfold radius
    exact (one_div_le_one_div_of_le (by positivity : 0 < 2*C) (by linarith : 2*C ≤ 2*cos (alpha m))).trans
      ((div_le_iff₀ (by positivity : 0 < 2*C)).mpr hr)
  have hb : 1/2 ≤ base m := by
    unfold base
    split
    · unfold radius
      rw [le_div_iff₀ hp]
      linarith [cos_le_one (alpha m)]
    exact le_rfl
  obtain ⟨n,c,hc'',hi⟩ := h
  obtain ⟨t,ht,hu⟩ := chord_bound hm hc hC c
  rw [hc''] at ht
  refine ⟨t,ht,?_⟩
  have h₁ := mul_le_mul_of_nonneg_right Six.root_bounds.2.le (sq_nonneg (s:ℝ))
  have h₂ := mul_le_mul_of_nonneg_right
    (mul_le_mul Six.root_bounds.2.le hR (radius_bounds hm).1 (by norm_num))
    (Nat.cast_nonneg (α := ℝ) s)
  linarith only [hi,hu,h₁,h₂,mul_le_mul_of_nonneg_right hb (Nat.cast_nonneg s)]

theorem use_20 {m s : ℕ} (hm : 20 ≤ m) (h : Template 0.99689 0.50156 s) :
    Comparison m s := by
  have h' : (20:ℝ) ≤ m := by exact_mod_cast hm
  exact template_bound (by omega) (d := 0.07875) (by norm_num) (by norm_num)
    (by linarith) (by norm_num) (by norm_num) (by norm_num) h

theorem use_17 {m s : ℕ} (hm : 17 ≤ m) (h : Template 0.99570 0.50216 s) :
    Comparison m s := by
  have h' : (17:ℝ) ≤ m := by exact_mod_cast hm
  exact template_bound (by omega) (d := 0.092648) (by norm_num) (by norm_num)
    (by linarith) (by norm_num) (by norm_num) (by norm_num) h

theorem use_12 {m s : ℕ} (hm : 12 ≤ m) (h : Template 0.99137 0.50436 s) :
    Comparison m s := by
  have h' : (12:ℝ) ≤ m := by exact_mod_cast hm
  exact template_bound (by omega) (d := 0.13125) (by norm_num) (by norm_num)
    (by linarith) (by norm_num) (by norm_num) (by norm_num) h

theorem use_10 {m s : ℕ} (hm : 10 ≤ m) (h : Template 0.98756 0.50630 s) :
    Comparison m s := by
  have h' : (10:ℝ) ≤ m := by exact_mod_cast hm
  exact template_bound (by omega) (d := 0.1575) (by norm_num) (by norm_num)
    (by linarith) (by norm_num) (by norm_num) (by norm_num) h

theorem use_9 {m s : ℕ} (hm : 9 ≤ m) (h : Template 0.98463 0.50781 s) :
    Comparison m s := by
  have h' : (9:ℝ) ≤ m := by exact_mod_cast hm
  exact template_bound (by omega) (d := 0.175) (by norm_num) (by norm_num)
    (by linarith) (by norm_num) (by norm_num) (by norm_num) h

lemma template_10_5 (q : ℕ) : Template 0.98756 0.50630 (5*q+5) := by
  refine ⟨6, ![0,q+1,q+1,q+1,q+1,q+1], ?_, ?_⟩
  · simp [Fin.sum_univ_succ]
    omega
  rw [Six.pair_formula, projIdeal_six]
  norm_num
  have h := Six.root_bounds.1
  linarith only [h, Nat.cast_nonneg (α := ℝ) q, sq_nonneg (q:ℝ),
    mul_le_mul_of_nonneg_right h.le (Nat.cast_nonneg q),
    mul_le_mul_of_nonneg_right h.le (sq_nonneg (q:ℝ))]

lemma template_10_11 (q : ℕ) : Template 0.98756 0.50630 (5*q+11) := by
  refine ⟨6, ![0,q+3,q+2,q+2,q+2,q+2], ?_, ?_⟩
  · simp [Fin.sum_univ_succ]
    omega
  rw [Six.pair_formula, projIdeal_six]
  norm_num
  have h := Six.root_bounds.1
  linarith only [h, Nat.cast_nonneg (α := ℝ) q, sq_nonneg (q:ℝ),
    mul_le_mul_of_nonneg_right h.le (Nat.cast_nonneg q),
    mul_le_mul_of_nonneg_right h.le (sq_nonneg (q:ℝ))]

lemma template_10_12 (q : ℕ) : Template 0.98756 0.50630 (5*q+12) := by
  refine ⟨6, ![0,q+2,q+3,q+2,q+2,q+3], ?_, ?_⟩
  · simp [Fin.sum_univ_succ]
    omega
  rw [Six.pair_formula, projIdeal_six]
  norm_num
  have h := Six.root_bounds.1
  linarith only [h, Nat.cast_nonneg (α := ℝ) q, sq_nonneg (q:ℝ),
    mul_le_mul_of_nonneg_right h.le (Nat.cast_nonneg q),
    mul_le_mul_of_nonneg_right h.le (sq_nonneg (q:ℝ))]

lemma template_10_8 (q : ℕ) : Template 0.98756 0.50630 (5*q+8) := by
  refine ⟨6, ![0,q+2,q+1,q+2,q+1,q+2], ?_, ?_⟩
  · simp [Fin.sum_univ_succ]
    omega
  rw [Six.pair_formula, projIdeal_six]
  norm_num
  have h := Six.root_bounds.1
  linarith only [h, Nat.cast_nonneg (α := ℝ) q, sq_nonneg (q:ℝ),
    mul_le_mul_of_nonneg_right h.le (Nat.cast_nonneg q),
    mul_le_mul_of_nonneg_right h.le (sq_nonneg (q:ℝ))]

lemma template_10_9 (q : ℕ) : Template 0.98756 0.50630 (5*q+9) := by
  refine ⟨6, ![0,q+2,q+2,q+1,q+2,q+2], ?_, ?_⟩
  · simp [Fin.sum_univ_succ]
    omega
  rw [Six.pair_formula, projIdeal_six]
  norm_num
  have h := Six.root_bounds.1
  linarith only [h, Nat.cast_nonneg (α := ℝ) q, sq_nonneg (q:ℝ),
    mul_le_mul_of_nonneg_right h.le (Nat.cast_nonneg q),
    mul_le_mul_of_nonneg_right h.le (sq_nonneg (q:ℝ))]

lemma template_12_7 (q : ℕ) : Template 0.99137 0.50436 (5*q+7) := by
  refine ⟨6, ![0,q+1,q+2,q+1,q+1,q+2], ?_, ?_⟩
  · simp [Fin.sum_univ_succ]
    omega
  rw [Six.pair_formula, projIdeal_six]
  norm_num
  have h := Six.root_bounds.1
  linarith only [h, Nat.cast_nonneg (α := ℝ) q, sq_nonneg (q:ℝ),
    mul_le_mul_of_nonneg_right h.le (Nat.cast_nonneg q),
    mul_le_mul_of_nonneg_right h.le (sq_nonneg (q:ℝ))]

lemma template_17_6 (q : ℕ) : Template 0.99570 0.50216 (5*q+6) := by
  refine ⟨6, ![0,q+2,q+1,q+1,q+1,q+1], ?_, ?_⟩
  · simp [Fin.sum_univ_succ]
    omega
  rw [Six.pair_formula, projIdeal_six]
  norm_num
  have h := Six.root_bounds.1
  linarith only [h, Nat.cast_nonneg (α := ℝ) q, sq_nonneg (q:ℝ),
    mul_le_mul_of_nonneg_right h.le (Nat.cast_nonneg q),
    mul_le_mul_of_nonneg_right h.le (sq_nonneg (q:ℝ))]

lemma template_9_20 (q : ℕ) : Template 0.98463 0.50781 (5*q+20) := by
  refine ⟨6, ![0,q+4,q+4,q+4,q+4,q+4], ?_, ?_⟩
  · simp [Fin.sum_univ_succ]
    omega
  rw [Six.pair_formula, projIdeal_six]
  norm_num
  have h := Six.root_bounds.1
  linarith only [h, Nat.cast_nonneg (α := ℝ) q, sq_nonneg (q:ℝ),
    mul_le_mul_of_nonneg_right h.le (Nat.cast_nonneg q),
    mul_le_mul_of_nonneg_right h.le (sq_nonneg (q:ℝ))]

lemma template_9_16 (q : ℕ) : Template 0.98463 0.50781 (5*q+16) := by
  refine ⟨6, ![0,q+4,q+3,q+3,q+3,q+3], ?_, ?_⟩
  · simp [Fin.sum_univ_succ]
    omega
  rw [Six.pair_formula, projIdeal_six]
  norm_num
  have h := Six.root_bounds.1
  linarith only [h, Nat.cast_nonneg (α := ℝ) q, sq_nonneg (q:ℝ),
    mul_le_mul_of_nonneg_right h.le (Nat.cast_nonneg q),
    mul_le_mul_of_nonneg_right h.le (sq_nonneg (q:ℝ))]

lemma template_9_17 (q : ℕ) : Template 0.98463 0.50781 (5*q+17) := by
  refine ⟨6, ![0,q+3,q+4,q+3,q+3,q+4], ?_, ?_⟩
  · simp [Fin.sum_univ_succ]
    omega
  rw [Six.pair_formula, projIdeal_six]
  norm_num
  have h := Six.root_bounds.1
  linarith only [h, Nat.cast_nonneg (α := ℝ) q, sq_nonneg (q:ℝ),
    mul_le_mul_of_nonneg_right h.le (Nat.cast_nonneg q),
    mul_le_mul_of_nonneg_right h.le (sq_nonneg (q:ℝ))]

lemma template_9_18 (q : ℕ) : Template 0.98463 0.50781 (5*q+18) := by
  refine ⟨6, ![0,q+4,q+3,q+4,q+3,q+4], ?_, ?_⟩
  · simp [Fin.sum_univ_succ]
    omega
  rw [Six.pair_formula, projIdeal_six]
  norm_num
  have h := Six.root_bounds.1
  linarith only [h, Nat.cast_nonneg (α := ℝ) q, sq_nonneg (q:ℝ),
    mul_le_mul_of_nonneg_right h.le (Nat.cast_nonneg q),
    mul_le_mul_of_nonneg_right h.le (sq_nonneg (q:ℝ))]

lemma template_9_19 (q : ℕ) : Template 0.98463 0.50781 (5*q+19) := by
  refine ⟨6, ![0,q+4,q+4,q+3,q+4,q+4], ?_, ?_⟩
  · simp [Fin.sum_univ_succ]
    omega
  rw [Six.pair_formula, projIdeal_six]
  norm_num
  have h := Six.root_bounds.1
  linarith only [h, Nat.cast_nonneg (α := ℝ) q, sq_nonneg (q:ℝ),
    mul_le_mul_of_nonneg_right h.le (Nat.cast_nonneg q),
    mul_le_mul_of_nonneg_right h.le (sq_nonneg (q:ℝ))]

lemma template_three : Template 0.99689 0.50156 3 := by
  refine ⟨4, ![0,1,1,1], by decide, ?_⟩
  norm_num [pairScore, projIdeal, ideal, Fin.sum_univ_succ]
  rw [show 2*(π/4) = π/2 by ring, show 3*(π/4) = π-π/4 by ring,
    sin_pi_sub, sin_pi_div_four, sin_pi_div_two, abs_one, abs_of_nonneg (by positivity : 0 ≤ √2/2)]
  have h : 1.414 < √2 := (lt_sqrt (by norm_num)).2 (by norm_num)
  linarith

lemma template_four : Template 0.99137 0.50436 4 := by
  refine ⟨5, ![0,1,1,1,1], by decide, ?_⟩
  norm_num [pairScore, projIdeal, ideal, Fin.sum_univ_succ]
  rw [show 3*(π/5) = π-2*(π/5) by ring, show 4*(π/5) = π-π/5 by ring,
    sin_pi_sub, sin_pi_sub]
  have h₁ : 0.809 ≤ cos (π/5) := by
    rw [cos_pi_div_five]
    have h : 2.236 < √5 := (lt_sqrt (by norm_num)).2 (by norm_num)
    linarith
  have h₂ : cos (π/5) ≤ 0.80902 := by
    rw [cos_pi_div_five]
    have h : √5 < 2.23607 := (sqrt_lt (by norm_num) (by norm_num)).2 (by norm_num)
    linarith
  have hs : 0.58777 ≤ sin (π/5) := by
    apply le_of_sq_le_sq _ (sin_nonneg_of_nonneg_of_le_pi (by positivity) (by linarith [pi_pos]))
    linarith only [sin_sq_add_cos_sq (π/5), pow_le_pow_left₀ (by linarith : 0 ≤ cos (π/5)) h₂ 2]
  have ht : 0.9510 ≤ sin (2*(π/5)) := by
    rw [sin_two_mul]
    linarith only [mul_le_mul hs h₁ (by norm_num) (by linarith)]
  rw [abs_of_nonneg (by linarith : 0 ≤ sin (π/5)),
    abs_of_nonneg (by linarith : 0 ≤ sin (2*(π/5)))]
  linarith

lemma comparison_ge_eight {m s : ℕ} (hm : 10 ≤ m) (hs : 8 ≤ s) : Comparison m s := by
  apply use_10 hm
  let q := (s-8)/5
  have h : s=5*q+8 ∨ s=5*q+9 ∨ s=5*q+10 ∨ s=5*q+11 ∨ s=5*q+12 := by
    unfold q
    omega
  rcases h with h|h|h|h|h <;> rw [h]
  · exact template_10_8 _
  · exact template_10_9 _
  · rw [show 5*q+10=5*(q+1)+5 by omega]
    exact template_10_5 _
  · exact template_10_11 _
  · exact template_10_12 _

lemma comparison_ge_sixteen {m s : ℕ} (hm : 9 ≤ m) (hs : 16 ≤ s) : Comparison m s := by
  apply use_9 hm
  let q := (s-16)/5
  have h : s=5*q+16 ∨ s=5*q+17 ∨ s=5*q+18 ∨ s=5*q+19 ∨ s=5*q+20 := by
    unfold q
    omega
  rcases h with h|h|h|h|h <;> rw [h]
  · exact template_9_16 _
  · exact template_9_17 _
  · exact template_9_18 _
  · exact template_9_19 _
  · exact template_9_20 _

theorem comparison_20 {m s : ℕ} (hm : 20 ≤ m) (hs : 3 ≤ s) : Comparison m s := by
  have h : s=3 ∨ s=4 ∨ s=5 ∨ s=6 ∨ s=7 ∨ 8 ≤ s := by omega
  rcases h with rfl|rfl|rfl|rfl|rfl|h
  · exact use_20 hm template_three
  · exact use_12 (by omega) template_four
  · exact use_10 (by omega) (template_10_5 0)
  · exact use_17 (by omega) (template_17_6 0)
  · exact use_12 (by omega) (template_12_7 0)
  · exact comparison_ge_eight (by omega) h

end EvenHulls.Triangle
