module

public import EvenHulls.TriangleSeven

@[expose] public section
noncomputable section
namespace EvenHulls.Triangle
open Real
namespace Seven

lemma cos_bounds : 0.9745 ≤ cos (π/14) ∧ cos (π/14) ≤ 0.9765 := by
  constructor
  · have h := cos_bound (show |(0.225:ℝ)| ≤ 1 by norm_num)
    rw [abs_le, abs_of_pos (by norm_num : (0:ℝ) < 0.225)] at h
    exact le_trans (by linarith : 0.9745 ≤ cos 0.225)
      (cos_le_cos_of_nonneg_of_le_pi (by linarith [pi_pos]) (by linarith [pi_lower])
        (by linarith [pi_upper]))
  · have h := cos_bound (show |(0.224:ℝ)| ≤ 1 by norm_num)
    rw [abs_le, abs_of_pos (by norm_num : (0:ℝ) < 0.224)] at h
    exact le_trans (cos_le_cos_of_nonneg_of_le_pi (by norm_num : (0:ℝ) ≤ 0.224)
      (by linarith [pi_pos]) (by linarith [pi_lower])) (by linarith)

lemma radius_seven : 0.512 ≤ radius 7 ∧ radius 7 ≤ 0.5134 := by
  obtain ⟨hl,hu⟩ := cos_bounds
  have hp : 0 < 2 * cos (π/14) := by linarith
  unfold radius; rw [show alpha 7 = π/14 by norm_num [alpha]]
  rw [le_div_iff₀ hp,div_le_iff₀ hp]
  constructor <;> linarith

lemma proj_bounds : 0.22 ≤ sin (π/14) ∧ 0.616 ≤ sin (3*(π/14)) ∧
    0.899 ≤ sin (5*(π/14)) := by
  have ha : 0.899 ≤ cos (π/7) := by
    rw [show π/7 = 2*(π/14) by ring, cos_two_mul]
    nlinarith [cos_bounds.1]
  have hb : 0.616 ≤ cos (2*(π/7)) := by
    rw [cos_two_mul]
    nlinarith
  rw [show 3*(π/14) = π/2 - 2*(π/7) by ring, show 5*(π/14) = π/2-π/7 by ring,
    sin_pi_div_two_sub, sin_pi_div_two_sub]
  refine ⟨?_,hb,ha⟩
  have h := sin_bound (show |(0.224:ℝ)| ≤ 1 by norm_num)
  rw [abs_le, abs_of_pos (by norm_num : (0:ℝ) < 0.224)] at h
  exact le_trans (by linarith : 0.22 ≤ sin 0.224)
    (sin_le_sin_of_le_of_le_pi_div_two (by linarith [pi_pos]) (by linarith [pi_pos])
      (by linarith [pi_lower]))

def kernel (x : ℝ) := |sin (x * (π/7))|
lemma kernel_neg (x : ℝ) : kernel (-x) = kernel x := by simp [kernel]
lemma ker (x : ℝ) : kernel (7-x) = kernel x := by
  unfold kernel
  rw [show (7-x)*(π/7) = π - x*(π/7) by ring,sin_pi_sub]
lemma k₀ : kernel 0 = 0 := by simp [kernel]
lemma k₄ : kernel 4 = kernel 3 := by convert ker 3 using 2; norm_num
lemma k₅ : kernel 5 = kernel 2 := by convert ker 2 using 2; norm_num
lemma k₆ : kernel 6 = kernel 1 := by convert ker 1 using 2; norm_num

def mat (A B C : ℝ) (a b : Fin 7 → ℕ) : ℝ :=
  ((a 0 : ℝ) * (b 1 * A + b 2 * B + b 3 * C + b 4 * C + b 5 * B + b 6 * A) +
    (a 1 : ℝ) * (b 0 * A + b 2 * A + b 3 * B + b 4 * C + b 5 * C + b 6 * B) +
    (a 2 : ℝ) * (b 0 * B + b 1 * A + b 3 * A + b 4 * B + b 5 * C + b 6 * C) +
    (a 3 : ℝ) * (b 0 * C + b 1 * B + b 2 * A + b 4 * A + b 5 * B + b 6 * C) +
    (a 4 : ℝ) * (b 0 * C + b 1 * C + b 2 * B + b 3 * A + b 5 * A + b 6 * B) +
    (a 5 : ℝ) * (b 0 * B + b 1 * C + b 2 * C + b 3 * B + b 4 * A + b 6 * A) +
    (a 6 : ℝ) * (b 0 * A + b 1 * B + b 2 * C + b 3 * C + b 4 * B + b 5 * A)) / 4

def lower := mat 0.433 0.777 0.974

set_option maxHeartbeats 1000000 in
lemma pair_formula (a b : Fin 7 → ℕ) :
    pairScore a b = mat (kernel 1) (kernel 2) (kernel 3) a b := by
  change (∑ i, ∑ j, (a i : ℝ) * b j * kernel ((j.val : ℝ) - i.val)) / 4 = _
  simp_rw [mul_assoc, ← Finset.mul_sum]
  norm_num [Fin.sum_univ_succ, kernel_neg, k₀, k₄, k₅, k₆, mat]
  ring

set_option maxHeartbeats 1000000 in
lemma pair_lower (a b : Fin 7 → ℕ) : lower a b ≤ pairScore a b := by
  obtain ⟨h₁,h₂,h₃⟩ := seventh_bounds
  have hA : 0.433 ≤ kernel 1 := by simpa [kernel] using h₁.trans (le_abs_self _)
  have hB : 0.777 ≤ kernel 2 := h₂.trans (le_abs_self _)
  have hC : 0.974 ≤ kernel 3 := h₃.trans (le_abs_self _)
  rw [pair_formula]
  unfold lower mat
  gcongr

def pr (a : Fin 7 → ℕ) : ℝ :=
  0.512 * (((a 0:ℝ) + a 6) * 0.22 + ((a 1:ℝ) + a 5) * 0.616 +
    ((a 2:ℝ) + a 4) * 0.899 + (a 3:ℝ))

lemma projection_lower (a : Fin 7 → ℕ) : pr a ≤ projection a := by
  obtain ⟨h₁,h₂,h₃⟩ := proj_bounds
  have h : projection a = radius 7 * (((a 0:ℝ) + a 6) * sin (π/14) +
      ((a 1:ℝ) + a 5) * sin (3*(π/14)) +
      ((a 2:ℝ) + a 4) * sin (5*(π/14)) + (a 3:ℝ)) := by
    norm_num [projection,Fin.sum_univ_succ,alpha]
    rw [show 13*(π/14) = π-π/14 by ring, show 11*(π/14) = π-3*(π/14) by ring,
      show 9*(π/14) = π-5*(π/14) by ring,show 7*(π/14) = π/2 by ring,
      sin_pi_sub,sin_pi_sub,sin_pi_sub,sin_pi_div_two]
    ring
  rw [h]
  unfold pr
  apply mul_le_mul radius_seven.1 _ (by positivity) (by linarith [radius_seven.1])
  gcongr

lemma cert {s : ℕ} (c : Fin 7 → ℕ) (hs : (∑ i, c i) = s)
    (h : 1.73206*((s:ℝ)^2/12 + 0.5134*s) ≤ 0.512*s + lower c c + pr c) :
    Comparison 7 s := by
  refine ⟨score 7 c, ⟨c, hs, rfl⟩, ?_⟩
  have hb : base 7 = radius 7 := by simp [base]
  rw [hb]
  have he : score 7 c = pairScore c c + projection c := rfl
  have hr := radius_seven
  have h₁ := mul_le_mul_of_nonneg_right Six.root_bounds.2.le (sq_nonneg (s:ℝ))
  have h₂ := mul_le_mul_of_nonneg_right
    (mul_le_mul Six.root_bounds.2.le hr.2 (by linarith) (by norm_num))
    (Nat.cast_nonneg (α := ℝ) s)
  linarith only [h, he,h₁,h₂, pair_lower c c, projection_lower c,
    mul_le_mul_of_nonneg_right hr.1 (Nat.cast_nonneg s)]

set_option maxHeartbeats 700000 in
lemma path4 (q : ℕ) : Comparison 7 (5*q+4) := by
  apply cert ![q,q+1,1,q,q+1,q+1,0]
  · simp [Fin.sum_univ_succ]; omega
  norm_num [lower,mat,pr]
  linarith only [Nat.cast_nonneg (α := ℝ) q, sq_nonneg (q:ℝ)]

set_option maxHeartbeats 700000 in
lemma path5 (q : ℕ) : Comparison 7 (5*q+5) := by
  apply cert ![q,q+1,1,q+1,q+1,q+1,0]
  · simp [Fin.sum_univ_succ]; omega
  norm_num [lower,mat,pr]
  linarith only [Nat.cast_nonneg (α := ℝ) q, sq_nonneg (q:ℝ)]

set_option maxHeartbeats 700000 in
lemma path6 (q : ℕ) : Comparison 7 (5*q+6) := by
  apply cert ![q,q+1,1,q+1,q+1,q+1,1]
  · simp [Fin.sum_univ_succ]; omega
  norm_num [lower,mat,pr]
  linarith only [Nat.cast_nonneg (α := ℝ) q, sq_nonneg (q:ℝ)]

set_option maxHeartbeats 700000 in
lemma path7 (q : ℕ) : Comparison 7 (5*q+7) := by
  apply cert ![q+1,q+1,1,q+1,q+1,q+1,1]
  · simp [Fin.sum_univ_succ]; omega
  norm_num [lower,mat,pr]
  linarith only [Nat.cast_nonneg (α := ℝ) q, sq_nonneg (q:ℝ)]

set_option maxHeartbeats 700000 in
lemma path8 (q : ℕ) : Comparison 7 (5*q+8) := by
  apply cert ![q+1,q+1,1,q+2,q+1,q+1,1]
  · simp [Fin.sum_univ_succ]; omega
  norm_num [lower,mat,pr]
  linarith only [Nat.cast_nonneg (α := ℝ) q, sq_nonneg (q:ℝ)]

end Seven

theorem seven_comparison {s : ℕ} (hs : 4 ≤ s) : Comparison 7 s := by
  let q := (s-4)/5
  have h : s = 5*q+4 ∨ s = 5*q+5 ∨ s = 5*q+6 ∨ s = 5*q+7 ∨ s = 5*q+8 := by
    unfold q; omega
  rcases h with h|h|h|h|h
  · rw [h]; exact Seven.path4 q
  · rw [h]; exact Seven.path5 q
  · rw [h]; exact Seven.path6 q
  · rw [h]; exact Seven.path7 q
  · rw [h]; exact Seven.path8 q

end EvenHulls.Triangle
