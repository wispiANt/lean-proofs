module
public import Threewise.Moments

@[expose] public noncomputable section
namespace Threewise.Increment
open scoped BigOperators
variable {n : ℕ}

/-- Transfer a large centered moment to a higher uncentered moment. -/
lemma growth (H : Cube n → ℝ) (hn : ∀ j, 0 ≤ moment j (fun x => H x - 1))
    (p : ℕ) : 8192^p * moment p (fun x => H x - 1) ≤ moment (8192*p) H := by
  let T (j k : ℕ) := 𝔼 x, (H x - 1)^j * H x ^ k
  have step (j k) : T j (k+1) = T j k + T (j+1) k := by
    unfold T
    rw [← Finset.expect_add_distrib]
    refine Finset.expect_congr rfl fun x _ => ?_
    ring
  have pos (j k) : 0 ≤ T j k := by
    induction k generalizing j with
    | zero => simpa [T, moment] using hn j
    | succ k ih => rw [step]; exact add_nonneg (ih _) (ih _)
  have mono (j) : Monotone (T j) := by
    apply monotone_nat_of_le_succ
    intro k
    rw [step]
    exact le_add_of_nonneg_right (pos _ _)
  have block (j k r : ℕ) : r * T (j+1) k ≤ T j (k+r) := by
    induction r with
    | zero => simpa using pos j k
    | succ r ih =>
      rw [Nat.cast_succ, add_mul, one_mul, ← Nat.add_assoc, step]
      exact add_le_add ih (mono _ (Nat.le_add_right _ _))
  have rep (j m : ℕ) : 8192^m * T (j+m) 0 ≤ T j (8192*m) := by
    induction m generalizing j with
    | zero => simp
    | succ m ih =>
      rw [pow_succ', mul_assoc, show j + (m+1) = j+1+m by omega, Nat.mul_succ]
      apply le_trans (mul_le_mul_of_nonneg_left (ih (j+1)) (by norm_num : (0:ℝ) ≤ 8192))
      simpa using block j (8192*m) 8192
  simpa [T, moment] using rep 0 p

lemma small_power (p : ℕ) (hp : 100 ≤ p) :
    1 + 524288 * (1+1/32768:ℝ)^(8192*p) ≤ 8^p := by
  have base : (1+1/32768:ℝ)^8192 ≤ 2 := by
    have h := Real.add_one_le_exp (1/32768)
    rw [add_comm] at h
    refine (pow_le_pow_left₀ (by norm_num) h 8192).trans ?_
    rw [← Real.exp_nat_mul]
    norm_num
    have hh := Real.exp_bound_div_one_sub_of_interval (x := 1/4) (by norm_num) (by norm_num)
    linarith
  rw [pow_mul]
  have h₁ := pow_le_pow_left₀ (by positivity) base p
  have h₂ : (524289:ℝ) ≤ 4^p :=
    le_trans (b := (4:ℝ)^10) (by norm_num) (pow_le_pow_right₀ (by norm_num) (by omega))
  rw [show (8:ℝ) = 4*2 by norm_num, mul_pow]
  exact (add_le_add (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2) (n := p))
    (mul_le_mul_of_nonneg_left h₁ (by norm_num : (0:ℝ) ≤ 524288))).trans (by
      rw [← one_add_mul]
      exact mul_le_mul_of_nonneg_right (by linarith only [h₂]) (by positivity))

def score (S : Family n) (x : Cube n) : ℝ := 1 - 524288 * (1 - ind S x)

lemma score_lower (X : Family n) {p : ℕ} (hp : 100 ≤ p) (ha : 0 < dens X)
    (hf : ¬ Flat p X) :
    ∃ S : Family n, (∀ x ∈ S, 1+1/32768 ≤ conv (mu X) (mu X) x) ∧
      1 ≤ 𝔼 x, conv (mu X) (mu X) x ^ (8192*p) * score S x := by
  let H := conv (mu X) (mu X)
  have hn (j) : 0 ≤ moment j (fun x => H x - 1) := by
    unfold H
    rw [← conv_centered X ha]
    exact moment_nonneg_self _ _
  have large : 8^p ≤ moment (8192*p) H := by
    apply le_trans _ (growth H hn p)
    rw [show (8:ℝ) = 8192*(1/1024) by norm_num, mul_pow]
    exact mul_le_mul_of_nonneg_left (le_of_not_ge hf) (by positivity)
  let S := Finset.univ.filter fun x => 1+1/32768 ≤ H x
  refine ⟨S, fun x hx => (Finset.mem_filter.mp hx).2, ?_⟩
  have ub : moment (8192*p) H ≤
      (𝔼 x, H x ^ (8192*p) * score S x) + 524288*(1+1/32768:ℝ)^(8192*p) := by
    rw [← Fintype.expect_const (ι := Cube n) (524288*(1+1/32768:ℝ)^(8192*p)),
      ← Finset.expect_add_distrib]
    refine Finset.expect_le_expect fun x _ => ?_
    unfold score ind
    split
    · simp only [sub_self, mul_zero, sub_zero, mul_one]
      exact le_add_of_nonneg_right (by positivity)
    · rename_i hx
      have h₀ : 0 ≤ H x := by
        unfold H conv mu ind
        apply Finset.expect_nonneg
        intro y _
        split_ifs <;> positivity
      have hx' : H x < 1+1/32768 := lt_of_not_ge fun h =>
        hx (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
      linarith only [pow_le_pow_left₀ h₀ hx'.le (8192*p)]
  change 1 ≤ 𝔼 x, H x ^ (8192*p) * score S x
  linarith only [small_power p hp, large, ub]

end Threewise.Increment
