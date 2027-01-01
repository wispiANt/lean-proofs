module
public import ExtentGap.Dictionary

noncomputable section
@[expose] public section
open Classical Finset
namespace ExtentGap
variable {n : ℕ}

def totalRisk (n : ℕ) (m : ℕ → ℕ) (b : ℝ) :=
  ∑ k ∈ range (n+1), (2:ℝ)^(4*n*(k+1)) *
    ((scale n * scale k)^(2*m k) * momentCount k (m k) / b^(2*m k))

def penalty (b : ℝ) (m : ℕ → ℕ) (f : PolynomialSample n) (k : ℕ) :=
  ∑ s : Test n k, ‖pairing (wave f.1) s.1‖ ^ (2*m k) / b^(2*m k)

theorem penalty_nonneg (b : ℝ) (m : ℕ → ℕ) (f : PolynomialSample n) (k : ℕ) :
    0 ≤ penalty b m f k := by
  apply sum_nonneg
  intro s _
  rw [pow_mul b]
  positivity

theorem mean_penalty (hn : 1 ≤ n) (b : ℝ) (m : ℕ → ℕ) :
    ∑ f : PolynomialSample n, ∑ k ∈ range (n+1), penalty b m f k ≤
      Fintype.card (PolynomialSample n) * totalRisk n m b := by
  rw [sum_comm,totalRisk,mul_sum]
  apply sum_le_sum
  intro k hk
  have hc : (Fintype.card (Test n k) : ℝ) ≤ 2^(4*n*(k+1)) := by
    exact_mod_cast card_tests (Nat.le_of_lt_succ (mem_range.mp hk)) hn
  unfold penalty
  rw [sum_comm]
  let R := (scale n * scale k)^(2*m k) *
    (Fintype.card (PolynomialSample n) * (momentCount k (m k):ℝ)) / b^(2*m k)
  have hp : 0 ≤ R := by unfold R scale; rw [pow_mul b]; positivity
  calc
    _ ≤ ∑ _s : Test n k, R := by
      apply sum_le_sum
      intro s _
      simp_rw [div_eq_mul_inv, ← sum_mul]
      rw [← div_eq_mul_inv]
      exact div_le_div_of_nonneg_right (supported_moment _ s.2) (by rw [pow_mul b]; positivity)
    _ = (Fintype.card (Test n k):ℝ) * R := by simp
    _ ≤ (2:ℝ)^(4*n*(k+1)) * R := mul_le_mul_of_nonneg_right hc hp
    _ = _ := by unfold R; ring

theorem uniform_overlap (hn : 1 ≤ n) {b : ℝ} (hb : 0 < b) (m : ℕ → ℕ)
    (hr : totalRisk n m b < 1) :
    ∃ f : PolynomialSample n, ∀ s, Stabilizer add s → ‖pairing (wave f.1) s‖ ≤ b := by
  have he : ∃ f : PolynomialSample n, ∑ k ∈ range (n+1), penalty b m f k < 1 := by
    by_contra! h
    have h1 := (sum_le_sum (s := univ) (fun f _ => h f)).trans (mean_penalty hn b m)
    have h2 := mul_lt_mul_of_pos_left hr
      (by exact_mod_cast Fintype.card_pos : (0:ℝ) < Fintype.card (PolynomialSample n))
    simp at h1 h2
    exact (not_lt_of_ge h1) h2
  obtain ⟨f,hf⟩ := he
  refine ⟨f, ?_⟩
  intro s hs
  obtain ⟨k,hk,hsk⟩ := support_dim hs
  have h := (single_le_sum (fun j _ => penalty_nonneg b m f j)
    (mem_range.mpr (Nat.lt_succ_of_le hk))).trans_lt hf
  unfold penalty at h
  have hi := (single_le_sum (f := fun t : Test n k =>
    ‖pairing (wave f.1) t.1‖ ^ (2*m k) / b^(2*m k))
    (fun _ _ => by positivity) (mem_univ (⟨s,hsk⟩ : Test n k))).trans_lt h
  by_contra! hh
  exact (not_lt_of_ge ((one_le_div (by positivity : 0 < b^(2*m k))).mpr
    (pow_le_pow_left₀ hb.le hh.le _))) hi

theorem gap_from_count (hn : 1 ≤ n) {b : ℝ} (hb : 0 < b) (m : ℕ → ℕ)
    (hr : totalRisk n m b < 1) : (1 / b)^4 / 2^n ≤ gap n := by
  obtain ⟨f,hf⟩ := uniform_overlap hn hb m hr
  exact gap_lower f.2 hb hf

end ExtentGap
