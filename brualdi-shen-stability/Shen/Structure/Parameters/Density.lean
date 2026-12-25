module

public import Shen.Structure.Parameters.Alphabet
public import Shen.Structure.Scale

@[expose] public section
namespace BrualdiShen.Parameters
set_option exponentiation.threshold 100000
variable {r : ℕ}

theorem rows_upper (hr : 0 < r) (hd : 2^96100 ≤ alphabet r) :
    r ≤ alphabet r ^ 96101 := by
  calc
    r ≤ (2 * alphabet r)^96100 :=
      (upper r).le.trans (Nat.pow_le_pow_left (by have := alphabet_pos hr; omega) _)
    _ ≤ alphabet r ^ 96101 := by
      rw [mul_pow, pow_succ' (alphabet r) 96100]
      exact Nat.mul_le_mul_right _ hd

theorem inverse_density (hr : 0 < r) (hd : 2^96100 ≤ alphabet r) :
    (radius r ^ 4)⁻¹ ≤ (alphabet r : ℝ) := by
  have h := (rows_upper hr hd).trans
    (Nat.pow_le_pow_right (alphabet_pos hr) (by decide : 96101 ≤ 100000))
  have he : ((radius r ^ 4)⁻¹)^100000 ≤ (alphabet r : ℝ)^100000 := by
    rw [inv_pow, ← pow_mul, show 4 * 100000 = 400000 by rfl, radius_pow, inv_inv]
    exact_mod_cast h
  exact le_of_not_gt (fun hlt => he.not_gt
    (pow_lt_pow_left₀ hlt (Nat.cast_nonneg _) (by decide)))

/-- Uniformly absorb fixed losses of total degree strictly below 100. -/
theorem density_budget (hr : 0 < r) (hd : 2^96100 ≤ alphabet r)
    (C a b : ℕ) (hc : C ≤ alphabet r) (hab : a + b < 100) :
    (C : ℝ) * (alphabet r : ℝ)^a * ((radius r ^ 4)⁻¹)^b ≤ size r := by
  have h := inverse_density hr hd
  have hC : (C : ℝ) ≤ alphabet r := by exact_mod_cast hc
  have := radius_pos hr
  refine (mul_le_mul (mul_le_mul_of_nonneg_right hC (by positivity))
    (pow_le_pow_left₀ (by positivity) h b) (by positivity) (by positivity)).trans ?_
  rw [← pow_succ', ← pow_add]
  have hp := (Nat.pow_le_pow_right (alphabet_pos hr)
    (show a + 1 + b ≤ 100 by omega)).trans (size_lower hr)
  exact_mod_cast hp

/-- Choose the row threshold before either board dimension. The degree
and density losses may then vary throughout the indicated range. -/
theorem uniform_budget (C : ℕ) :
    ∃ R : ℕ, ∀ {r c : ℕ}, R ≤ r → r ≤ c^10 →
      C ≤ alphabet r ∧ C ≤ size r ∧ C * scale r ^ 90 ≤ c ∧
      (radius r ^ 4)⁻¹ ≤ (alphabet r : ℝ) ∧
      ∀ a b : ℕ, a + b < 100 →
        (C : ℝ) * (alphabet r : ℝ)^a * ((radius r ^ 4)⁻¹)^b ≤ size r := by
  refine ⟨max 1 (max ((max C (2^96100))^96100)
    (((C * (2^96100 * 96001)^90)^10)^96100)), ?_⟩
  intro r c h hc
  obtain ⟨hr,h⟩ := max_le_iff.mp h
  obtain ⟨hh,hscale⟩ := max_le_iff.mp h
  obtain ⟨hC,hd⟩ := max_le_iff.mp (le_alphabet hh)
  exact ⟨hC,hC.trans ((Nat.le_self_pow (by decide) _).trans (size_lower hr)),
    scale_budget C hr hscale hc, inverse_density hr hd,
    fun a b => density_budget hr hd C a b hC⟩

end BrualdiShen.Parameters
