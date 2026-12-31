module
public import AsymmetricCovering.SuffixCoarse
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Cost averaged over a common syndrome, followed by suffix normalization. -/
@[expose] public section
namespace AsymmetricCovering
open Finset

def PrefixFamily (m R : ℕ) (a b : ℝ) : Prop :=
  ∃ (I : Type) (_ : Fintype I) (_ : Nonempty I) (C B : I → Finset (Word m)),
    (∀ i, ∀ x ∉ B i, ∃ c ∈ C i, x ⊆ c ∧ (c \ x).card ≤ R) ∧
    (∑ i, ((C i).card : ℝ)) ≤ Fintype.card I * ((2:ℝ)^m * a) ∧
    (∑ i, ((B i).card : ℝ)) ≤ Fintype.card I * ((2:ℝ)^m * b)

theorem average_repair {m R : ℕ} {a b : ℝ} (h : PrefixFamily m R a b) (k : ℕ) :
    (D (m+k) R:ℝ) ≤ 2^m * a * 2^k + 2^m * b * D k R := by
  obtain ⟨I,_,_,C,B,hg,hc,hb⟩ := h
  have h₀ (i : I) : (D (m+k) R:ℝ) ≤ (C i).card * (2:ℝ)^k + (B i).card * (D k R:ℝ) := by
    exact_mod_cast repaired_le (k := k) (C i) (B i) (hg i)
  have h₁ := sum_le_sum (s := univ) fun i _ => h₀ i
  rw [sum_const,nsmul_eq_mul,card_univ,sum_add_distrib,← sum_mul,← sum_mul] at h₁
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < Fintype.card I by positivity)
  rw [mul_add,← mul_assoc _ _ ((2:ℝ)^k),← mul_assoc _ _ (D k R:ℝ)]
  exact h₁.trans (add_le_add (mul_le_mul_of_nonneg_right hc (by positivity))
    (mul_le_mul_of_nonneg_right hb (Nat.cast_nonneg _)))

theorem finite_repair {n m k R : ℕ} {a b δ C : ℝ} (h : PrefixFamily m R a b)
    (hb : 0 ≤ b) (hs : (k:ℝ)^R * D k R / 2^k ≤ C)
    (hn : n = m+k) (hd : 0 < δ) (hk : δ*n ≤ k) :
    (n:ℝ)^R * D n R / 2^n ≤ (n:ℝ)^R * a + C / δ^R * b := by
  have h₀ : (n:ℝ)^R * D k R ≤ C / δ^R * 2^k := by
    rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity),mul_right_comm,mul_comm _ (δ^R),← mul_pow]
    rw [div_le_iff₀ (by positivity : (0:ℝ) < 2^k)] at hs
    exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hk _)
      (Nat.cast_nonneg _)).trans hs
  have h₁ := average_repair h k
  rw [← hn] at h₁
  rw [div_le_iff₀ (by positivity : (0:ℝ) < 2^n)]
  refine (mul_le_mul_of_nonneg_left h₁ (pow_nonneg (Nat.cast_nonneg _) _)).trans ?_
  rw [show (2:ℝ)^n = 2^m * 2^k by rw [hn,pow_add]]
  linarith only [mul_le_mul_of_nonneg_left h₀ (show 0 ≤ (2:ℝ)^m * b by positivity)]

end AsymmetricCovering
