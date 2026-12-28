module

public import FixedProof.Packets.DesignMoments

@[expose] public section

/-!
# Concentration of the variance of a uniform placement
-/

open Finset

namespace Packets

section
variable {Q Λ κ : Type*} [Fintype Q] [DecidableEq Q] [Fintype Λ] [DecidableEq Λ] [DecidableEq κ] [Nonempty (Q ≃ Λ)] {c : Λ → ℝ}

/-- `∑ (c(a_k) - c(b_k))²` -/
def Us (c : Λ → ℝ) (a b : κ → Q) (J : Finset κ) (σ : Q ≃ Λ) : ℝ := ∑ k ∈ J, (c (σ (a k)) - c (σ (b k))) ^ 2

lemma four_num {n D : ℝ} (hn : 8 ≤ n) (h : n * (n - 1) * (n - 2) * (n - 3) * D ≤ (2 * n) ^ 2) : D ≤ (2 / (n - 1)) ^ 2 * (1 + 8 / n) := by
  have h1 : 0 < n * (n - 1) * (n - 2) * (n - 3) := by
    have : 0 < n - 1 := by linarith
    have : 0 < n - 2 := by linarith
    have : 0 < n - 3 := by linarith
    positivity
  have e : (2 / (n - 1)) ^ 2 * (1 + 8 / n) = 4 * (n + 8) / ((n - 1) ^ 2 * n) := by
    have : n - 1 ≠ 0 := by linarith
    have : n ≠ 0 := by linarith
    field_simp; ring
  have h2 : 0 < (n - 1) ^ 2 * n := by have : 0 < n - 1 := by linarith
                                      positivity
  refine le_of_mul_le_mul_left (h.trans ?_) h1
  rw [e, mul_div_assoc', le_div_iff₀ h2]
  have h3 : n ^ 2 * (n - 1) ≤ (n + 8) * ((n - 2) * (n - 3)) := by nlinarith
  have h4 : 0 ≤ 4 * n * (n - 1) := by nlinarith
  nlinarith [mul_le_mul_of_nonneg_left h3 h4]

theorem var_Us (h0 : ∑ x, c x = 0) (h1 : ∑ x, c x ^ 2 = 1) {γ : ℝ} (hγ : ∀ x, |c x| ≤ γ) (hn : 8 ≤ Fintype.card Q) {a b : κ → Q}
    (hab : Function.Injective (Sum.elim a b)) (J : Finset κ) :
    Mod16.mean (fun σ : Q ≃ Λ => (Us c a b J σ - 2 * J.card / (Fintype.card Q - 1)) ^ 2) ≤
      (2 * J.card / (Fintype.card Q - 1)) ^ 2 * (8 / Fintype.card Q) + 8 * γ ^ 2 * J.card / (Fintype.card Q - 1) := by
  have hn' : (8 : ℝ) ≤ Fintype.card Q := by exact_mod_cast hn
  have df : ((Fintype.card Q).descFactorial 4 : ℝ) = (Fintype.card Q : ℝ) * (Fintype.card Q - 1) * (Fintype.card Q - 2) * (Fintype.card Q - 3) := by
    simp only [Nat.descFactorial, Nat.cast_mul, Nat.sub_zero]
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; push_cast; ring
  have inj : ∀ s t : κ ⊕ κ, Sum.elim a b s = Sum.elim a b t → s = t := fun s t h => hab h
  have ne : ∀ k, a k ≠ b k := fun k h => by simpa using inj (Sum.inl k) (Sum.inr k) h
  set n : ℝ := (Fintype.card Q : ℝ)
  have n1 : 0 < n - 1 := by linarith
  have T1 : ∀ k, Mod16.mean (fun σ : Q ≃ Λ => (c (σ (a k)) - c (σ (b k))) ^ 2) = 2 / (n - 1) := fun k => mean_diff h0 h1 (ne k) (by omega)
  have T2 : ∀ k l, Mod16.mean (fun σ : Q ≃ Λ => (c (σ (a k)) - c (σ (b k))) ^ 2 * (c (σ (a l)) - c (σ (b l))) ^ 2) ≤
      (2 / (n - 1)) ^ 2 * (1 + 8 / n) + if k = l then 4 * γ ^ 2 * (2 / (n - 1)) else 0 := fun k l => by
    split_ifs with h
    · subst h
      have b1 : 0 ≤ (2 / (n - 1)) ^ 2 * (1 + 8 / n) := by positivity
      refine le_trans ?_ (le_add_of_nonneg_left b1)
      rw [← T1 k, ← mm_mul]
      refine mm_mono fun σ => mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
      have := (abs_sub (c (σ (a k))) (c (σ (b k)))).trans (add_le_add (hγ _) (hγ _))
      rw [← sq_abs]
      calc _ ≤ (γ + γ) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) this 2
        _ = _ := by ring
    · rw [add_zero]
      have hi : Function.Injective ![a k, b k, a l, b l] := by
        have e : (![a k, b k, a l, b l] : Fin 4 → Q) = Sum.elim a b ∘ ![Sum.inl k, Sum.inr k, Sum.inl l, Sum.inr l] := by
          funext i; fin_cases i <;> rfl
        rw [e]; refine hab.comp ?_
        intro i j; fin_cases i <;> fin_cases j <;> simp [h, Ne.symm h]
      have := mean_four (Λ := Λ) h0 h1 hi
      rw [df] at this
      exact four_num hn' this
  have e1 : ∀ σ : Q ≃ Λ, (Us c a b J σ - 2 * J.card / (n - 1)) ^ 2 =
      ∑ k ∈ J, ∑ l ∈ J, (c (σ (a k)) - c (σ (b k))) ^ 2 * (c (σ (a l)) - c (σ (b l))) ^ 2 +
        ((-2 * (2 * J.card / (n - 1))) * ∑ k ∈ J, (c (σ (a k)) - c (σ (b k))) ^ 2 + (2 * J.card / (n - 1)) ^ 2) := fun σ => by
    rw [← sum_mul_sum]; unfold Us; ring
  simp only [e1]; rw [mm_add, mm_add, mm_const, mm_mul, mm_sum, mm_sum, sum_congr rfl fun k _ => T1 k]
  have e2 : ∑ k ∈ J, Mod16.mean (fun σ : Q ≃ Λ => ∑ l ∈ J, (c (σ (a k)) - c (σ (b k))) ^ 2 * (c (σ (a l)) - c (σ (b l))) ^ 2) ≤
      ∑ k ∈ J, ∑ l ∈ J, ((2 / (n - 1)) ^ 2 * (1 + 8 / n) + if k = l then 4 * γ ^ 2 * (2 / (n - 1)) else 0) := by
    refine sum_le_sum fun k _ => ?_
    rw [mm_sum]; exact sum_le_sum fun l _ => T2 k l
  have e3 : ∑ k ∈ J, ∑ l ∈ J, ((2 / (n - 1)) ^ 2 * (1 + 8 / n) + if k = l then 4 * γ ^ 2 * (2 / (n - 1)) else 0) =
      (J.card : ℝ) ^ 2 * ((2 / (n - 1)) ^ 2 * (1 + 8 / n)) + J.card * (4 * γ ^ 2 * (2 / (n - 1))) := by
    have : ∀ k ∈ J, ∑ l ∈ J, ((2 / (n - 1)) ^ 2 * (1 + 8 / n) + if k = l then 4 * γ ^ 2 * (2 / (n - 1)) else 0) =
        J.card * ((2 / (n - 1)) ^ 2 * (1 + 8 / n)) + 4 * γ ^ 2 * (2 / (n - 1)) := fun k hk => by
      rw [sum_add_distrib, sum_const, nsmul_eq_mul, sum_ite_eq, ite_eq_left hk]
    rw [sum_congr rfl this, sum_const, nsmul_eq_mul]; ring
  rw [e3] at e2
  rw [sum_const, nsmul_eq_mul]
  refine (add_le_add_left e2 _).trans (le_of_eq ?_)
  ring
end
end Packets
