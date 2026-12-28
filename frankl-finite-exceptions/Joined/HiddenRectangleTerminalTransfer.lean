module

public import Joined.HiddenAbsExchangeRectangle
public import Joined.HiddenExchangeRectangle

@[expose] public section

open Finset Window
open scoped BigOperators

namespace WindowRanks

private theorem finite_product_abs_bound {P Q : Type*} [Fintype P] [Fintype Q]
    (f : P → Q → ℝ) : ∃ B : ℝ, 0 ≤ B ∧ ∀ p q, |f p q| ≤ B := by
  classical
  let B := ∑ z : P × Q, |f z.1 z.2|
  exact ⟨B,sum_nonneg fun _ _ => abs_nonneg _,
    fun p q => single_le_sum (fun z _ => abs_nonneg (f z.1 z.2)) (mem_univ (p,q))⟩

/-- The actual unsigned exchange envelopes are bounded by four
times their terminal square-root norms. -/
theorem hidden_exchange_rectangle_from_terminal {n m d e : ℕ}
    (mode : HiddenFieldMode) (k l N M : ℕ)
    (hI : k+N ≤ n) (hO : l+M ≤ m)
    (hFitI : HiddenFieldMode.rec (motive := fun _ => Prop) (k+N ≤ d) (k+N+d ≤ n) mode)
    (hFitO : HiddenFieldMode.rec (motive := fun _ => Prop) (l+M ≤ e) (l+M+e ≤ m) mode)
    (g : Row n → Row m → ℝ) :
    let F (Y : Row m) (X : Row n) :=
      𝔼 A ∈ hiddenPartRows mode d X, 𝔼 B ∈ hiddenPartRows mode e Y, g A B
    let p₁ (p : Equiv.Perm (Fin n)) (q : Equiv.Perm (Fin m)) (i j : ℕ) :=
      |hiddenExchangeSum (F (orderedPrefix q (l+j))) (orderedPrefix p (k+i))|
    let p₂ (p : Equiv.Perm (Fin n)) (q : Equiv.Perm (Fin m)) (i j : ℕ) :=
      hiddenExchangeSquares (F (orderedPrefix q (l+j))) (orderedPrefix p (k+i))
    ∀ f : (Equiv.Perm (Fin n)) → (Equiv.Perm (Fin m)) → ℕ → ℕ → ℝ,
      (f = p₁ ∨ f = p₂) →
      Real.sqrt (𝔼 p : Equiv.Perm (Fin n), 𝔼 q : Equiv.Perm (Fin m),
        ((range (N+1)).sup' nonempty_range_add_one fun i =>
          (range (M+1)).sup' nonempty_range_add_one fun j => f p q i j)^2) ≤
       4*Real.sqrt (𝔼 p : Equiv.Perm (Fin n), 𝔼 q : Equiv.Perm (Fin m), (f p q N M)^2) := by
  classical
  intro F p₁ p₂ f hf
  have hS (A B : ℝ) (hA : A ≤ 16*B) (hB : 0 ≤ B) :
      Real.sqrt A ≤ 4*Real.sqrt B := by
    exact (Real.sqrt_le_sqrt hA).trans_eq (by rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 16)]; norm_num)
  have hn (f : Equiv.Perm (Fin n) → Equiv.Perm (Fin m) → ℝ) :
      0 ≤ (𝔼 p, 𝔼 q, (f p q)^2) := expect_nonneg fun _ _ => expect_nonneg fun _ _ => sq_nonneg _
  rcases hf with he | he
  · subst f
    obtain ⟨B,hB,hBd⟩ := finite_product_abs_bound (fun p q => p₁ p q N M)
    have hAbs (p : Equiv.Perm (Fin n)) (q : Equiv.Perm (Fin m)) :
        p₁ p q N M ≤ B := (le_abs_self _).trans (hBd p q)
    have H := hidden_product_exchange_abs_rectangle mode k l N M hI hO hFitI hFitO g B hB hAbs
    exact hS _ _ (by simpa only [p₁,F,sq_abs] using H) (hn _)
  · subst f
    obtain ⟨B,hB,hBd⟩ := finite_product_abs_bound (fun p q => p₂ p q N M)
    have hAbs (p : Equiv.Perm (Fin n)) (q : Equiv.Perm (Fin m)) :
        p₂ p q N M ≤ B := (le_abs_self _).trans (hBd p q)
    exact hS _ _ (hidden_product_exchange_square_rectangle mode k l N M hI hO hFitI hFitO g B hB hAbs)
      (hn _)

end WindowRanks
