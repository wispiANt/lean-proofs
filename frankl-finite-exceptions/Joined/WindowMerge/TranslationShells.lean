module

public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section

open scoped BigOperators
namespace WindowMerge

noncomputable section

/-- Shellwise Cauchy--Schwarz for a random displacement. The fourth moment
inside a shell costs the square root of that shell's mass times the
square root of its eighth-moment bound. -/
theorem shell_fourth_moment {Ω : Type*} [Fintype Ω] (n : ℕ)
    (shell : Ω → Fin n) (w f : Ω → ℝ) (P M : Fin n → ℝ) (hw : ∀ x, 0 ≤ w x)
    (hP : ∀ k, (∑ x, if shell x = k then w x else 0) ≤ P k)
    (hM : ∀ k, (∑ x, if shell x = k then w x*(f x)^8 else 0) ≤ M k) :
    (∑ x, w x*(f x)^4) ≤ ∑ k, Real.sqrt (P k*M k) := by
  let a (k : Fin n) (x : Ω) := if shell x = k then w x else 0
  let b (k : Fin n) (x : Ω) := if shell x = k then w x*(f x)^8 else 0
  let d (k : Fin n) (x : Ω) := if shell x = k then w x*(f x)^4 else 0
  have ha (k : Fin n) (x : Ω) : 0 ≤ a k x := by
    dsimp [a]
    split <;> first | apply hw | rfl
  have hb (k : Fin n) (x : Ω) : 0 ≤ b k x := by
    dsimp [b]
    split
    · exact mul_nonneg (hw x) (by rw [show (8:ℕ) = 2*4 by decide, pow_mul]; exact pow_nonneg (sq_nonneg _) _)
    · rfl
  have hs (k : Fin n) (x : Ω) : (d k x)^2 ≤ a k x * b k x := by
    by_cases h : shell x = k
    · simp only [a, b, d, h, ite_true]
      exact le_of_eq (by ring)
    · simp [a, b, d, h]
  have hk (k : Fin n) : (∑ x, d k x) ≤ Real.sqrt (P k*M k) := by
    have hcs := Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul Finset.univ
      (fun x _ => ha k x) (fun x _ => hb k x) (fun x _ => hs k x)
    have hm0 : 0 ≤ M k := (Finset.sum_nonneg fun x _ => hb k x).trans (hM k)
    have hp0 : 0 ≤ P k := (Finset.sum_nonneg fun x _ => ha k x).trans (hP k)
    have hbound := mul_le_mul (hP k) (hM k) (Finset.sum_nonneg fun x _ => hb k x) hp0
    have hroot := Real.sqrt_le_sqrt (hcs.trans hbound)
    rw [Real.sqrt_sq_eq_abs] at hroot
    exact (le_abs_self _).trans hroot
  calc
    _ = ∑ k, ∑ x, d k x := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro x _
      simp [d]
    _ ≤ _ := Finset.sum_le_sum fun k _ => hk k

/-- A displacement chosen from the same experiment is controlled by
the eighth-moment envelope on its displacement shell. This finite form
does not require independence of the displacement and the path. -/
theorem random_displacement_shell_moment {Ω : Type*} [Fintype Ω] (n : ℕ)
    (w Θ : Ω → ℝ) (D : Ω → ℝ → ℝ) (A : Fin (n+1) → Ω → ℝ)
    (P M : Fin (n+1) → ℝ) (hw : ∀ x, 0 ≤ w x)
    (hΘ : ∀ x, |Θ x| ≤ n)
    (hA : ∀ (k : Fin (n+1)) x (t : ℝ), |t| ≤ (k.val : ℝ) → |D x t| ≤ A k x)
    (hP : ∀ k : Fin (n+1), (∑ x, if (k.val : ℝ)-1 ≤ |Θ x| then w x else 0) ≤ P k)
    (hM : ∀ k, (∑ x, w x*(A k x)^8) ≤ M k) :
    (∑ x, w x*(D x (Θ x))^4) ≤ ∑ k, Real.sqrt (P k*M k) := by
  let shell (x : Ω) : Fin (n+1) :=
    ⟨⌈|Θ x|⌉₊, Nat.lt_succ_of_le (Nat.ceil_le.mpr (hΘ x))⟩
  apply shell_fourth_moment (n+1) shell w (fun x => D x (Θ x)) P M hw
  · intro k
    apply (Finset.sum_le_sum _).trans (hP k)
    intro x _
    by_cases hx : shell x = k
    · have hb : (k.val : ℝ)-1 ≤ |Θ x| := by
        rw [← hx]
        have hc := Nat.ceil_lt_add_one (abs_nonneg (Θ x))
        change (⌈|Θ x|⌉₊ : ℝ)-1 ≤ |Θ x|
        linarith
      simp [hx, hb]
    · rw [ite_eq_right hx]
      split <;> simp [hw x]
  · intro k
    apply (Finset.sum_le_sum _).trans (hM k)
    intro x _
    by_cases hx : shell x = k
    · rw [ite_eq_left hx]
      have hupper : |Θ x| ≤ k.val := by
        rw [← hx]
        exact Nat.le_ceil _
      have h := hA k x (Θ x) hupper
      refine mul_le_mul_of_nonneg_left ?_ (hw x)
      have he : |D x (Θ x)|^8 = (D x (Θ x))^8 := by
        rw [show (8 : ℕ) = 2*4 by decide, pow_mul, pow_mul, sq_abs]
      rw [← he]
      exact pow_le_pow_left₀ (abs_nonneg _) h _
    · rw [ite_eq_right hx]
      exact mul_nonneg (hw x) (by positivity)

/-- Two edgewise translation errors can be added at arbitrary dependent
displacements. The eighth-moment envelopes remain entirely one-edge. -/
theorem two_edge_displacement_shell_moment {Ω : Type*} [Fintype Ω] (n : ℕ)
    (w : Ω → ℝ) (Θ : Fin 2 → Ω → ℝ) (D : Fin 2 → Ω → ℝ → ℝ)
    (A : Fin 2 → Fin (n+1) → Ω → ℝ) (P M : Fin 2 → Fin (n+1) → ℝ)
    (hw : ∀ x, 0 ≤ w x) (hΘ : ∀ j x, |Θ j x| ≤ n)
    (hA : ∀ j (k : Fin (n+1)) x (t : ℝ), |t| ≤ (k.val : ℝ) → |D j x t| ≤ A j k x)
    (hP : ∀ j (k : Fin (n+1)),
      (∑ x, if (k.val : ℝ)-1 ≤ |Θ j x| then w x else 0) ≤ P j k)
    (hM : ∀ j (k : Fin (n+1)), (∑ x, w x*(A j k x)^8) ≤ M j k) :
    (∑ x, w x*(D 0 x (Θ 0 x)+D 1 x (Θ 1 x))^4) ≤
      8*(∑ j : Fin 2, ∑ k, Real.sqrt (P j k*M j k)) := by
  have hf (a b : ℝ) : (a+b)^4 ≤ 8*(a^4+b^4) := by
    have habs := pow_le_pow_left₀ (abs_nonneg (a+b)) (abs_add_le a b) 4
    rw [show (4:ℕ) = 2*2 by decide, pow_mul, sq_abs] at habs
    have hp : 0 ≤ (|a|-|b|)^2*(7*|a|^2+10*|a| * |b|+7*|b|^2) := by positivity
    have h : (|a|+|b|)^4 ≤ 8*(|a|^4+|b|^4) := by nlinarith only [hp]
    rw [show (4:ℕ) = 2*2 by decide, pow_mul |a|, pow_mul |b|, sq_abs, sq_abs, ← pow_mul, ← pow_mul] at h
    convert habs.trans h using 1
    ring
  have hj (j : Fin 2) : (∑ x, w x*(D j x (Θ j x))^4) ≤ ∑ k, Real.sqrt (P j k*M j k) :=
    random_displacement_shell_moment n w (Θ j) (D j) (A j) (P j) (M j) hw
      (hΘ j) (hA j) (hP j) (hM j)
  calc
    _ ≤ ∑ x, w x*(8*((D 0 x (Θ 0 x))^4+(D 1 x (Θ 1 x))^4)) :=
      Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (hf _ _) (hw x)
    _ = 8*((∑ x, w x*(D 0 x (Θ 0 x))^4)+(∑ x, w x*(D 1 x (Θ 1 x))^4)) := by
      rw [← Finset.sum_add_distrib, Finset.mul_sum]
      congr 1
      funext x
      ring
    _ ≤ _ := by
      rw [Fin.sum_univ_two]
      exact mul_le_mul_of_nonneg_left (add_le_add (hj 0) (hj 1)) (by norm_num)

end
end WindowMerge
