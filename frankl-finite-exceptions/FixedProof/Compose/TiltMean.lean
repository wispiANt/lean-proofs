module

public import FixedProof.Greedy.Defs

@[expose] public section

open Finset
open scoped BigOperators Pointwise

namespace Last

variable {n m t u : ℕ}
variable {g : Finset (Fin n) → Finset (Fin n) → ℝ}

theorem avg_square_cs (a b : Equiv.Perm (Fin n) → ℝ) :
    |avg n m (fun σ => a σ * b σ)| ≤ √(avg n m (fun σ => a σ ^ 2)) *
      √(avg n m (fun σ => b σ ^ 2)) := by
  rw [← Real.sqrt_mul (avg_nonneg fun _ _ => sq_nonneg _)]
  exact Real.abs_le_sqrt (avg_mul_sq_le a b)

/-- Cauchy–Schwarz with respect to the designated law of chains. -/
theorem dmean_cs (g0 : ∀ H R, 0 ≤ g H R)
    (a b : Equiv.Perm (Fin n) → ℝ) :
    |dmean n m t u g (fun σ => a σ * b σ)| ≤
      √(dmean n m t u g (fun σ => a σ ^ 2)) *
        √(dmean n m t u g (fun σ => b σ ^ 2)) := by
  let w := fun σ : Equiv.Perm (Fin n) => g (σ • holes n m t) (σ • reps n (u + t - 1))
  let A := fun σ => √(w σ) * a σ
  let B := fun σ => √(w σ) * b σ
  have w0 (σ) : 0 ≤ w σ := g0 _ _
  have hab : dmean n m t u g (fun σ => a σ * b σ) =
      avg n m (fun σ => A σ * B σ) := by
    unfold dmean
    apply avg_congr
    intro σ _
    change w σ * (a σ * b σ) = _
    simp only [A, B]
    calc
      _ = (√(w σ) ^ 2) * (a σ * b σ) := by rw [Real.sq_sqrt (w0 σ)]
      _ = _ := by ring
  have ha : dmean n m t u g (fun σ => a σ ^ 2) = avg n m (fun σ => A σ ^ 2) := by
    unfold dmean
    apply avg_congr
    intro σ _
    change w σ * a σ ^ 2 = _
    simp only [A, mul_pow, Real.sq_sqrt (w0 σ)]
  have hb : dmean n m t u g (fun σ => b σ ^ 2) = avg n m (fun σ => B σ ^ 2) := by
    unfold dmean
    apply avg_congr
    intro σ _
    change w σ * b σ ^ 2 = _
    simp only [B, mul_pow, Real.sq_sqrt (w0 σ)]
  rw [hab, ha, hb]
  exact avg_square_cs A B


theorem dmean_mono (g0 : ∀ H R, 0 ≤ g H R) {a b : Equiv.Perm (Fin n) → ℝ}
    (h : ∀ σ ∈ sides n m, a σ ≤ b σ) : dmean n m t u g a ≤ dmean n m t u g b :=
  avg_mono fun σ hs => mul_le_mul_of_nonneg_left (h σ hs) (g0 _ _)

theorem dmean_const_mul (k : ℝ) (a : Equiv.Perm (Fin n) → ℝ) :
    dmean n m t u g (fun σ => k * a σ) = k * dmean n m t u g a := by
  unfold dmean
  rw [← avg_mul]
  exact avg_congr fun σ _ => by ring

theorem dmean_add (a b : Equiv.Perm (Fin n) → ℝ) :
    dmean n m t u g (fun σ => a σ + b σ) = dmean n m t u g a + dmean n m t u g b := by
  unfold dmean
  simp only [mul_add, avg_add]

theorem dmean_sub (a b : Equiv.Perm (Fin n) → ℝ) :
    dmean n m t u g (fun σ => a σ - b σ) = dmean n m t u g a - dmean n m t u g b := by
  unfold dmean
  simp only [mul_sub, avg_sub]

/-- Replace the fixed score by the score of a row's free labels in the weighted cutoff. -/
theorem dmean_test_gap (g0 : ∀ H R, 0 ≤ g H R) (T Y Y' : Equiv.Perm (Fin n) → ℝ)
    (p : ℝ → ℝ) {C M G J : ℝ} (hC : 0 ≤ C)
    (hp : ∀ x y, |p x - p y| ≤ C * |x - y| * (|x - y| + 2 * |y|))
    (hT : dmean n m t u g (fun σ => T σ ^ 2) ≤ M)
    (hY : dmean n m t u g (fun σ => Y σ ^ 4) ≤ J)
    (hG : dmean n m t u g (fun σ => (Y' σ - Y σ) ^ 4) ≤ G) :
    |dmean n m t u g (fun σ => T σ * p (Y' σ)) -
      dmean n m t u g (fun σ => T σ * p (Y σ))| ≤
        √M * √(C ^ 2 * (2 * G + 8 * (√J * √G))) := by
  have hm : dmean n m t u g (fun σ => Y σ ^ 2 * (Y' σ - Y σ) ^ 2) ≤ √J * √G := by
    refine (le_abs_self _).trans ((dmean_cs g0 (fun σ => Y σ ^ 2)
      (fun σ => (Y' σ - Y σ) ^ 2)).trans ?_)
    simp only [← pow_mul]
    exact mul_le_mul (Real.sqrt_le_sqrt hY) (Real.sqrt_le_sqrt hG)
      (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  have hp2 : dmean n m t u g (fun σ => (p (Y' σ) - p (Y σ)) ^ 2) ≤
      C ^ 2 * (2 * G + 8 * (√J * √G)) := calc
    _ ≤ dmean n m t u g (fun σ =>
        C ^ 2 * (2 * (Y' σ - Y σ) ^ 4 + 8 * (Y σ ^ 2 * (Y' σ - Y σ) ^ 2))) := by
      apply dmean_mono g0
      intro σ _
      let δ := |Y' σ - Y σ|
      let y := |Y σ|
      have eδ : δ ^ 2 = (Y' σ - Y σ) ^ 2 := sq_abs _
      have ey : y ^ 2 = Y σ ^ 2 := sq_abs _
      have h := pow_le_pow_left₀ (abs_nonneg _) (hp (Y' σ) (Y σ)) 2
      rw [sq_abs] at h
      refine h.trans ?_
      change (C * δ * (δ + 2 * y)) ^ 2 ≤ _
      calc
        _ ≤ C ^ 2 * δ ^ 2 * (2 * δ ^ 2 + 8 * y ^ 2) := by
          rw [mul_pow, mul_pow]
          exact mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg (δ - 2 * y)]) (by positivity)
        _ = _ := by rw [eδ, ey]; ring
    _ = C ^ 2 * (2 * dmean n m t u g (fun σ => (Y' σ - Y σ) ^ 4) +
        8 * dmean n m t u g (fun σ => Y σ ^ 2 * (Y' σ - Y σ) ^ 2)) := by
      rw [dmean_const_mul, dmean_add, dmean_const_mul, dmean_const_mul]
    _ ≤ _ := by gcongr
  rw [← dmean_sub]
  simp only [← mul_sub]
  exact (dmean_cs g0 T (fun σ => p (Y' σ) - p (Y σ))).trans
    (mul_le_mul (Real.sqrt_le_sqrt hT) (Real.sqrt_le_sqrt hp2)
      (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))

end Last
