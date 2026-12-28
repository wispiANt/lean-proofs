module

public import FixedProof.Scores.DriftB
public import FixedProof.Scores.OddB

@[expose] public section

/-! Lemma 43 (b): `P E ψ(T/P) = M(φ) + O(P⁻¹ E (T - Z₀)² + A S²/m)`. The score is taken at rank `0`, so no telescoping of `E (T - Z)²` is needed. -/
open Finset
open scoped Pointwise

namespace Last.Sc
variable {n m : ℕ}

theorem taylor_quad {g g1 g2 : ℝ → ℝ} (hg : ∀ x, HasDerivAt g (g1 x) x) (hg1 : ∀ x, HasDerivAt g1 (g2 x) x) {C : ℝ} (hC : ∀ x, |g2 x| ≤ C) (x y : ℝ) :
    |g y - g x - g1 x * (y - x)| ≤ C * (y - x) ^ 2 := by
  have C0 : 0 ≤ C := (abs_nonneg _).trans (hC 0)
  have l : ∀ s, |g1 s - g1 x| ≤ C * |s - x| := fun s => by
    have := convex_univ.norm_image_sub_le_of_norm_hasDerivWithin_le (fun z _ => (hg1 z).hasDerivWithinAt)
      (fun z _ => hC z) (Set.mem_univ x) (Set.mem_univ s)
    simpa only [Real.norm_eq_abs] using this
  have hb : ∀ s ∈ Set.uIcc x y, ‖g1 s - g1 x‖ ≤ C * |y - x| := fun s hs => by
    rw [Real.norm_eq_abs]
    exact (l s).trans (mul_le_mul_of_nonneg_left (Set.abs_sub_left_of_mem_uIcc hs) C0)
  have h1 := (convex_uIcc x y).norm_image_sub_le_of_norm_hasDerivWithin_le (f := fun s => g s - g1 x * s) (f' := fun s => g1 s - g1 x)
    (fun s _ => by
      have := (hg s).sub ((hasDerivAt_id s).const_mul (g1 x))
      exact (this.congr_deriv (by simp)).hasDerivWithinAt) hb Set.left_mem_uIcc Set.right_mem_uIcc
  rw [Real.norm_eq_abs, Real.norm_eq_abs] at h1
  calc _ = |g y - g1 x * y - (g x - g1 x * x)| := by congr 1; ring
    _ ≤ C * |y - x| * |y - x| := h1
    _ = _ := by rw [mul_assoc, ← sq, sq_abs]

variable {lam P : ℝ}

theorem phi_d1_le (hl : 0 ≤ lam) (x : ℝ) : |-(lam * x) * phi lam x| ≤ 1 + lam := by
  have p0 := phi_pos lam x
  have p1 := phi_le_one hl x
  have h1 := (phi_mom hl x).1
  rw [neg_mul, abs_neg, abs_mul, abs_mul, abs_of_nonneg hl, abs_of_pos p0]
  have h2 : |x| ≤ (1 + x ^ 2) / 2 := by rw [← sq_abs]; nlinarith [sq_nonneg (|x| - 1)]
  calc _ ≤ lam * ((1 + x ^ 2) / 2) * phi lam x := by gcongr
    _ = (lam * phi lam x + lam * x ^ 2 * phi lam x) / 2 := by ring
    _ ≤ (lam * 1 + 2) / 2 := by gcongr
    _ ≤ _ := by linarith

theorem phi_scaled2 (hP : 0 < P) (z : ℝ) : HasDerivAt (fun z => -(lam * (z / P)) * phi lam (z / P) / P)
    ((lam ^ 2 * (z / P) ^ 2 - lam) * phi lam (z / P) / P ^ 2) z := by
  have h1 := ((((hasDerivAt_id z).div_const P).const_mul lam).neg.mul (phi_scaled (lam := lam) hP z)).div_const P
  refine (show HasDerivAt (fun z => -(lam * (z / P)) * phi lam (z / P) / P) _ z from h1).congr_deriv ?_
  simp only [id, Pi.neg_apply]; ring

theorem phi_scaled2_le (hl : 0 ≤ lam) (z : ℝ) : |(lam ^ 2 * (z / P) ^ 2 - lam) * phi lam (z / P) / P ^ 2| ≤ 3 * lam / P ^ 2 := by
  have p0 := phi_pos lam (z / P)
  have p1 := phi_le_one hl (z / P)
  have h1 := (phi_mom hl (z / P)).1
  have h0 : 0 ≤ lam * (z / P) ^ 2 * phi lam (z / P) := by positivity
  rw [abs_div, abs_of_nonneg (sq_nonneg P)]
  refine div_le_div_of_nonneg_right ?_ (sq_nonneg P)
  rw [show (lam ^ 2 * (z / P) ^ 2 - lam) * phi lam (z / P) = lam * (lam * (z / P) ^ 2 * phi lam (z / P) - phi lam (z / P)) by ring, abs_mul,
    abs_of_nonneg hl, mul_comm 3]
  gcongr
  rw [abs_le]; constructor <;> linarith

/-- `P ψ(T/P) = T φ(Z/P) + h₀(Z) + O((T - Z)²/P)` -/
theorem psi_taylor (hl : 0 ≤ lam) (hP : 0 < P) (T z : ℝ) :
    |P * psi lam (T / P) - T * phi lam (z / P) - (P * psi lam (z / P) - z * phi lam (z / P))| ≤ (1 + lam) / P * (T - z) ^ 2 := by
  have h1 := taylor_quad (psi_deriv lam) (phi_deriv lam) (phi_d1_le hl) (z / P) (T / P)
  have e : P * psi lam (T / P) - T * phi lam (z / P) - (P * psi lam (z / P) - z * phi lam (z / P)) =
      P * (psi lam (T / P) - psi lam (z / P) - phi lam (z / P) * (T / P - z / P)) := by field_simp; ring
  rw [e, abs_mul, abs_of_pos hP]
  calc _ ≤ P * ((1 + lam) * (T / P - z / P) ^ 2) := by gcongr
    _ = _ := by field_simp

/-- **Lemma 43 (b)** at the score of rank `0`, in terms of `E T φ(Y₀)`: any integer valued or real `T` -/
theorem lemma43b_third (hm : m ≤ n) (hl : 0 ≤ lam) (hP : 0 < P) {A : ℝ} (hA : 0 ≤ A) {e : Fin n → ℝ} (he : Centred m e) (hb : ∀ x, |e x| ≤ A)
    (X : Finset (Fin n)) (T : Equiv.Perm (Fin n) → ℝ) :
    |avg n m (fun σ => P * psi lam (T σ / P)) - avg n m fun σ => T σ * phi lam (lin e (σ • X) / P)| ≤
      (1 + lam) / P * avg n m (fun σ => (T σ - lin e (σ • X)) ^ 2) + 720 * lam * A * normSq e / P ^ 2 := by
  have h1 := lemma43b_odd hm hl hP hA he hb X
  have h2 : |avg n m fun σ => P * psi lam (T σ / P) - T σ * phi lam (lin e (σ • X) / P) -
      (P * psi lam (lin e (σ • X) / P) - lin e (σ • X) * phi lam (lin e (σ • X) / P))| ≤ (1 + lam) / P * avg n m (fun σ => (T σ - lin e (σ • X)) ^ 2) := by
    rw [← avg_mul]; exact (abs_avg _).trans (avg_mono fun σ _ => psi_taylor hl hP _ _)
  rw [avg_sub, avg_sub] at h2
  have h3 := abs_add_le _ _ |>.trans (add_le_add h2 h1)
  rwa [sub_add_cancel] at h3

end Last.Sc
