module

public import DebSokal.OrderThree.Minors

/-!
# A normalized recurrence with two varying parameters

Normalize the recurrence of Mao, equation (16), to have diagonal one. The data require
positive parameters and allow the second parameter to decrease by at most one per step.
Establish the support and signs of the entries.
-/

@[expose] public section

noncomputable section
namespace DebSokal.Three.Gen
open Triangles Peel Translate Translate.Root Finset
structure Data where
  a : ℕ → ℝ
  p : ℕ → ℝ
  ha : ∀ i, 0 < a i
  hp : ∀ i, 0 < p i
  step : ∀ i, p i ≤ p (i+1)+1

variable {s : Data} {n : ℕ}

def family (s : Data) : Array2
  | 0,0 => 1
  | 0,_+1 => 0
  | n+1,0 => (s.p n)⁻¹ * (s.a n * family s n 0)
  | n+1,j+1 => (s.p n)⁻¹ *
      ((s.a n+(j+1:ℝ))*family s n (j+1) + ((n:ℝ)+s.p n-j)*family s n j)

lemma vanishing (s : Data) {j : ℕ} (h : n < j) : family s n j = 0 := by
  induction n generalizing j with
  | zero => cases j with
    | zero => omega
    | succ j => rfl
  | succ n ih =>
    cases j with
    | zero => omega
    | succ j => rw [family,ih (by omega : n<j+1),ih (by omega : n<j)];ring

lemma diag (s : Data) (n : ℕ) : family s n n = 1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [family,ih,vanishing s (by omega : n<n+1)]
    have := s.hp n
    field_simp
    ring

lemma lower (s : Data) : Lower (family s) :=
  ⟨fun n => by rw [diag];exact zero_lt_one,fun _ _ h => vanishing s h⟩

lemma filled (s : Data) (n j : ℕ) (h : j ≤ n) : 0 < family s n j := by
  induction n generalizing j with
  | zero => rw [show j=0 by omega,diag];norm_num
  | succ n ih =>
    cases j with
    | zero => exact mul_pos (_root_.inv_pos.mpr (s.hp n)) (mul_pos (s.ha n) (ih _ (by omega)))
    | succ j =>
      rw [family]
      have a : 0 ≤ family s n (j+1) := by
        rcases le_or_gt (j+1) n with e|e
        · exact (ih _ e).le
        rw [vanishing s e]
      have b : 0 < (n:ℝ)+s.p n-j :=
        sub_pos.mpr ((Nat.cast_le.mpr (show j ≤ n by omega)).trans_lt (lt_add_of_pos_right _ (s.hp n)))
      apply mul_pos (_root_.inv_pos.mpr (s.hp n))
      exact add_pos_of_nonneg_of_pos (mul_nonneg (by have := s.ha n;positivity) a)
        (mul_pos b (ih _ (by omega)))

end DebSokal.Three.Gen
