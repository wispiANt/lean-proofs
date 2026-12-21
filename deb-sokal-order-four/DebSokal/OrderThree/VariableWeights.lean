module

public import DebSokal.OrderThree.Operators
public import DebSokal.Roots.Translation
public import DebSokal.Recurrence.Diagonal
public import DebSokal.Recurrence.ReverseUpdate
public import DebSokal.Recurrence.ReverseIndex

/-!
# Reversed rows with independent positive weights

Allow the weight in each row update to vary. The resulting family has unit diagonal and is
positive throughout its triangular support for positive weights. The Eulerian weights
recover the reversed array.
-/

@[expose] public section

noncomputable section
namespace DebSokal.Three
open Triangles Peel Translate Translate.Root Finset
variable {s : ℕ → ℝ} {n : ℕ}

def family (s : ℕ → ℝ) : Array2
  | 0,0 => 1
  | 0,_+1 => 0
  | n+1,0 => s n * family s n 0
  | n+1,j+1 => (s n+(j+1:ℝ))*family s n (j+1) + ((n:ℝ)+1-j)*family s n j

lemma vanishing (s : ℕ → ℝ) {j : ℕ} (h : n < j) : family s n j = 0 := by
  induction n generalizing j with
  | zero => cases j with
    | zero => omega
    | succ j => rfl
  | succ n ih =>
    cases j with
    | zero => omega
    | succ j => rw [family,ih (by omega : n<j+1),ih (by omega : n<j)];ring

lemma diag (s : ℕ → ℝ) (n : ℕ) : family s n n = 1 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [family,ih,vanishing s (by omega : n<n+1)];ring

lemma lower (s : ℕ → ℝ) : Lower (family s) :=
  ⟨fun n => by rw [diag];exact zero_lt_one,fun _ _ h => vanishing s h⟩

lemma filled (hs : ∀ i, 0 < s i) (n j : ℕ) (h : j ≤ n) : 0 < family s n j := by
  induction n generalizing j with
  | zero => rw [show j=0 by omega,diag];norm_num
  | succ n ih =>
    cases j with
    | zero => exact mul_pos (hs n) (ih _ (by omega))
    | succ j =>
      rw [family]
      have a : 0 ≤ family s n (j+1) := by
        rcases le_or_gt (j+1) n with e|e
        · exact (ih _ e).le
        rw [vanishing s e]
      have b : 0 < (n:ℝ)+1-j :=
        sub_pos.mpr ((Nat.cast_le.mpr (show j ≤ n by omega)).trans_lt (lt_add_one _))
      exact add_pos_of_nonneg_of_pos (mul_nonneg (by have := hs n;positivity) a)
        (mul_pos b (ih _ (by omega)))

lemma specialize (s : ℝ) : family (Peel.weight s) = original s 0 := by
  funext n j
  induction n generalizing j with
  | zero =>
    cases j with
    | zero => rw [diag,monic]
    | succ j => rw [vanishing _ (by omega : 0 < j+1),(original_lower _ _).2 _ _ (by omega)]
  | succ n ih =>
    cases j with
    | zero => rw [family,rec_zero,ih]
    | succ j => rw [family,source_update,ih,ih]

end DebSokal.Three
