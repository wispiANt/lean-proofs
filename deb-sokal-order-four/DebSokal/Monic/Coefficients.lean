module

public import DebSokal.Monic.Factorization

/-!
# Coefficient identification for normalized rows

Use the translated polynomial to recover each coefficient of a normalized row. A
factorization then gives equality between its zero-extended row vector and the product
vector `seed`.
-/

@[expose] public section

noncomputable section
namespace DebSokal.Three.Gen
open Triangles Peel Translate Translate.Root Finset
variable {s : Data} {n : ℕ}

lemma identify (A : Array2) (h : ∀ j, n < j → A n j = 0)
    (e : ∀ x, move A x n 0 = F s n x) (j : ℕ) : A n j = family s n j := by
  have eq (k : ℕ) : ∀ x, move A x n k = jetAt s n k x := by
    induction k with
    | zero => exact e
    | succ k ih =>
      intro x
      have p : Root.D (fun u => move A u n k) x (((k:ℝ)+1)*move A x n (k+1)) := by
        apply Root.D.of_slope
        simpa only [one_mul,mul_one] using row_slope A x 1 n k
      rw [show (fun u => move A u n k) = jetAt s n k from funext ih] at p
      exact mul_left_cancel₀ (show (k:ℝ)+1 ≠ 0 by positivity) (p.unique (jet s n k x))
  have z := eq j 0
  rw [jetAt,move_zero (lower s)] at z
  apply Eq.trans _ z
  rw [move,sum_eq_single j]
  · by_cases u : n < j
    · rw [h _ u];simp
    simp
  · intro l _ ne
    rcases lt_or_gt_of_ne ne with lt|gt
    · simp [Nat.choose_eq_zero_of_lt lt]
    simp [zero_pow (Nat.sub_ne_zero_of_lt gt)]
  · intro u
    simp [h _ (show n < j by simp at u;omega)]

def row (s : Data) (n : ℕ) : Vec := fun k => if 0 ≤ k then family s n k.toNat else 0

lemma entry (s : Data) (n j : ℕ) : row s n j = family s n j := by simp [row]

lemma coeff {l : List ℝ} (h : Simple s n l) : seed l = row s n := by
  obtain ⟨rfl,_,e⟩ := h
  funext i
  by_cases hi : 0 ≤ i
  · obtain ⟨j,rfl⟩ := Int.eq_ofNat_of_zero_le hi
    rw [entry]
    apply identify (fun _ k => seed l k) (fun k hk => outside l _ (.inr (by exact_mod_cast hk)))
    intro x
    rw [e,← value]
    simp [move]
  rw [outside l i (.inl (by omega)),row,ite_eq_right hi]
end DebSokal.Three.Gen
