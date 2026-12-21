module

public import DebSokal.OrderThree.Factorization

/-!
# From a factorization to the coefficient vector

Evaluate the product represented by `seed` and identify its coefficients with the row
entries. Both vectors are extended by zero outside their natural support, so the equality
holds at every integer index.
-/

@[expose] public section

noncomputable section
namespace DebSokal.Three
open Triangles Peel Translate Translate.Root Finset
variable {s : ℕ → ℝ} {n : ℕ}

lemma outside (l : List ℝ) (i : ℤ) (e : i < 0 ∨ l.length < i) : seed l i = 0 := by
  induction l generalizing i with
  | nil => simp [seed,o,show i ≠ 0 by simp at e;omega]
  | cons a l ih =>
    simp only [List.length_cons,Nat.cast_succ] at e
    rw [seed,A,ih i (by omega),ih (i-1) (by omega)];ring

lemma value (l : List ℝ) (x : ℝ) :
    ∑ j ∈ range (l.length+1), seed l j * x^j = Root.prod l x := by
  induction l with
  | nil => simp [seed,o,Root.prod]
  | cons a l ih =>
    rw [Root.prod,← ih,List.length_cons,seed]
    simp only [A,add_mul,mul_assoc,sum_add_distrib,← mul_sum]
    rw [sum_range_succ (fun j => seed l j * x^j) (l.length+1),
      sum_range_succ' (fun j : ℕ => seed l (j-1:ℤ) * x^j) (l.length+1)]
    simp only [Nat.cast_zero,Nat.cast_succ,add_sub_cancel_right,
      outside l _ (.inl (by decide : (0:ℤ)-1 < 0)),
      outside l _ (.inr (by omega : (l.length:ℤ) < l.length+1)),zero_mul,add_zero,pow_succ,
      ← mul_assoc,← sum_mul]
    ring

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

def row (s : ℕ → ℝ) (n : ℕ) : Vec := fun k => if 0 ≤ k then family s n k.toNat else 0

lemma entry (s : ℕ → ℝ) (n j : ℕ) : row s n j = family s n j := by simp [row]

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
end DebSokal.Three
