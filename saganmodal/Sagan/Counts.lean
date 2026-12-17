module
public import Sagan.Base
@[expose] public section
namespace Sagan
open Finset
abbrev Test := List ℕ → ℚ
def point (n : ℤ) (f : Test) := if n = 0 then f [] else 0
def P : List ℕ → ℤ → Test → ℚ
  | [], n, f => point n f
  | h :: c, n, f => ∑ i ∈ range h, P c (n-i-1) (fun x => f ((i+1)::x))
def K : List ℕ → ℤ → Test → ℚ
  | [], n, f => point n f
  | h :: c, n, f => point n f + ∑ i ∈ range h, K c (n-i-1) (fun x => f ((i+1)::x))
def one : Test := fun _ => 1
def a (c : List ℕ) (n : ℤ) := P c n one
def b (c : List ℕ) (n : ℤ) := K c n one

theorem pmono (c : List ℕ) (n : ℤ) (f g : Test)
    (e : ∀ x : List ℕ, x.length = c.length → (x.sum : ℤ) = n → f x ≤ g x) :
    P c n f ≤ P c n g := by
  induction c generalizing n f g with
  | nil =>
    simp only [P, point]
    split
    · exact e [] rfl (by simp_all)
    · exact le_rfl
  | cons h c ih =>
    simp only [P]
    refine sum_le_sum fun i _ => ih _ _ _ fun x hx hs => e _ (by simp [hx]) ?_
    simp only [List.sum_cons, Nat.cast_add, Nat.cast_one]
    omega

theorem pscale (c : List ℕ) (n : ℤ) (r : ℚ) : P c n (fun _ => r) = r * a c n := by
  unfold a one
  induction c generalizing n with
  | nil => simp [P, point, mul_ite]
  | cons h c ih =>
    simp only [P, ih]
    induction h with
    | zero => simp
    | succ h hh => rw [sum_range_succ, sum_range_succ, hh, mul_add]

def UnitTest (f : Test) := ∀ x, 0 ≤ f x ∧ f x ≤ 1

theorem pb (c : List ℕ) (n : ℤ) {f : Test} (hf : UnitTest f) :
    0 ≤ P c n f ∧ P c n f ≤ a c n := by
  constructor
  · simpa [pscale] using pmono c n (fun _ => 0) f (fun x _ _ => (hf x).1)
  · exact pmono c n f one fun x _ _ => (hf x).2

theorem an (c : List ℕ) (n : ℤ) : 0 ≤ a c n :=
  (pb c n (f := one) (fun _ => ⟨zero_le_one, le_rfl⟩)).1

theorem psnoc (c : List ℕ) (h : ℕ) (n : ℤ) (f : Test) :
    P (c ++ [h]) n f = ∑ i ∈ range h, P c (n-i-1) (fun x => f (x ++ [i+1])) := by
  induction c generalizing n f with
  | nil => simp [P, point]
  | cons k c ih =>
    simp only [List.cons_append, P, ih]
    rw [sum_comm]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    rw [show n - (j : ℤ) - 1 - i - 1 = n - i - 1 - j - 1 by omega]

theorem ksnoc (c : List ℕ) (h : ℕ) (n : ℤ) (f : Test) :
    K (c ++ [h]) n f = K c n f + P (c ++ [h]) n f := by
  induction c generalizing n f with
  | nil => simp [K, P]
  | cons k c ih => simp [K, P, ih, sum_add_distrib, add_assoc]

theorem asnoc (c : List ℕ) (h : ℕ) : a (c ++ [h]) = win h (a c) := by
  funext n
  exact psnoc c h n one
end Sagan
