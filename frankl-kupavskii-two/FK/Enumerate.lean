module

public import FK.FiniteDefs

@[expose] public section
open Finset
namespace FK.Finite

def row (w v i : ℕ) := (v >>> (w*i)) % 2^w

def join (w m a b : ℕ) := a % (1 <<< (w*m)) + (b <<< (w*m))

def count : ℕ → ℕ → ℕ
  | 0, k => if k = 0 then 1 else 0
  | _+1, 0 => 1
  | n+1, k+1 => count n k + count n (k+1)

theorem count_eq (n k : ℕ) : count n k = n.choose k := by
  induction n generalizing k with
  | zero => cases k <;> simp [count]
  | succ n ih => cases k <;> simp [count, Nat.choose, ih]

/-- Pick the next label or skip it, in lexicographic order. Each leaf
stores a function of the sum of the chosen weights. -/
def column (w : ℕ) (f g : ℕ → ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, k, _, b => if k = 0 then g b else 0
  | _+1, 0, _, b => g b
  | n+1, k+1, a, b =>
    join w (count n k) (column w f g n k (a+1) (b+f a))
      (column w f g n (k+1) (a+1) b)

def code (n : ℕ) (a : ℕ) :=
  (((1 <<< (6*(n-a))) - 1) / 63) <<< (6*a)

def codes (n k : ℕ) := column 128 (code n) id n k 0 0

def masks (n k t d : ℕ) :=
  column 1 (fun a => if a ≤ t then 1 else 0) (fun b => if b ≤ d then 1 else 0) n k 0 0

end FK.Finite
