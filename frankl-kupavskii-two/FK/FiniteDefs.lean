module
public import FK.Basic
@[expose] public section
namespace FK.Finite

def packed (P : ℕ → ℕ) (i : ℕ) := (P (i / 256) >>> (i % 256 * 128)) % (2^128)

def pref (P : ℕ → ℕ) (i t : ℕ) := (packed P i >>> (6*t)) % 64

structure Context (n k : ℕ) (P : ℕ → ℕ) (x : ℕ) (mask : ℕ → ℕ → ℕ) (F : Finset ℕ) : Prop where
  valid : ∀ i ∈ F, i < n.choose k
  init : x ∈ F
  small : ∀ i < n.choose k, ∀ t < n, pref P i t ≤ k
  conflict : ∀ i ∈ F, ∀ j ∈ F, ∀ l ∈ F, ∃ t < n,
    t+1 < pref P i t + pref P j t + pref P l t
  down : ∀ i ∈ F, ∀ j < n.choose k, (∀ t < n, pref P i t ≤ pref P j t) → j ∈ F
  masks : ∀ i < n.choose k, ∀ t < n, ∀ d ≤ k, (mask t d).testBit i → pref P i t ≤ d

end FK.Finite
