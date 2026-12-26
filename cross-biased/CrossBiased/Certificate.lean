module

public import CrossBiased.Counting

@[expose] public section

namespace CrossBiased.Certificate

def choose (m k : ℕ) := m.factorial / (k.factorial * (m-k).factorial)
def allBelow (f : ℕ → Bool) : ℕ → Bool
  | 0 => true
  | k+1 => allBelow f k && f k

theorem checked {f : ℕ → Bool} {n i : ℕ} (h : allBelow f n = true)
    (hi : i < n) : f i = true := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [allBelow, Bool.and_eq_true] at h
    by_cases he : i = n
    · exact he.symm ▸ h.2
    · exact ih h.1 (by omega)

end CrossBiased.Certificate
