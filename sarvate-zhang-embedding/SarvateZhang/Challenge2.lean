module

public import SarvateZhang.Defs

@[expose] public section

namespace SarvateZhang

-- These definitions match those in the public challenge.
/-- The per-group lower bound E(s) obtained by rounding the degree and old-pair bounds to the
    required residue modulo three. The additional two-point constraint is tested separately. -/
def countingGroupPairs (n lam s : ℕ) : ℕ :=
  let base := max (s / 2) ((lam * n * (s - (n - 1)) + 1) / 2)
  -- Round base up so the group's old-related and allocated new pairs form triples.
  base + (3 - (lam * (n.choose 2 + n * s) + base) % 3) % 3

/-- The least positive even s of admissible order passing the new-pair budget,
    including the special two-point test. The known upper bound caps the search;
    0 is returned if no candidate is found (outside the open class).
    This is L of the λ ≥ 5 counting argument: per-group pair count E(s)
    from countingGroupPairs, admissible order, and the budget m·E(s) ≤ λ·C(s,2). -/
def countingBound (m n lam : ℕ) : ℕ :=
  let upper := (m - 1) * n + 2
  ((List.range' 1 upper).find? fun s => decide (
    s % 2 = 0 ∧ ((m * n + s) % 6 = 1 ∨ (m * n + s) % 6 = 3) ∧
    m * countingGroupPairs n lam s ≤ lam * s.choose 2 ∧
    (s ≠ 2 ∨ m * (lam % 6) ≤ lam))).getD 0

end SarvateZhang
