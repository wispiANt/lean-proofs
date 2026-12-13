module

public import Alspach.KS34RowsD1
public import Alspach.KS34RowsD2

@[expose] public section

/-! # KS34: which Case D instances are rows (finite part of the dispatch)

`genOK n t q` (`1 ≤ t ≤ 10`) is what the general branch of V §7.2 Case D needs: `2 max S_t < n`, and
in the two `setB` cases (D1, and D3 with `t ∈ {9, 10}`) the `h = 1` side condition of Lemma 94 when the
tail has `h' = 1`. `cover_small`: every instance with `n < 96`, `1 ≤ t ≤ 10` is a certified rows
(`rowsD1`, `rowsD2`), one of V's three exceptions, or satisfies `genOK` (checked by `decide +kernel`
on a Boolean table). For `n ≥ 96` `genOK` holds by `omega` (in `KS34CaseD`). -/

namespace Alspach
namespace KS34

/-- The `n % 12` condition of `H4.lemma94` for `h = 1`. -/
abbrev L12 (n : ℕ) : Prop :=
  n % 12 = 1 ∨ n % 12 = 2 ∨ n % 12 = 5 ∨ n % 12 = 6 ∨ n % 12 = 7 ∨ n % 12 = 10 ∨ n % 12 = 11


/-- V's three exceptions, for `S = {1, …, 7}`. -/
abbrev excD (n t h : ℕ) : Prop := h = 2 ∧ (((n = 25 ∨ n = 26) ∧ t = 1) ∨ (n = 31 ∧ t = 2))


/-- The hypotheses of the general branch, `1 ≤ t ≤ 10`. -/
abbrev genOK (n t q : ℕ) : Prop :=
  (2 < t ∨ (2 * (3 * t + 16) < n ∧ (1 < q ∨ (n ≠ 6 * t + 33 ∧ n ≠ 6 * t + 34) ∨ L12 n))) ∧
  (t < 3 ∨ 6 < t ∨ 2 * (3 * t + 13) < n) ∧
  (t < 7 ∨ 8 < t ∨ 2 * (3 * t + 11) < n) ∧
  (t < 9 ∨ 10 < t ∨ (2 * (3 * t + 12) < n ∧ (0 < q ∨ (n ≠ 6 * t + 25 ∧ n ≠ 6 * t + 26) ∨ L12 n)))

/-- One table entry: an admissible `(n, t, q)` with `h = (n-1)/2 - 7 - 3t - 4q` is a row, an exception
or general. -/
def coverAt (n t q : ℕ) : Bool :=
  !(decide (15 ≤ n ∧ 1 ≤ t ∧ 3 * t + 4 * q + 2 ≤ (n - 1) / 2 - 7)) ||
    decide (genOK n t q) || decide (excD n t ((n - 1) / 2 - 7 - 3 * t - 4 * q)) ||
    decide ((n, t, q, (n - 1) / 2 - 7 - 3 * t - 4 * q) ∈ rowsD1) ||
    decide ((n, t, q, (n - 1) / 2 - 7 - 3 * t - 4 * q) ∈ rowsD2)

def coverAll : Bool :=
  (List.range 96).all fun n => (List.range 11).all fun t => (List.range 11).all fun q => coverAt n t q

theorem coverAll_true : coverAll = true := by decide +kernel

theorem cover_small {n t q h : ℕ} (hn : n < 96) (hn15 : 15 ≤ n) (ht1 : 1 ≤ t) (ht : t ≤ 10)
    (h2 : 2 ≤ h) (hs : 3 * t + 4 * q + h = (n - 1) / 2 - 7) (hx : ¬ excD n t h) :
    genOK n t q ∨ (n, t, q, h) ∈ rowsD1 ∨ (n, t, q, h) ∈ rowsD2 := by
  have hc := coverAll_true
  simp only [coverAll, List.all_eq_true, List.mem_range] at hc
  have e := hc n hn t (by omega) q (by omega)
  have hh : (n - 1) / 2 - 7 - 3 * t - 4 * q = h := by omega
  simp only [coverAt, hh, Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not,
    decide_eq_true_eq] at e
  rcases e with (((e | e) | e) | e) | e
  · exact absurd ⟨hn15, ht1, by omega⟩ e
  · exact Or.inl e
  · exact absurd e hx
  · exact Or.inr (Or.inl e)
  · exact Or.inr (Or.inr e)

end KS34
end Alspach
