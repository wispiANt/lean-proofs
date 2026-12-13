module

public import Mathlib

/-!
This file states the minimum-extra-points problem of Sarvate and Zhang, *An Open Problem in
Embedding* (2024), §6 and Table 1, DOI `10.61091/jcmcc121-05`. Their guesses count **added**
points: `m*n+1` for `m ≡ 3` and `m*n+3` for `m ≡ 1` modulo 6. The target order is `m*n+s`.
The uniform construction has an index-one large-group overlap with Horsley (2014), Theorem 2;
see the companion for the precise overlap.
-/

@[expose] public section

namespace SarvateZhang

/-- Blocks have no repeated points, but the same block may occur more than once. -/
abbrev Blocks (V : Type*) := Multiset (Finset V)

def IsTripleSystem {V : Type*} (B : Blocks V) : Prop :=
  B.filter (fun b => b.card ≠ 3) = 0

def pairMultiplicity {V : Type*} [DecidableEq V] (B : Blocks V) (x y : V) : ℕ :=
  (B.filter (fun b => x ∈ b ∧ y ∈ b)).card

/-- The first coordinate names the group; the second names a point within it. -/
def IsGDD (m n lam : ℕ) (B : Blocks (Fin m × Fin n)) : Prop :=
  IsTripleSystem B ∧
    ∀ x y : Fin m × Fin n, x ≠ y →
      pairMultiplicity B x y = if x.1 = y.1 then 0 else lam

def IsBIBD (v lam : ℕ) (B : Blocks (Fin v)) : Prop :=
  IsTripleSystem B ∧
    ∀ x y : Fin v, x ≠ y → pairMultiplicity B x y = lam

/-- An injection sends the source blocks into the target with multiplicity. -/
def Embeds {V W : Type*} (B : Blocks V) (C : Blocks W) : Prop :=
  ∃ f : V ↪ W, B.map (Finset.map f) ≤ C

def Works (m n lam s : ℕ) : Prop :=
  ∀ B : Blocks (Fin m × Fin n), IsGDD m n lam B →
    ∃ C : Blocks (Fin (m * n + s)), IsBIBD (m * n + s) lam C ∧ Embeds B C

/-- Saying that s is optimal includes both attainment and minimality. -/
def IsMinimum (m n lam s : ℕ) : Prop :=
  IsLeast {t : ℕ | Works m n lam t} s

def OpenClass (m n lam : ℕ) : Prop :=
  3 ≤ m ∧ (m % 6 = 1 ∨ m % 6 = 3) ∧ n % 6 = 5 ∧ (lam % 6 = 1 ∨ lam % 6 = 5)

def TwoPointCondition (m lam : ℕ) : Prop :=
  m % 6 = 1 ∧ m * (lam % 6) ≤ lam

def twoPointDecidable (m lam : ℕ) : Decidable (TwoPointCondition m lam) := by
  unfold TwoPointCondition
  infer_instance

theorem universal_upper_bound {m n lam : ℕ} (h : OpenClass m n lam) :
    Works m n lam ((m - 1) * n + 2) := by
  sorry

theorem minimum_lt_mn_add_one {m n lam : ℕ} (h : OpenClass m n lam) (hm : m % 6 = 3) :
    ∃ s, IsMinimum m n lam s ∧ s < m * n + 1 := by
  sorry

theorem minimum_lt_mn_add_three {m n lam : ℕ} (h : OpenClass m n lam) (hm : m % 6 = 1) :
    ∃ s, IsMinimum m n lam s ∧ s < m * n + 3 := by
  sorry

theorem index_one_three_groups {n : ℕ} (h : OpenClass 3 n 1) :
    IsMinimum 3 n 1 6 := by
  sorry

theorem index_one_groups_mod_one {m n : ℕ} (h : OpenClass m n 1) (hm : m % 6 = 1) :
    IsMinimum m n 1 (if n ≤ m then (m - 1) * n + 2 else m + 1) := by
  sorry

theorem index_one_groups_mod_three {m n : ℕ} (h : OpenClass m n 1)
    (hm : m % 6 = 3) (hm9 : 9 ≤ m) :
    IsMinimum m n 1 (if n ≤ m + 2 then (m - 1) * n + 2 else m + 7) := by
  sorry

theorem higher_index_three_groups {n lam : ℕ} (h : OpenClass 3 n lam) (hlam : 5 ≤ lam) :
    IsMinimum 3 n lam 4 := by
  sorry

attribute [local instance] twoPointDecidable

theorem five_points_per_group {m lam : ℕ} (h : OpenClass m 5 lam) :
    IsMinimum m 5 lam
      (if TwoPointCondition m lam then 2 else
        if m ≤ 2 * lam then 4 else
        if m = 3 then 6 else (m - 1) * 5 + 2) := by
  sorry

theorem minimum_eq_two_iff {m n lam : ℕ} (h : OpenClass m n lam) :
    IsMinimum m n lam 2 ↔ TwoPointCondition m lam := by
  sorry

theorem minimum_eq_four_iff {m n lam : ℕ} (h : OpenClass m n lam) :
    IsMinimum m n lam 4 ↔ ¬ TwoPointCondition m lam ∧ m ≤ 2 * lam := by
  sorry

theorem thirteen_groups_index_five {n : ℕ} (h : OpenClass 13 n 5) (hn : 11 ≤ n) :
    IsMinimum 13 n 5 8 := by
  sorry

/-- One block per cell of the addition table modulo five. -/
private def tinyBlocks : Blocks (Fin 3 × Fin 5) :=
  ↑((List.finRange 5).flatMap fun a => (List.finRange 5).map fun b =>
    ({(0, a), (1, b), (2, a + b)} : Finset (Fin 3 × Fin 5)))

theorem tiny_gdd_exists : ∃ B, IsGDD 3 5 1 B := by
  refine ⟨tinyBlocks, ?_⟩
  unfold IsGDD IsTripleSystem pairMultiplicity
  decide +kernel

#print axioms tiny_gdd_exists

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

/-- The exact-size formula for the Sarvate–Zhang open class. -/
def minimumExtra (m n lam : ℕ) : ℕ :=
  if lam = 1 then
    if m = 3 then 6
    else if m % 6 = 1 then (if n ≤ m then (m - 1) * n + 2 else m + 1)
    else (if n ≤ m + 2 then (m - 1) * n + 2 else m + 7)
  else if n = 5 then
    if TwoPointCondition m lam then 2
    else if m ≤ 2 * lam then 4
    else if m = 3 then 6
    else (m - 1) * 5 + 2
  else countingBound m n lam

/-- The exact minimum for every input in the Sarvate–Zhang open class. -/
theorem exact_minimum {m n lam : ℕ} (h : OpenClass m n lam) :
    IsMinimum m n lam (minimumExtra m n lam) := by
  sorry

end SarvateZhang
