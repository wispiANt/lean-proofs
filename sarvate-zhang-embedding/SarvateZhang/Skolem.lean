module

public import Mathlib

@[expose] public section

/-!
# Explicit Skolem and hooked Skolem sequences

A Skolem family of order `n` is given by first positions `a d` (for `1 ≤ d ≤ n`): the pairs
`(a d, a d + d)` partition `[1, 2n]` when `n ≡ 0, 1 (mod 4)` (Skolem sequence) and
`[1, 2n - 1] ∪ {2n + 1}` when `n ≡ 2, 3 (mod 4)` (hooked Skolem sequence).
`skolemPos n` is explicit for every `n`: the four reflection families in `s = n / 4`
(one per residue of `n` mod 4) plus three tables (`n = 4, 5, 6`).
Exports: `skolemPos_spec`, `skolem_exists`, `hookedSkolem_exists`, `skolem_difference_triples`.
-/

namespace SarvateZhang

/-- The positions a Skolem family of order `n` must fill: `[1, 2n]` if `n ≡ 0, 1 (mod 4)`,
`[1, 2n - 1] ∪ {2n + 1}` if `n ≡ 2, 3 (mod 4)`. -/
def skolemSlot (n x : ℕ) : Prop :=
  1 ≤ x ∧ ((n % 4 = 0 ∨ n % 4 = 1) ∧ x ≤ 2 * n ∨
    (n % 4 = 2 ∨ n % 4 = 3) ∧ (x < 2 * n ∨ x = 2 * n + 1))

/-- `a` gives a (hooked, by residue) Skolem family of order `n`: the `2n` endpoints
`a d`, `a d + d` (`1 ≤ d ≤ n`) are distinct and are exactly the slots. -/
def IsSkolemFamily (n : ℕ) (a : ℕ → ℕ) : Prop :=
  (∀ d, 1 ≤ d → d ≤ n → skolemSlot n (a d) ∧ skolemSlot n (a d + d)) ∧
  (∀ d e, 1 ≤ d → d ≤ n → 1 ≤ e → e ≤ n → a d = a e → d = e) ∧
  (∀ d e, 1 ≤ d → d ≤ n → 1 ≤ e → e ≤ n → a d + d = a e + e → d = e) ∧
  (∀ d e, 1 ≤ d → d ≤ n → 1 ≤ e → e ≤ n → a d ≠ a e + e) ∧
  (∀ x, skolemSlot n x → ∃ d, 1 ≤ d ∧ d ≤ n ∧ (a d = x ∨ a d + d = x))

theorem skolemSlot_iff_of_skolem {n x : ℕ} (h : n % 4 = 0 ∨ n % 4 = 1) :
    skolemSlot n x ↔ 1 ≤ x ∧ x ≤ 2 * n := by
  unfold skolemSlot; constructor <;> intro hx <;> omega

theorem skolemSlot_iff_of_hooked {n x : ℕ} (h : n % 4 = 2 ∨ n % 4 = 3) :
    skolemSlot n x ↔ 1 ≤ x ∧ x ≤ 2 * n + 1 ∧ x ≠ 2 * n := by
  unfold skolemSlot; constructor <;> intro hx <;> omega

/-! ## The four reflection families
* `n = 4s`, s ≠ 1: `(4s + r, 8s - r)` (r < 2s); `(2s + 1, 6s)`; `(j, 4s - 1 - j)` (1 ≤ j < s);
  `(2s, 4s - 1)`; `(2s - 1 - k, 2s + 2 + k)` (k ≤ s - 3); `(s, s + 1)`.
* `n = 4s + 1`, s ≠ 1: `(4s + 2 + r, 8s + 2 - r)` (r < 2s); `(2s + 1, 6s + 2)`; `(j, 4s + 1 - j)`
  (1 ≤ j ≤ s); `(2s + 2, 4s + 1)`; `(2s - k, 2s + 3 + k)` (k ≤ s - 3); `(s + 1, s + 2)`.
* `n = 4s + 2`, s ≠ 1, hooked: `(6s + 3 - 2t, 6s + 5 + 2t)` (t ≤ s); `(6s - 2t, 6s + 2t)` (1 ≤ t ≤ s);
  `(4s + 1, 8s + 2)`; then the odd-difference part of the `4s` family on `[1, 4s - 1] ∪ {6s}`.
* `n = 4s + 3`, every s, hooked: `(6s + 5 - 2t, 6s + 7 + 2t)` (t ≤ s); `(6s + 4 - 2t, 6s + 4 + 2t)`
  (1 ≤ t ≤ s); `(2s + 1, 6s + 4)`; `(j, 4s + 3 - j)` (1 ≤ j < s); `(2s, 4s + 3)`;
  `(2s - k, 2s + 1 + k)` (1 ≤ k ≤ s); `(3s + 2, 3s + 3)`.
* Tables: 4: 11423243 · 5: 2423543115 · 6 (hooked, 0 = hook): 645461524320.
The first-position functions `pos0` through `pos3`, with their `_cases` lemmas (branches as a
disjunction) and `_spec` lemmas (the family property; surjectivity by an explicit witness per
range). -/

def pos0 (s d : ℕ) : ℕ :=
  if d % 2 = 0 then 6 * s - d / 2
  else   if d = 4 * s - 1 then 2 * s + 1
  else   if 2 * s + 1 ≤ d then (4 * s - 1 - d) / 2
  else   if d = 2 * s - 1 then 2 * s
  else   if 3 ≤ d then 2 * s - 1 - (d - 3) / 2
  else s

theorem pos0_cases (s : ℕ) (d : ℕ) :
    ((d % 2 = 0) ∧ pos0 s d = 6 * s - d / 2) ∨
    (¬(d % 2 = 0) ∧ (d = 4 * s - 1) ∧ pos0 s d = 2 * s + 1) ∨
    (¬(d % 2 = 0) ∧ ¬(d = 4 * s - 1) ∧ (2 * s + 1 ≤ d) ∧ pos0 s d = (4 * s - 1 - d) / 2) ∨
    (¬(d % 2 = 0) ∧ ¬(d = 4 * s - 1) ∧ ¬(2 * s + 1 ≤ d) ∧ (d = 2 * s - 1) ∧ pos0 s d = 2 * s) ∨
    (¬(d % 2 = 0) ∧ ¬(d = 4 * s - 1) ∧ ¬(2 * s + 1 ≤ d) ∧ ¬(d = 2 * s - 1) ∧ (3 ≤ d) ∧ pos0 s d = 2 * s - 1 - (d - 3) / 2) ∨
    (¬(d % 2 = 0) ∧ ¬(d = 4 * s - 1) ∧ ¬(2 * s + 1 ≤ d) ∧ ¬(d = 2 * s - 1) ∧ ¬(3 ≤ d) ∧ pos0 s d = s) := by
  by_cases c0 : d % 2 = 0
  · exact Or.inl ⟨c0, by unfold pos0; rw [ite_cond_eq_true _ _ (eq_true c0)]⟩
  by_cases c1 : d = 4 * s - 1
  · exact Or.inr (Or.inl ⟨c0, c1, by unfold pos0; rw [ite_cond_eq_false _ _ (eq_false c0), ite_cond_eq_true _ _ (eq_true c1)]⟩)
  by_cases c2 : 2 * s + 1 ≤ d
  · exact Or.inr (Or.inr (Or.inl ⟨c0, c1, c2, by unfold pos0; rw [ite_cond_eq_false _ _ (eq_false c0), ite_cond_eq_false _ _ (eq_false c1), ite_cond_eq_true _ _ (eq_true c2)]⟩))
  by_cases c3 : d = 2 * s - 1
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨c0, c1, c2, c3, by unfold pos0; rw [ite_cond_eq_false _ _ (eq_false c0), ite_cond_eq_false _ _ (eq_false c1), ite_cond_eq_false _ _ (eq_false c2), ite_cond_eq_true _ _ (eq_true c3)]⟩)))
  by_cases c4 : 3 ≤ d
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨c0, c1, c2, c3, c4, by unfold pos0; rw [ite_cond_eq_false _ _ (eq_false c0), ite_cond_eq_false _ _ (eq_false c1), ite_cond_eq_false _ _ (eq_false c2), ite_cond_eq_false _ _ (eq_false c3), ite_cond_eq_true _ _ (eq_true c4)]⟩))))
  exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (⟨c0, c1, c2, c3, c4, by unfold pos0; rw [ite_cond_eq_false _ _ (eq_false c0), ite_cond_eq_false _ _ (eq_false c1), ite_cond_eq_false _ _ (eq_false c2), ite_cond_eq_false _ _ (eq_false c3), ite_cond_eq_false _ _ (eq_false c4)]⟩)))))

set_option maxHeartbeats 4000000 in
theorem pos0_spec (s : ℕ) (hs : s ≠ 1) : IsSkolemFamily (4 * s) (pos0 s) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro d h1 h2
    rw [skolemSlot_iff_of_skolem (by omega : (4 * s) % 4 = 0 ∨ (4 * s) % 4 = 1), skolemSlot_iff_of_skolem (by omega : (4 * s) % 4 = 0 ∨ (4 * s) % 4 = 1)]
    have := pos0_cases s d; omega
  · intro d e h1 h2 h3 h4 h; have := pos0_cases s d; have := pos0_cases s e; omega
  · intro d e h1 h2 h3 h4 h; have := pos0_cases s d; have := pos0_cases s e; omega
  · intro d e h1 h2 h3 h4 h; have := pos0_cases s d; have := pos0_cases s e; omega
  · intro x hx
    rw [skolemSlot_iff_of_skolem (by omega : (4 * s) % 4 = 0 ∨ (4 * s) % 4 = 1)] at hx
    by_cases x0 : x = 6 * s ∨ x = 2 * s + 1
    · exact ⟨4 * s - 1, by omega, by omega, by have := pos0_cases s (4 * s - 1); omega⟩
    by_cases x1 : x = 2 * s ∨ x = 4 * s - 1
    · exact ⟨2 * s - 1, by omega, by omega, by have := pos0_cases s (2 * s - 1); omega⟩
    by_cases x2 : x = s ∨ x = s + 1
    · exact ⟨1, by omega, by omega, by have := pos0_cases s (1); omega⟩
    by_cases x3 : 4 * s ≤ x ∧ x < 6 * s
    · exact ⟨2 * (6 * s - x), by omega, by omega, by have := pos0_cases s (2 * (6 * s - x)); omega⟩
    by_cases x4 : 6 * s < x
    · exact ⟨2 * (x - 6 * s), by omega, by omega, by have := pos0_cases s (2 * (x - 6 * s)); omega⟩
    by_cases x5 : x < s
    · exact ⟨4 * s - 1 - 2 * x, by omega, by omega, by have := pos0_cases s (4 * s - 1 - 2 * x); omega⟩
    by_cases x6 : 3 * s ≤ x
    · exact ⟨2 * x + 1 - 4 * s, by omega, by omega, by have := pos0_cases s (2 * x + 1 - 4 * s); omega⟩
    by_cases x7 : x < 2 * s
    · exact ⟨4 * s + 1 - 2 * x, by omega, by omega, by have := pos0_cases s (4 * s + 1 - 2 * x); omega⟩
    exact ⟨2 * x - (4 * s + 1), by omega, by omega, by have := pos0_cases s (2 * x - (4 * s + 1)); omega⟩

def pos1 (s d : ℕ) : ℕ :=
  if d % 2 = 0 then 6 * s + 2 - d / 2
  else   if d = 4 * s + 1 then 2 * s + 1
  else   if 2 * s + 1 ≤ d then (4 * s + 1 - d) / 2
  else   if d = 2 * s - 1 then 2 * s + 2
  else   if 3 ≤ d then 2 * s - (d - 3) / 2
  else s + 1

theorem pos1_cases (s : ℕ) (d : ℕ) :
    ((d % 2 = 0) ∧ pos1 s d = 6 * s + 2 - d / 2) ∨
    (¬(d % 2 = 0) ∧ (d = 4 * s + 1) ∧ pos1 s d = 2 * s + 1) ∨
    (¬(d % 2 = 0) ∧ ¬(d = 4 * s + 1) ∧ (2 * s + 1 ≤ d) ∧ pos1 s d = (4 * s + 1 - d) / 2) ∨
    (¬(d % 2 = 0) ∧ ¬(d = 4 * s + 1) ∧ ¬(2 * s + 1 ≤ d) ∧ (d = 2 * s - 1) ∧ pos1 s d = 2 * s + 2) ∨
    (¬(d % 2 = 0) ∧ ¬(d = 4 * s + 1) ∧ ¬(2 * s + 1 ≤ d) ∧ ¬(d = 2 * s - 1) ∧ (3 ≤ d) ∧ pos1 s d = 2 * s - (d - 3) / 2) ∨
    (¬(d % 2 = 0) ∧ ¬(d = 4 * s + 1) ∧ ¬(2 * s + 1 ≤ d) ∧ ¬(d = 2 * s - 1) ∧ ¬(3 ≤ d) ∧ pos1 s d = s + 1) := by
  by_cases c0 : d % 2 = 0
  · exact Or.inl ⟨c0, by unfold pos1; rw [ite_cond_eq_true _ _ (eq_true c0)]⟩
  by_cases c1 : d = 4 * s + 1
  · exact Or.inr (Or.inl ⟨c0, c1, by unfold pos1; rw [ite_cond_eq_false _ _ (eq_false c0), ite_cond_eq_true _ _ (eq_true c1)]⟩)
  by_cases c2 : 2 * s + 1 ≤ d
  · exact Or.inr (Or.inr (Or.inl ⟨c0, c1, c2, by unfold pos1; rw [ite_cond_eq_false _ _ (eq_false c0), ite_cond_eq_false _ _ (eq_false c1), ite_cond_eq_true _ _ (eq_true c2)]⟩))
  by_cases c3 : d = 2 * s - 1
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨c0, c1, c2, c3, by unfold pos1; rw [ite_cond_eq_false _ _ (eq_false c0), ite_cond_eq_false _ _ (eq_false c1), ite_cond_eq_false _ _ (eq_false c2), ite_cond_eq_true _ _ (eq_true c3)]⟩)))
  by_cases c4 : 3 ≤ d
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨c0, c1, c2, c3, c4, by unfold pos1; rw [ite_cond_eq_false _ _ (eq_false c0), ite_cond_eq_false _ _ (eq_false c1), ite_cond_eq_false _ _ (eq_false c2), ite_cond_eq_false _ _ (eq_false c3), ite_cond_eq_true _ _ (eq_true c4)]⟩))))
  exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (⟨c0, c1, c2, c3, c4, by unfold pos1; rw [ite_cond_eq_false _ _ (eq_false c0), ite_cond_eq_false _ _ (eq_false c1), ite_cond_eq_false _ _ (eq_false c2), ite_cond_eq_false _ _ (eq_false c3), ite_cond_eq_false _ _ (eq_false c4)]⟩)))))

set_option maxHeartbeats 4000000 in
theorem pos1_spec (s : ℕ) (hs : s ≠ 1) : IsSkolemFamily (4 * s + 1) (pos1 s) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro d h1 h2
    rw [skolemSlot_iff_of_skolem (by omega : (4 * s + 1) % 4 = 0 ∨ (4 * s + 1) % 4 = 1), skolemSlot_iff_of_skolem (by omega : (4 * s + 1) % 4 = 0 ∨ (4 * s + 1) % 4 = 1)]
    have := pos1_cases s d; omega
  · intro d e h1 h2 h3 h4 h; have := pos1_cases s d; have := pos1_cases s e; omega
  · intro d e h1 h2 h3 h4 h; have := pos1_cases s d; have := pos1_cases s e; omega
  · intro d e h1 h2 h3 h4 h; have := pos1_cases s d; have := pos1_cases s e; omega
  · intro x hx
    rw [skolemSlot_iff_of_skolem (by omega : (4 * s + 1) % 4 = 0 ∨ (4 * s + 1) % 4 = 1)] at hx
    by_cases x0 : x = 6 * s + 2 ∨ x = 2 * s + 1
    · exact ⟨4 * s + 1, by omega, by omega, by have := pos1_cases s (4 * s + 1); omega⟩
    by_cases x1 : x = 2 * s + 2 ∨ x = 4 * s + 1
    · exact ⟨2 * s - 1, by omega, by omega, by have := pos1_cases s (2 * s - 1); omega⟩
    by_cases x2 : x = s + 1 ∨ x = s + 2
    · exact ⟨1, by omega, by omega, by have := pos1_cases s (1); omega⟩
    by_cases x3 : 4 * s + 2 ≤ x ∧ x < 6 * s + 2
    · exact ⟨2 * (6 * s + 2 - x), by omega, by omega, by have := pos1_cases s (2 * (6 * s + 2 - x)); omega⟩
    by_cases x4 : 6 * s + 2 < x
    · exact ⟨2 * (x - (6 * s + 2)), by omega, by omega, by have := pos1_cases s (2 * (x - (6 * s + 2))); omega⟩
    by_cases x5 : x ≤ s
    · exact ⟨4 * s + 1 - 2 * x, by omega, by omega, by have := pos1_cases s (4 * s + 1 - 2 * x); omega⟩
    by_cases x6 : 3 * s + 1 ≤ x
    · exact ⟨2 * x - (4 * s + 1), by omega, by omega, by have := pos1_cases s (2 * x - (4 * s + 1)); omega⟩
    by_cases x7 : x ≤ 2 * s
    · exact ⟨4 * s + 3 - 2 * x, by omega, by omega, by have := pos1_cases s (4 * s + 3 - 2 * x); omega⟩
    exact ⟨2 * x - (4 * s + 3), by omega, by omega, by have := pos1_cases s (2 * x - (4 * s + 3)); omega⟩

def pos2 (s d : ℕ) : ℕ :=
  if d % 4 = 2 then 6 * s + 4 - d / 2
  else   if d % 4 = 0 then 6 * s - d / 2
  else   if d = 4 * s + 1 then 4 * s + 1
  else   if d = 4 * s - 1 then 2 * s + 1
  else   if 2 * s + 1 ≤ d then (4 * s - 1 - d) / 2
  else   if d = 2 * s - 1 then 2 * s
  else   if 3 ≤ d then 2 * s - 1 - (d - 3) / 2
  else s

theorem pos2_cases (s : ℕ) (d : ℕ) :
    ((d % 4 = 2) ∧ pos2 s d = 6 * s + 4 - d / 2) ∨
    (¬(d % 4 = 2) ∧ (d % 4 = 0) ∧ pos2 s d = 6 * s - d / 2) ∨
    (¬(d % 4 = 2) ∧ ¬(d % 4 = 0) ∧ (d = 4 * s + 1) ∧ pos2 s d = 4 * s + 1) ∨
    (¬(d % 4 = 2) ∧ ¬(d % 4 = 0) ∧ ¬(d = 4 * s + 1) ∧ (d = 4 * s - 1) ∧ pos2 s d = 2 * s + 1) ∨
    (¬(d % 4 = 2) ∧ ¬(d % 4 = 0) ∧ ¬(d = 4 * s + 1) ∧ ¬(d = 4 * s - 1) ∧ (2 * s + 1 ≤ d) ∧ pos2 s d = (4 * s - 1 - d) / 2) ∨
    (¬(d % 4 = 2) ∧ ¬(d % 4 = 0) ∧ ¬(d = 4 * s + 1) ∧ ¬(d = 4 * s - 1) ∧ ¬(2 * s + 1 ≤ d) ∧ (d = 2 * s - 1) ∧ pos2 s d = 2 * s) ∨
    (¬(d % 4 = 2) ∧ ¬(d % 4 = 0) ∧ ¬(d = 4 * s + 1) ∧ ¬(d = 4 * s - 1) ∧ ¬(2 * s + 1 ≤ d) ∧ ¬(d = 2 * s - 1) ∧ (3 ≤ d) ∧ pos2 s d = 2 * s - 1 - (d - 3) / 2) ∨
    (¬(d % 4 = 2) ∧ ¬(d % 4 = 0) ∧ ¬(d = 4 * s + 1) ∧ ¬(d = 4 * s - 1) ∧ ¬(2 * s + 1 ≤ d) ∧ ¬(d = 2 * s - 1) ∧ ¬(3 ≤ d) ∧ pos2 s d = s) := by
  by_cases c0 : d % 4 = 2
  · exact Or.inl ⟨c0, by unfold pos2; rw [ite_cond_eq_true _ _ (eq_true c0)]⟩
  by_cases c1 : d % 4 = 0
  · exact Or.inr (Or.inl ⟨c0, c1, by unfold pos2; rw [ite_cond_eq_false _ _ (eq_false c0), ite_cond_eq_true _ _ (eq_true c1)]⟩)
  by_cases c2 : d = 4 * s + 1
  · exact Or.inr (Or.inr (Or.inl ⟨c0, c1, c2, by unfold pos2; rw [ite_cond_eq_false _ _ (eq_false c0), ite_cond_eq_false _ _ (eq_false c1), ite_cond_eq_true _ _ (eq_true c2)]⟩))
  by_cases c3 : d = 4 * s - 1
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨c0, c1, c2, c3, by unfold pos2; rw [ite_cond_eq_false _ _ (eq_false c0), ite_cond_eq_false _ _ (eq_false c1), ite_cond_eq_false _ _ (eq_false c2), ite_cond_eq_true _ _ (eq_true c3)]⟩)))
  by_cases c4 : 2 * s + 1 ≤ d
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨c0, c1, c2, c3, c4, by unfold pos2; rw [ite_cond_eq_false _ _ (eq_false c0), ite_cond_eq_false _ _ (eq_false c1), ite_cond_eq_false _ _ (eq_false c2), ite_cond_eq_false _ _ (eq_false c3), ite_cond_eq_true _ _ (eq_true c4)]⟩))))
  by_cases c5 : d = 2 * s - 1
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨c0, c1, c2, c3, c4, c5, by unfold pos2; rw [ite_cond_eq_false _ _ (eq_false c0), ite_cond_eq_false _ _ (eq_false c1), ite_cond_eq_false _ _ (eq_false c2), ite_cond_eq_false _ _ (eq_false c3), ite_cond_eq_false _ _ (eq_false c4), ite_cond_eq_true _ _ (eq_true c5)]⟩)))))
  by_cases c6 : 3 ≤ d
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨c0, c1, c2, c3, c4, c5, c6, by unfold pos2; rw [ite_cond_eq_false _ _ (eq_false c0), ite_cond_eq_false _ _ (eq_false c1), ite_cond_eq_false _ _ (eq_false c2), ite_cond_eq_false _ _ (eq_false c3), ite_cond_eq_false _ _ (eq_false c4), ite_cond_eq_false _ _ (eq_false c5), ite_cond_eq_true _ _ (eq_true c6)]⟩))))))
  exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (⟨c0, c1, c2, c3, c4, c5, c6, by unfold pos2; rw [ite_cond_eq_false _ _ (eq_false c0), ite_cond_eq_false _ _ (eq_false c1), ite_cond_eq_false _ _ (eq_false c2), ite_cond_eq_false _ _ (eq_false c3), ite_cond_eq_false _ _ (eq_false c4), ite_cond_eq_false _ _ (eq_false c5), ite_cond_eq_false _ _ (eq_false c6)]⟩)))))))

set_option maxHeartbeats 4000000 in
theorem pos2_spec (s : ℕ) (hs : s ≠ 1) : IsSkolemFamily (4 * s + 2) (pos2 s) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro d h1 h2
    rw [skolemSlot_iff_of_hooked (by omega : (4 * s + 2) % 4 = 2 ∨ (4 * s + 2) % 4 = 3), skolemSlot_iff_of_hooked (by omega : (4 * s + 2) % 4 = 2 ∨ (4 * s + 2) % 4 = 3)]
    have := pos2_cases s d; omega
  · intro d e h1 h2 h3 h4 h; have := pos2_cases s d; have := pos2_cases s e; omega
  · intro d e h1 h2 h3 h4 h; have := pos2_cases s d; have := pos2_cases s e; omega
  · intro d e h1 h2 h3 h4 h; have := pos2_cases s d; have := pos2_cases s e; omega
  · intro x hx
    rw [skolemSlot_iff_of_hooked (by omega : (4 * s + 2) % 4 = 2 ∨ (4 * s + 2) % 4 = 3)] at hx
    by_cases x0 : x = 4 * s + 1 ∨ x = 8 * s + 2
    · exact ⟨4 * s + 1, by omega, by omega, by have := pos2_cases s (4 * s + 1); omega⟩
    by_cases x1 : 4 * s + 3 ≤ x ∧ x % 2 = 1 ∧ x ≤ 6 * s + 3
    · exact ⟨2 * (6 * s + 4 - x), by omega, by omega, by have := pos2_cases s (2 * (6 * s + 4 - x)); omega⟩
    by_cases x2 : 6 * s + 5 ≤ x ∧ x % 2 = 1
    · exact ⟨2 * (x - (6 * s + 4)), by omega, by omega, by have := pos2_cases s (2 * (x - (6 * s + 4))); omega⟩
    by_cases x3 : 4 * s ≤ x ∧ x % 2 = 0 ∧ x < 6 * s
    · exact ⟨2 * (6 * s - x), by omega, by omega, by have := pos2_cases s (2 * (6 * s - x)); omega⟩
    by_cases x4 : 6 * s < x ∧ x % 2 = 0
    · exact ⟨2 * (x - 6 * s), by omega, by omega, by have := pos2_cases s (2 * (x - 6 * s)); omega⟩
    by_cases x5 : x = 6 * s ∨ x = 2 * s + 1
    · exact ⟨4 * s - 1, by omega, by omega, by have := pos2_cases s (4 * s - 1); omega⟩
    by_cases x6 : x = 2 * s ∨ x = 4 * s - 1
    · exact ⟨2 * s - 1, by omega, by omega, by have := pos2_cases s (2 * s - 1); omega⟩
    by_cases x7 : x = s ∨ x = s + 1
    · exact ⟨1, by omega, by omega, by have := pos2_cases s (1); omega⟩
    by_cases x8 : 4 * s ≤ x ∧ x < 6 * s
    · exact ⟨2 * (6 * s - x), by omega, by omega, by have := pos2_cases s (2 * (6 * s - x)); omega⟩
    by_cases x9 : 6 * s < x
    · exact ⟨2 * (x - 6 * s), by omega, by omega, by have := pos2_cases s (2 * (x - 6 * s)); omega⟩
    by_cases x10 : x < s
    · exact ⟨4 * s - 1 - 2 * x, by omega, by omega, by have := pos2_cases s (4 * s - 1 - 2 * x); omega⟩
    by_cases x11 : 3 * s ≤ x
    · exact ⟨2 * x + 1 - 4 * s, by omega, by omega, by have := pos2_cases s (2 * x + 1 - 4 * s); omega⟩
    by_cases x12 : x < 2 * s
    · exact ⟨4 * s + 1 - 2 * x, by omega, by omega, by have := pos2_cases s (4 * s + 1 - 2 * x); omega⟩
    exact ⟨2 * x - (4 * s + 1), by omega, by omega, by have := pos2_cases s (2 * x - (4 * s + 1)); omega⟩

def pos3 (s d : ℕ) : ℕ :=
  if d % 4 = 2 then 6 * s + 6 - d / 2
  else   if d % 4 = 0 then 6 * s + 4 - d / 2
  else   if d = 4 * s + 3 then 2 * s + 1
  else   if 2 * s + 5 ≤ d then (4 * s + 3 - d) / 2
  else   if d = 2 * s + 3 then 2 * s
  else   if 3 ≤ d then 2 * s - (d - 1) / 2
  else 3 * s + 2

theorem pos3_cases (s : ℕ) (d : ℕ) :
    ((d % 4 = 2) ∧ pos3 s d = 6 * s + 6 - d / 2) ∨
    (¬(d % 4 = 2) ∧ (d % 4 = 0) ∧ pos3 s d = 6 * s + 4 - d / 2) ∨
    (¬(d % 4 = 2) ∧ ¬(d % 4 = 0) ∧ (d = 4 * s + 3) ∧ pos3 s d = 2 * s + 1) ∨
    (¬(d % 4 = 2) ∧ ¬(d % 4 = 0) ∧ ¬(d = 4 * s + 3) ∧ (2 * s + 5 ≤ d) ∧ pos3 s d = (4 * s + 3 - d) / 2) ∨
    (¬(d % 4 = 2) ∧ ¬(d % 4 = 0) ∧ ¬(d = 4 * s + 3) ∧ ¬(2 * s + 5 ≤ d) ∧ (d = 2 * s + 3) ∧ pos3 s d = 2 * s) ∨
    (¬(d % 4 = 2) ∧ ¬(d % 4 = 0) ∧ ¬(d = 4 * s + 3) ∧ ¬(2 * s + 5 ≤ d) ∧ ¬(d = 2 * s + 3) ∧ (3 ≤ d) ∧ pos3 s d = 2 * s - (d - 1) / 2) ∨
    (¬(d % 4 = 2) ∧ ¬(d % 4 = 0) ∧ ¬(d = 4 * s + 3) ∧ ¬(2 * s + 5 ≤ d) ∧ ¬(d = 2 * s + 3) ∧ ¬(3 ≤ d) ∧ pos3 s d = 3 * s + 2) := by
  by_cases c0 : d % 4 = 2
  · exact Or.inl ⟨c0, by unfold pos3; rw [ite_cond_eq_true _ _ (eq_true c0)]⟩
  by_cases c1 : d % 4 = 0
  · exact Or.inr (Or.inl ⟨c0, c1, by unfold pos3; rw [ite_cond_eq_false _ _ (eq_false c0), ite_cond_eq_true _ _ (eq_true c1)]⟩)
  by_cases c2 : d = 4 * s + 3
  · exact Or.inr (Or.inr (Or.inl ⟨c0, c1, c2, by unfold pos3; rw [ite_cond_eq_false _ _ (eq_false c0), ite_cond_eq_false _ _ (eq_false c1), ite_cond_eq_true _ _ (eq_true c2)]⟩))
  by_cases c3 : 2 * s + 5 ≤ d
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨c0, c1, c2, c3, by unfold pos3; rw [ite_cond_eq_false _ _ (eq_false c0), ite_cond_eq_false _ _ (eq_false c1), ite_cond_eq_false _ _ (eq_false c2), ite_cond_eq_true _ _ (eq_true c3)]⟩)))
  by_cases c4 : d = 2 * s + 3
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨c0, c1, c2, c3, c4, by unfold pos3; rw [ite_cond_eq_false _ _ (eq_false c0), ite_cond_eq_false _ _ (eq_false c1), ite_cond_eq_false _ _ (eq_false c2), ite_cond_eq_false _ _ (eq_false c3), ite_cond_eq_true _ _ (eq_true c4)]⟩))))
  by_cases c5 : 3 ≤ d
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨c0, c1, c2, c3, c4, c5, by unfold pos3; rw [ite_cond_eq_false _ _ (eq_false c0), ite_cond_eq_false _ _ (eq_false c1), ite_cond_eq_false _ _ (eq_false c2), ite_cond_eq_false _ _ (eq_false c3), ite_cond_eq_false _ _ (eq_false c4), ite_cond_eq_true _ _ (eq_true c5)]⟩)))))
  exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (⟨c0, c1, c2, c3, c4, c5, by unfold pos3; rw [ite_cond_eq_false _ _ (eq_false c0), ite_cond_eq_false _ _ (eq_false c1), ite_cond_eq_false _ _ (eq_false c2), ite_cond_eq_false _ _ (eq_false c3), ite_cond_eq_false _ _ (eq_false c4), ite_cond_eq_false _ _ (eq_false c5)]⟩))))))

set_option maxHeartbeats 4000000 in
theorem pos3_spec (s : ℕ)  : IsSkolemFamily (4 * s + 3) (pos3 s) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro d h1 h2
    rw [skolemSlot_iff_of_hooked (by omega : (4 * s + 3) % 4 = 2 ∨ (4 * s + 3) % 4 = 3), skolemSlot_iff_of_hooked (by omega : (4 * s + 3) % 4 = 2 ∨ (4 * s + 3) % 4 = 3)]
    have := pos3_cases s d; omega
  · intro d e h1 h2 h3 h4 h; have := pos3_cases s d; have := pos3_cases s e; omega
  · intro d e h1 h2 h3 h4 h; have := pos3_cases s d; have := pos3_cases s e; omega
  · intro d e h1 h2 h3 h4 h; have := pos3_cases s d; have := pos3_cases s e; omega
  · intro x hx
    rw [skolemSlot_iff_of_hooked (by omega : (4 * s + 3) % 4 = 2 ∨ (4 * s + 3) % 4 = 3)] at hx
    by_cases x0 : x = 2 * s + 1 ∨ x = 6 * s + 4
    · exact ⟨4 * s + 3, by omega, by omega, by have := pos3_cases s (4 * s + 3); omega⟩
    by_cases x1 : x = 3 * s + 2 ∨ x = 3 * s + 3
    · exact ⟨1, by omega, by omega, by have := pos3_cases s (1); omega⟩
    by_cases x2 : x = 2 * s ∨ x = 4 * s + 3
    · exact ⟨2 * s + 3, by omega, by omega, by have := pos3_cases s (2 * s + 3); omega⟩
    by_cases x3 : 4 * s + 5 ≤ x ∧ x % 2 = 1 ∧ x ≤ 6 * s + 5
    · exact ⟨2 * (6 * s + 6 - x), by omega, by omega, by have := pos3_cases s (2 * (6 * s + 6 - x)); omega⟩
    by_cases x4 : 6 * s + 7 ≤ x ∧ x % 2 = 1
    · exact ⟨2 * (x - (6 * s + 6)), by omega, by omega, by have := pos3_cases s (2 * (x - (6 * s + 6))); omega⟩
    by_cases x5 : 4 * s + 4 ≤ x ∧ x % 2 = 0 ∧ x < 6 * s + 4
    · exact ⟨2 * (6 * s + 4 - x), by omega, by omega, by have := pos3_cases s (2 * (6 * s + 4 - x)); omega⟩
    by_cases x6 : 6 * s + 4 < x ∧ x % 2 = 0
    · exact ⟨2 * (x - (6 * s + 4)), by omega, by omega, by have := pos3_cases s (2 * (x - (6 * s + 4))); omega⟩
    by_cases x7 : x < s
    · exact ⟨4 * s + 3 - 2 * x, by omega, by omega, by have := pos3_cases s (4 * s + 3 - 2 * x); omega⟩
    by_cases x8 : 3 * s + 4 ≤ x
    · exact ⟨2 * x - (4 * s + 3), by omega, by omega, by have := pos3_cases s (2 * x - (4 * s + 3)); omega⟩
    by_cases x9 : x < 2 * s
    · exact ⟨4 * s + 1 - 2 * x, by omega, by omega, by have := pos3_cases s (4 * s + 1 - 2 * x); omega⟩
    exact ⟨2 * x - (4 * s + 1), by omega, by omega, by have := pos3_cases s (2 * x - (4 * s + 1)); omega⟩

def tbl4 (d : ℕ) : ℕ :=
  if d = 1 then 1
  else   if d = 2 then 4
  else   if d = 3 then 5
  else 3

theorem tbl4_cases  (d : ℕ) :
    ((d = 1) ∧ tbl4 d = 1) ∨
    (¬(d = 1) ∧ (d = 2) ∧ tbl4 d = 4) ∨
    (¬(d = 1) ∧ ¬(d = 2) ∧ (d = 3) ∧ tbl4 d = 5) ∨
    (¬(d = 1) ∧ ¬(d = 2) ∧ ¬(d = 3) ∧ tbl4 d = 3) := by
  by_cases c0 : d = 1
  · exact Or.inl ⟨c0, by unfold tbl4; rw [ite_cond_eq_true _ _ (eq_true c0)]⟩
  by_cases c1 : d = 2
  · exact Or.inr (Or.inl ⟨c0, c1, by unfold tbl4; rw [ite_cond_eq_false _ _ (eq_false c0), ite_cond_eq_true _ _ (eq_true c1)]⟩)
  by_cases c2 : d = 3
  · exact Or.inr (Or.inr (Or.inl ⟨c0, c1, c2, by unfold tbl4; rw [ite_cond_eq_false _ _ (eq_false c0), ite_cond_eq_false _ _ (eq_false c1), ite_cond_eq_true _ _ (eq_true c2)]⟩))
  exact Or.inr (Or.inr (Or.inr (⟨c0, c1, c2, by unfold tbl4; rw [ite_cond_eq_false _ _ (eq_false c0), ite_cond_eq_false _ _ (eq_false c1), ite_cond_eq_false _ _ (eq_false c2)]⟩)))

set_option maxHeartbeats 4000000 in
theorem tbl4_spec   : IsSkolemFamily (4) (tbl4) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro d h1 h2
    rw [skolemSlot_iff_of_skolem (by omega : (4) % 4 = 0 ∨ (4) % 4 = 1), skolemSlot_iff_of_skolem (by omega : (4) % 4 = 0 ∨ (4) % 4 = 1)]
    have := tbl4_cases d; omega
  · intro d e h1 h2 h3 h4 h; have := tbl4_cases d; have := tbl4_cases e; omega
  · intro d e h1 h2 h3 h4 h; have := tbl4_cases d; have := tbl4_cases e; omega
  · intro d e h1 h2 h3 h4 h; have := tbl4_cases d; have := tbl4_cases e; omega
  · intro x hx
    rw [skolemSlot_iff_of_skolem (by omega : (4) % 4 = 0 ∨ (4) % 4 = 1)] at hx
    by_cases x0 : x = 1 ∨ x = 2
    · exact ⟨1, by omega, by omega, by have := tbl4_cases (1); omega⟩
    by_cases x1 : x = 4 ∨ x = 6
    · exact ⟨2, by omega, by omega, by have := tbl4_cases (2); omega⟩
    by_cases x2 : x = 5 ∨ x = 8
    · exact ⟨3, by omega, by omega, by have := tbl4_cases (3); omega⟩
    exact ⟨4, by omega, by omega, by have := tbl4_cases (4); omega⟩

def tbl5 (d : ℕ) : ℕ :=
  if d = 1 then 8
  else   if d = 2 then 1
  else   if d = 3 then 4
  else   if d = 4 then 2
  else 5

theorem tbl5_cases  (d : ℕ) :
    ((d = 1) ∧ tbl5 d = 8) ∨
    (¬(d = 1) ∧ (d = 2) ∧ tbl5 d = 1) ∨
    (¬(d = 1) ∧ ¬(d = 2) ∧ (d = 3) ∧ tbl5 d = 4) ∨
    (¬(d = 1) ∧ ¬(d = 2) ∧ ¬(d = 3) ∧ (d = 4) ∧ tbl5 d = 2) ∨
    (¬(d = 1) ∧ ¬(d = 2) ∧ ¬(d = 3) ∧ ¬(d = 4) ∧ tbl5 d = 5) := by
  by_cases c0 : d = 1
  · exact Or.inl ⟨c0, by unfold tbl5; rw [ite_cond_eq_true _ _ (eq_true c0)]⟩
  by_cases c1 : d = 2
  · exact Or.inr (Or.inl ⟨c0, c1, by unfold tbl5; rw [ite_cond_eq_false _ _ (eq_false c0), ite_cond_eq_true _ _ (eq_true c1)]⟩)
  by_cases c2 : d = 3
  · exact Or.inr (Or.inr (Or.inl ⟨c0, c1, c2, by unfold tbl5; rw [ite_cond_eq_false _ _ (eq_false c0), ite_cond_eq_false _ _ (eq_false c1), ite_cond_eq_true _ _ (eq_true c2)]⟩))
  by_cases c3 : d = 4
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨c0, c1, c2, c3, by unfold tbl5; rw [ite_cond_eq_false _ _ (eq_false c0), ite_cond_eq_false _ _ (eq_false c1), ite_cond_eq_false _ _ (eq_false c2), ite_cond_eq_true _ _ (eq_true c3)]⟩)))
  exact Or.inr (Or.inr (Or.inr (Or.inr (⟨c0, c1, c2, c3, by unfold tbl5; rw [ite_cond_eq_false _ _ (eq_false c0), ite_cond_eq_false _ _ (eq_false c1), ite_cond_eq_false _ _ (eq_false c2), ite_cond_eq_false _ _ (eq_false c3)]⟩))))

set_option maxHeartbeats 4000000 in
theorem tbl5_spec   : IsSkolemFamily (5) (tbl5) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro d h1 h2
    rw [skolemSlot_iff_of_skolem (by omega : (5) % 4 = 0 ∨ (5) % 4 = 1), skolemSlot_iff_of_skolem (by omega : (5) % 4 = 0 ∨ (5) % 4 = 1)]
    have := tbl5_cases d; omega
  · intro d e h1 h2 h3 h4 h; have := tbl5_cases d; have := tbl5_cases e; omega
  · intro d e h1 h2 h3 h4 h; have := tbl5_cases d; have := tbl5_cases e; omega
  · intro d e h1 h2 h3 h4 h; have := tbl5_cases d; have := tbl5_cases e; omega
  · intro x hx
    rw [skolemSlot_iff_of_skolem (by omega : (5) % 4 = 0 ∨ (5) % 4 = 1)] at hx
    by_cases x0 : x = 8 ∨ x = 9
    · exact ⟨1, by omega, by omega, by have := tbl5_cases (1); omega⟩
    by_cases x1 : x = 1 ∨ x = 3
    · exact ⟨2, by omega, by omega, by have := tbl5_cases (2); omega⟩
    by_cases x2 : x = 4 ∨ x = 7
    · exact ⟨3, by omega, by omega, by have := tbl5_cases (3); omega⟩
    by_cases x3 : x = 2 ∨ x = 6
    · exact ⟨4, by omega, by omega, by have := tbl5_cases (4); omega⟩
    exact ⟨5, by omega, by omega, by have := tbl5_cases (5); omega⟩

def tbl6 (d : ℕ) : ℕ :=
  if d = 1 then 4
  else   if d = 2 then 9
  else   if d = 3 then 10
  else   if d = 4 then 2
  else   if d = 5 then 3
  else 1

theorem tbl6_cases  (d : ℕ) :
    ((d = 1) ∧ tbl6 d = 4) ∨
    (¬(d = 1) ∧ (d = 2) ∧ tbl6 d = 9) ∨
    (¬(d = 1) ∧ ¬(d = 2) ∧ (d = 3) ∧ tbl6 d = 10) ∨
    (¬(d = 1) ∧ ¬(d = 2) ∧ ¬(d = 3) ∧ (d = 4) ∧ tbl6 d = 2) ∨
    (¬(d = 1) ∧ ¬(d = 2) ∧ ¬(d = 3) ∧ ¬(d = 4) ∧ (d = 5) ∧ tbl6 d = 3) ∨
    (¬(d = 1) ∧ ¬(d = 2) ∧ ¬(d = 3) ∧ ¬(d = 4) ∧ ¬(d = 5) ∧ tbl6 d = 1) := by
  by_cases c0 : d = 1
  · exact Or.inl ⟨c0, by unfold tbl6; rw [ite_cond_eq_true _ _ (eq_true c0)]⟩
  by_cases c1 : d = 2
  · exact Or.inr (Or.inl ⟨c0, c1, by unfold tbl6; rw [ite_cond_eq_false _ _ (eq_false c0), ite_cond_eq_true _ _ (eq_true c1)]⟩)
  by_cases c2 : d = 3
  · exact Or.inr (Or.inr (Or.inl ⟨c0, c1, c2, by unfold tbl6; rw [ite_cond_eq_false _ _ (eq_false c0), ite_cond_eq_false _ _ (eq_false c1), ite_cond_eq_true _ _ (eq_true c2)]⟩))
  by_cases c3 : d = 4
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨c0, c1, c2, c3, by unfold tbl6; rw [ite_cond_eq_false _ _ (eq_false c0), ite_cond_eq_false _ _ (eq_false c1), ite_cond_eq_false _ _ (eq_false c2), ite_cond_eq_true _ _ (eq_true c3)]⟩)))
  by_cases c4 : d = 5
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨c0, c1, c2, c3, c4, by unfold tbl6; rw [ite_cond_eq_false _ _ (eq_false c0), ite_cond_eq_false _ _ (eq_false c1), ite_cond_eq_false _ _ (eq_false c2), ite_cond_eq_false _ _ (eq_false c3), ite_cond_eq_true _ _ (eq_true c4)]⟩))))
  exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (⟨c0, c1, c2, c3, c4, by unfold tbl6; rw [ite_cond_eq_false _ _ (eq_false c0), ite_cond_eq_false _ _ (eq_false c1), ite_cond_eq_false _ _ (eq_false c2), ite_cond_eq_false _ _ (eq_false c3), ite_cond_eq_false _ _ (eq_false c4)]⟩)))))

set_option maxHeartbeats 4000000 in
theorem tbl6_spec   : IsSkolemFamily (6) (tbl6) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro d h1 h2
    rw [skolemSlot_iff_of_hooked (by omega : (6) % 4 = 2 ∨ (6) % 4 = 3), skolemSlot_iff_of_hooked (by omega : (6) % 4 = 2 ∨ (6) % 4 = 3)]
    have := tbl6_cases d; omega
  · intro d e h1 h2 h3 h4 h; have := tbl6_cases d; have := tbl6_cases e; omega
  · intro d e h1 h2 h3 h4 h; have := tbl6_cases d; have := tbl6_cases e; omega
  · intro d e h1 h2 h3 h4 h; have := tbl6_cases d; have := tbl6_cases e; omega
  · intro x hx
    rw [skolemSlot_iff_of_hooked (by omega : (6) % 4 = 2 ∨ (6) % 4 = 3)] at hx
    by_cases x0 : x = 4 ∨ x = 5
    · exact ⟨1, by omega, by omega, by have := tbl6_cases (1); omega⟩
    by_cases x1 : x = 9 ∨ x = 11
    · exact ⟨2, by omega, by omega, by have := tbl6_cases (2); omega⟩
    by_cases x2 : x = 10 ∨ x = 13
    · exact ⟨3, by omega, by omega, by have := tbl6_cases (3); omega⟩
    by_cases x3 : x = 2 ∨ x = 6
    · exact ⟨4, by omega, by omega, by have := tbl6_cases (4); omega⟩
    by_cases x4 : x = 3 ∨ x = 8
    · exact ⟨5, by omega, by omega, by have := tbl6_cases (5); omega⟩
    exact ⟨6, by omega, by omega, by have := tbl6_cases (6); omega⟩

/-! ## Every order -/

/-- Explicit (hooked) Skolem family of order `n`, by residue of `n` mod 4. -/
def skolemPos (n d : ℕ) : ℕ :=
  if n = 4 then tbl4 d else if n = 5 then tbl5 d else if n = 6 then tbl6 d
  else if n % 4 = 0 then pos0 (n / 4) d
  else if n % 4 = 1 then pos1 (n / 4) d
  else if n % 4 = 2 then pos2 (n / 4) d
  else pos3 (n / 4) d

theorem skolemPos_spec (n : ℕ) : IsSkolemFamily n (skolemPos n) := by
  by_cases h4 : n = 4
  · subst h4
    have e : skolemPos 4 = tbl4 := by funext d; simp [skolemPos]
    rw [e]; exact tbl4_spec
  by_cases h5 : n = 5
  · subst h5
    have e : skolemPos 5 = tbl5 := by funext d; simp [skolemPos]
    rw [e]; exact tbl5_spec
  by_cases h6 : n = 6
  · subst h6
    have e : skolemPos 6 = tbl6 := by funext d; simp [skolemPos]
    rw [e]; exact tbl6_spec
  by_cases c0 : n % 4 = 0
  · have e : skolemPos n = pos0 (n / 4) := by funext d; simp [skolemPos, h4, h5, h6, c0]
    have h := pos0_spec (n / 4) (by omega)
    rw [show 4 * (n / 4) = n by omega] at h
    rw [e]; exact h
  by_cases c1 : n % 4 = 1
  · have e : skolemPos n = pos1 (n / 4) := by funext d; simp [skolemPos, h4, h5, h6, c1]
    have h := pos1_spec (n / 4) (by omega)
    rw [show 4 * (n / 4) + 1 = n by omega] at h
    rw [e]; exact h
  by_cases c2 : n % 4 = 2
  · have e : skolemPos n = pos2 (n / 4) := by funext d; simp [skolemPos, h4, h5, h6, c2]
    have h := pos2_spec (n / 4) (by omega)
    rw [show 4 * (n / 4) + 2 = n by omega] at h
    rw [e]; exact h
  have c3 : n % 4 = 3 := by omega
  have e : skolemPos n = pos3 (n / 4) := by funext d; simp [skolemPos, h4, h5, h6, c3]
  have h := pos3_spec (n / 4)
  rw [show 4 * (n / 4) + 3 = n by omega] at h
  rw [e]; exact h

/-- Skolem sequences, `n ≡ 0, 1 (mod 4)`: the pairs `(a d, a d + d)` partition `[1, 2n]`. -/
theorem skolem_exists (n : ℕ) (hn : n % 4 = 0 ∨ n % 4 = 1) :
    ∃ a : ℕ → ℕ,
      (∀ d, 1 ≤ d → d ≤ n → 1 ≤ a d ∧ a d + d ≤ 2 * n) ∧
      (∀ d e, 1 ≤ d → d ≤ n → 1 ≤ e → e ≤ n → a d = a e → d = e) ∧
      (∀ d e, 1 ≤ d → d ≤ n → 1 ≤ e → e ≤ n → a d + d = a e + e → d = e) ∧
      (∀ d e, 1 ≤ d → d ≤ n → 1 ≤ e → e ≤ n → a d ≠ a e + e) ∧
      (∀ x, 1 ≤ x → x ≤ 2 * n → ∃ d, 1 ≤ d ∧ d ≤ n ∧ (a d = x ∨ a d + d = x)) := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := skolemPos_spec n
  refine ⟨skolemPos n, ?_, h2, h3, h4, ?_⟩
  · intro d hd1 hd2
    have := h1 d hd1 hd2
    rw [skolemSlot_iff_of_skolem hn, skolemSlot_iff_of_skolem hn] at this
    omega
  · intro x hx1 hx2
    exact h5 x ((skolemSlot_iff_of_skolem hn).2 ⟨hx1, hx2⟩)

/-- Hooked Skolem sequences, `n ≡ 2, 3 (mod 4)`: the pairs partition `[1, 2n - 1] ∪ {2n + 1}`. -/
theorem hookedSkolem_exists (n : ℕ) (hn : n % 4 = 2 ∨ n % 4 = 3) :
    ∃ a : ℕ → ℕ,
      (∀ d, 1 ≤ d → d ≤ n →
        1 ≤ a d ∧ a d + d ≤ 2 * n + 1 ∧ a d ≠ 2 * n ∧ a d + d ≠ 2 * n) ∧
      (∀ d e, 1 ≤ d → d ≤ n → 1 ≤ e → e ≤ n → a d = a e → d = e) ∧
      (∀ d e, 1 ≤ d → d ≤ n → 1 ≤ e → e ≤ n → a d + d = a e + e → d = e) ∧
      (∀ d e, 1 ≤ d → d ≤ n → 1 ≤ e → e ≤ n → a d ≠ a e + e) ∧
      (∀ x, 1 ≤ x → x ≤ 2 * n + 1 → x ≠ 2 * n →
        ∃ d, 1 ≤ d ∧ d ≤ n ∧ (a d = x ∨ a d + d = x)) := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := skolemPos_spec n
  refine ⟨skolemPos n, ?_, h2, h3, h4, ?_⟩
  · intro d hd1 hd2
    have := h1 d hd1 hd2
    rw [skolemSlot_iff_of_hooked hn, skolemSlot_iff_of_hooked hn] at this
    omega
  · intro x hx1 hx2 hx3
    exact h5 x ((skolemSlot_iff_of_hooked hn).2 ⟨hx1, hx2, hx3⟩)

/-- The three entries of the `d`-th Skolem difference triple `(d, r + a d, r + a d + d)`
(`i = 0, 1, 2`). -/
def skolemTri (r : ℕ) (a : ℕ → ℕ) (d i : ℕ) : ℕ :=
  if i = 0 then d else if i = 1 then r + a d else r + a d + d

theorem skolemTri_zero (r : ℕ) (a : ℕ → ℕ) (d : ℕ) : skolemTri r a d 0 = d := by
  simp [skolemTri]

theorem skolemTri_one (r : ℕ) (a : ℕ → ℕ) (d : ℕ) : skolemTri r a d 1 = r + a d := by
  simp [skolemTri]

theorem skolemTri_two (r : ℕ) (a : ℕ → ℕ) (d : ℕ) : skolemTri r a d 2 = r + a d + d := by
  simp [skolemTri]

/-- Skolem difference triples: for every `r` there are `r`
triples `(d, r + a d, r + a d + d)`, `1 ≤ d ≤ r`, whose `3r` entries are distinct and lie in
`[1, 3r + 1]`; the triple with first entry `d` has differences `d`, `r + a d`, `r + a d + d`. -/
theorem skolem_difference_triples (r : ℕ) :
    ∃ a : ℕ → ℕ,
      (∀ d, 1 ≤ d → d ≤ r → 1 ≤ a d ∧ a d + d ≤ 2 * r + 1) ∧
      (∀ d i, 1 ≤ d → d ≤ r → i < 3 → 1 ≤ skolemTri r a d i ∧ skolemTri r a d i ≤ 3 * r + 1) ∧
      (∀ d e i j, 1 ≤ d → d ≤ r → 1 ≤ e → e ≤ r → i < 3 → j < 3 →
        skolemTri r a d i = skolemTri r a e j → d = e ∧ i = j) := by
  obtain ⟨h1, h2, h3, h4, -⟩ := skolemPos_spec r
  have hr : ∀ d, 1 ≤ d → d ≤ r → 1 ≤ skolemPos r d ∧ skolemPos r d + d ≤ 2 * r + 1 := by
    intro d hd1 hd2
    have := h1 d hd1 hd2
    unfold skolemSlot at this
    omega
  refine ⟨skolemPos r, hr, ?_, ?_⟩
  · intro d i hd1 hd2 hi
    have := hr d hd1 hd2
    unfold skolemTri
    split_ifs <;> omega
  · intro d e i j hd1 hd2 he1 he2 hi hj h
    have hd := hr d hd1 hd2
    have he := hr e he1 he2
    have i3 : i = 0 ∨ i = 1 ∨ i = 2 := by omega
    have j3 : j = 0 ∨ j = 1 ∨ j = 2 := by omega
    rcases i3 with rfl | rfl | rfl <;> rcases j3 with rfl | rfl | rfl <;>
      simp only [skolemTri_zero, skolemTri_one, skolemTri_two] at h <;>
      first
        | exact ⟨by omega, rfl⟩
        | (exfalso; omega)
        | exact ⟨h2 d e hd1 hd2 he1 he2 (by omega), rfl⟩
        | exact ⟨h3 d e hd1 hd2 he1 he2 (by omega), rfl⟩
        | exact absurd (by omega : skolemPos r d = skolemPos r e + e) (h4 d e hd1 hd2 he1 he2)
        | exact absurd (by omega : skolemPos r e = skolemPos r d + d) (h4 e d he1 he2 hd1 hd2)

end SarvateZhang

#print axioms SarvateZhang.skolemPos_spec
#print axioms SarvateZhang.skolem_exists
#print axioms SarvateZhang.hookedSkolem_exists
#print axioms SarvateZhang.skolem_difference_triples
