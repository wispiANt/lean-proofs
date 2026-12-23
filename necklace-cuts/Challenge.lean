module

public import Mathlib.Algebra.Group.Even
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Data.List.Count
public import Mathlib.Data.Finset.Interval
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Order.Lattice.Nat

@[expose] public section

/-! Definitions from N. Alon, Z. Grabarz, J. Grytczuk, M. Więcławska, *Fair splitting of necklaces
with valued beads*, arXiv 2612.09956, Sections 4.1 and 4.3, and the statements that
answer the second half of their Question 4.11 (p. 15).

Part `A` is `true`. The colour type of the counterexamples is `ℕ`. -/

namespace NecklaceCuts

variable {α : Type*} [DecidableEq α]

/-- A necklace is an open word of coloured beads in which each colour occurs an even number of
times. Its colours are the elements of `N.toFinset`. -/
def IsNecklace (N : List α) : Prop := ∀ c, Even (N.count c)

/-- A bisection of a word with `n` beads is a row `r : Fin n → Bool`: bead `i` lies in part `A` if
`r i = true` and in part `B` if `r i = false`. `cuts r` is the number of changes of letters. -/
def cuts {n : ℕ} (r : Fin n → Bool) : ℕ :=
  (Finset.univ.filter fun i : Fin n => ∃ h : i.val + 1 < n, r i ≠ r ⟨i.val + 1, h⟩).card

/-- Both parts contain equally many beads of every colour. -/
def IsFair (N : List α) (r : Fin N.length → Bool) : Prop :=
  ∀ c, (Finset.univ.filter fun i => N.get i = c ∧ r i = true).card =
    (Finset.univ.filter fun i => N.get i = c ∧ r i = false).card

/-- Row `t` of the flipping sequence of `A = {a 0, …, a (m-1)}` and `B = {b 0, …, b (m-1)}`:
its part `A` is `{b 0, …, b (t-1), a t, …, a (m-1)}`. -/
def flipRow {n m : ℕ} (a b : Fin m → Fin n) (t : ℕ) (x : Fin n) : Bool :=
  decide ((∃ i, x = b i ∧ i.val < t) ∨ (∃ i, x = a i ∧ t ≤ i.val))

/-- `a` and `b` enumerate the two parts of a bisection, without repetition, and all rows
`0, …, m` of the flipping sequence they define are fair. Row `t + 1` arises from row `t` by
exchanging the beads `a t` and `b t`. -/
structure IsFairFlipping (N : List α) {m : ℕ} (a b : Fin m → Fin N.length) : Prop where
  bij : Function.Bijective (Sum.elim a b)
  fair : ∀ t ≤ m, IsFair N (flipRow a b t)

/-- `N` has a flipping sequence of fair bisections, each with at most `r` cuts. -/
def HasFlipping (N : List α) (r : ℕ) : Prop :=
  ∃ (m : ℕ) (a b : Fin m → Fin N.length),
    IsFairFlipping N a b ∧ ∀ t ≤ m, cuts (flipRow a b t) ≤ r

/-- `cut(N)`: the least `r` such that `N` has a flipping sequence of fair bisections with at most
`r` cuts each. -/
noncomputable def cut (N : List α) : ℕ := sInf {r | HasFlipping N r}

/-- `numColours d = (9 ^ (d + 1) - 1) / 4`, by recursion. -/
def numColours : ℕ → ℕ
  | 0 => 2
  | d + 1 => 9 * numColours d + 2

/-- The words `N_d` with colours `o, o + 1, …`. `N_0 = a⁶b²a²`, and `N_{d+1}` arises from a fresh
copy of `a⁶b²a²` by inserting three copies of `N_d`, in new colours, after beads 1, 5 and 6. -/
def family : ℕ → ℕ → List ℕ
  | 0, o => [o, o, o, o, o, o, o + 1, o + 1, o, o]
  | d + 1, o =>
    let C : ℕ → List ℕ := fun i => family d (o + 2 + i * numColours d)
    [o] ++ (C 0 ++ (C 1 ++ C 2)) ++ [o, o, o, o] ++ (C 3 ++ (C 4 ++ C 5)) ++ [o] ++
      (C 6 ++ (C 7 ++ C 8)) ++ [o + 1, o + 1, o, o]

/-- The rows `0, …, m` defined by two enumerations are exactly the sequences in which each step
exchanges one bead of part `A` with one bead of part `B`, and every bead changes sides in exactly
one step. -/
theorem flipping_iff {n m : ℕ} (r : ℕ → Fin n → Bool) :
    (∃ a b : Fin m → Fin n, Function.Bijective (Sum.elim a b) ∧ ∀ t ≤ m, r t = flipRow a b t) ↔
      (∀ t < m, ∃ x y, r t x = true ∧ r t y = false ∧ r (t + 1) x = false ∧ r (t + 1) y = true ∧
        ∀ z, z ≠ x → z ≠ y → r (t + 1) z = r t z) ∧
      ∀ x, ∃! t, t < m ∧ r t x ≠ r (t + 1) x := by
  sorry

/-- The last row is the complement of the first. -/
theorem flipping_last {n m : ℕ} {a b : Fin m → Fin n} (h : Function.Bijective (Sum.elim a b))
    (x : Fin n) : flipRow a b m x = !flipRow a b 0 x := by
  sorry

/-- `cut N` is well defined: some flipping sequence of fair bisections exists, the value `cut N`
is attained, and no smaller bound works. -/
theorem cut_isLeast.{u} {α : Type u} [DecidableEq α] {N : List α} (h : IsNecklace N) :
    HasFlipping N (cut N) ∧ ∀ r, HasFlipping N r → cut N ≤ r := by
  sorry

/-- The explicit family: `N_d` has `k_d = (9 ^ (d + 1) - 1) / 4` colours and
`cut(N_d) ≥ k_d + d + 2`. -/
theorem family_bound (d : ℕ) : IsNecklace (family d 0) ∧
    (family d 0).toFinset.card = (9 ^ (d + 1) - 1) / 4 ∧
    (9 ^ (d + 1) - 1) / 4 + d + 2 ≤ cut (family d 0) := by
  sorry

/-- For every `C` some necklace with exactly `k` colours has `cut(N) > k + C`. -/
theorem overhead_unbounded (C : ℕ) : ∃ (k : ℕ) (N : List ℕ),
    IsNecklace N ∧ N.toFinset.card = k ∧ k + C < cut N := by
  sorry

/-- **Second half of Question 4.11: no.** There is no constant `C` with `cut(N) ≤ k + C` for every
necklace `N` with `k` colours. -/
theorem no_absolute_constant :
    ¬ ∃ C : ℕ, ∀ N : List ℕ, IsNecklace N → cut N ≤ N.toFinset.card + C := by
  sorry

end NecklaceCuts
