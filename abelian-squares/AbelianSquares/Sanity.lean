module

public import AbelianSquares.Defs
public import Mathlib.Data.Fintype.List

@[expose] public section

/-! Exact values for small words, by kernel evaluation. -/

namespace AbelianSquares
variable {σ : ℕ}

/-- All Parikh vectors of halves, as a list. -/
def squareList (w : List (Fin σ)) : List (Fin σ → ℕ) :=
  (List.range w.length).flatMap fun i => (List.range w.length).filterMap fun p =>
    let u := (w.drop i).take (p + 1)
    let v := (w.drop (i + (p + 1))).take (p + 1)
    if v.length = p + 1 ∧ ∀ a, v.count a = u.count a then some (parikh u) else none

lemma mem_squareList (w : List (Fin σ)) (P : Fin σ → ℕ) :
    P ∈ squareList w ↔ IsSquareVector w P := by
  simp only [squareList, List.mem_flatMap, List.mem_filterMap, List.mem_range,
    Option.ite_none_right_eq_some, Option.some.injEq]
  constructor
  · rintro ⟨i, hi, p, hp, ⟨hl, hc⟩, rfl⟩
    refine ⟨(w.drop i).take (p + 1), (w.drop (i + (p + 1))).take (p + 1), ?_, ?_, ?_, rfl, ?_⟩
    · apply List.ne_nil_of_length_pos
      simp only [List.length_take, List.length_drop] at hl ⊢; omega
    · exact List.ne_nil_of_length_pos (by omega)
    · refine ⟨w.take i, w.drop (i + (p + 1) + (p + 1)), ?_⟩
      have a1 := List.take_append_drop i w
      have a2 := List.take_append_drop (p + 1) (w.drop i)
      have a3 := List.take_append_drop (p + 1) (w.drop (i + (p + 1)))
      rw [List.drop_drop] at a2 a3
      rw [List.append_assoc, List.append_assoc, a3, a2, a1]
    · funext a; exact hc a
  · rintro ⟨u, v, hu, hv, ⟨s, t, rfl⟩, h1, h2⟩
    have hc : ∀ a, v.count a = u.count a := fun a => congrFun (h2.trans h1.symm) a
    have hlen : v.length = u.length := (List.perm_iff_count.2 hc).length_eq
    have hu0 := List.length_pos_of_ne_nil hu
    have e1 : ((s ++ (u ++ v) ++ t).drop s.length).take u.length = u := by simp
    have e2 : ((s ++ (u ++ v) ++ t).drop (s.length + u.length)).take u.length = v := by
      rw [← List.drop_drop]; simp [← hlen]
    refine ⟨s.length, by simp; omega, u.length - 1, by simp; omega, ?_⟩
    rw [Nat.sub_add_cancel hu0, e1, e2]
    exact ⟨⟨hlen, hc⟩, h1⟩

/-- Computable count. -/
def cnt (w : List (Fin σ)) : ℕ := (squareList w).dedup.length

lemma numSquares_eq (w : List (Fin σ)) : numSquares w = cnt w := by
  have : {P | IsSquareVector w P} = ((squareList w).toFinset : Set (Fin σ → ℕ)) := by
    ext P; simp [mem_squareList]
  rw [numSquares, this, Set.ncard_coe_finset, List.card_toFinset, cnt]

/-- All words of length `n`. -/
def words (σ : ℕ) : ℕ → List (List (Fin σ))
  | 0 => [[]]
  | n + 1 => (List.finRange σ).flatMap fun a => (words σ n).map (a :: ·)

lemma mem_words (w : List (Fin σ)) : w ∈ words σ w.length := by
  induction w with
  | nil => simp [words]
  | cons a w ih => simp [words, ih]

/-- A computed maximum is the value of `SQ`. -/
lemma SQ_eq {n k : ℕ} (w : List (Fin σ)) (hw : w.length = n) (h1 : cnt w = k)
    (h2 : ∀ w ∈ words σ n, cnt w ≤ k) : SQ n σ = k := by
  apply le_antisymm
  · refine csSup_le' ?_
    rintro _ ⟨w', rfl, rfl⟩
    rw [numSquares_eq]; exact h2 _ (mem_words w')
  · rw [← h1, ← numSquares_eq, ← hw]; exact le_SQ w

/-- Example 1.2 of arXiv:1604.02238: the Fibonacci word 0100101001001 contains 5 nonequivalent
abelian squares. -/
theorem fibonacci_example' :
    numSquares ([0, 1, 0, 0, 1, 0, 1, 0, 0, 1, 0, 0, 1] : List (Fin 2)) = 5 := by
  rw [numSquares_eq]; decide +kernel

theorem SQ_two_values' : SQ 0 2 = 0 ∧ SQ 1 2 = 0 ∧ SQ 2 2 = 1 ∧ SQ 3 2 = 1 ∧ SQ 4 2 = 2 ∧
    SQ 5 2 = 3 ∧ SQ 6 2 = 4 ∧ SQ 7 2 = 4 ∧ SQ 8 2 = 6 :=
  ⟨SQ_eq [] rfl (by decide +kernel) (by decide +kernel),
   SQ_eq [0] rfl (by decide +kernel) (by decide +kernel),
   SQ_eq [0, 0] rfl (by decide +kernel) (by decide +kernel),
   SQ_eq [0, 0, 0] rfl (by decide +kernel) (by decide +kernel),
   SQ_eq [0, 0, 0, 0] rfl (by decide +kernel) (by decide +kernel),
   SQ_eq [0, 0, 1, 1, 0] rfl (by decide +kernel) (by decide +kernel),
   SQ_eq [0, 0, 1, 1, 0, 0] rfl (by decide +kernel) (by decide +kernel),
   SQ_eq [0, 0, 0, 0, 1, 1, 0] rfl (by decide +kernel) (by decide +kernel),
   SQ_eq [0, 0, 1, 1, 0, 0, 1, 1] rfl (by decide +kernel) (by decide +kernel)⟩

theorem SQ_three_values' : SQ 4 3 = 2 ∧ SQ 5 3 = 3 :=
  ⟨SQ_eq [0, 0, 0, 0] rfl (by decide +kernel) (by decide +kernel),
   SQ_eq [0, 0, 1, 1, 0] rfl (by decide +kernel) (by decide +kernel)⟩

end AbelianSquares
