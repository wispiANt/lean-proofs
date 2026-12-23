module

public import AbelianSquares.Defs
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FinCases
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Linarith

@[expose] public section

/-! Binary words as walks: a height function with steps 0 or 1 gives a word whose arithmetic
progressions of points are abelian squares. -/

namespace AbelianSquares

/-- A height function with steps 0 or 1. -/
def Walk (T : ℕ → ℤ) : Prop := ∀ t, T (t + 1) = T t ∨ T (t + 1) = T t + 1

/-- The binary word of length `n` read off a height function from position `i` on. -/
def walkWord (T : ℕ → ℤ) (i n : ℕ) : List (Fin 2) :=
  (List.range' i n).map fun t => if T (t + 1) = T t then 0 else 1

/-- `(p, v)` is realised in `[0, n]`: three points of the graph of `T` in arithmetic progression. -/
def Realised (T : ℕ → ℤ) (n p : ℕ) (v : ℤ) : Prop :=
  ∃ i, i + 2 * p ≤ n ∧ T (i + p) = T i + v ∧ T (i + 2 * p) = T i + 2 * v

lemma walkWord_length (T : ℕ → ℤ) (i n : ℕ) : (walkWord T i n).length = n := by simp [walkWord]

lemma walkWord_append (T : ℕ → ℤ) (i m n : ℕ) :
    walkWord T i m ++ walkWord T (i + m) n = walkWord T i (m + n) := by
  rw [walkWord, walkWord, walkWord, ← List.map_append]
  congr 1
  simp

lemma count_walkWord {T : ℕ → ℤ} (hT : Walk T) (i n : ℕ) :
    ((walkWord T i n).count 1 : ℤ) = T (i + n) - T i ∧
    ((walkWord T i n).count 0 : ℤ) = n - (T (i + n) - T i) := by
  induction n with
  | zero => simp [walkWord]
  | succ n ih =>
    have e : walkWord T i (n + 1) = walkWord T i n ++ walkWord T (i + n) 1 :=
      (walkWord_append T i n 1).symm
    have e1 : walkWord T (i + n) 1 = [if T (i + n + 1) = T (i + n) then 0 else 1] := rfl
    rw [e, e1, List.count_append, List.count_append]
    push_cast
    rw [ih.1, ih.2, ← add_assoc i n 1]
    rcases hT (i + n) with h | h
    · rw [ite_eq_left h, h]; constructor <;> simp <;> ring
    · rw [ite_eq_right (by omega), h]; constructor <;> simp <;> ring

/-- A family of realised pairs with `p > 0` bounds the number of nonequivalent abelian squares. -/
lemma card_le_SQ {T : ℕ → ℤ} (hT : Walk T) {n : ℕ} (G : Finset (ℕ × ℤ))
    (hG : ∀ g ∈ G, 0 < g.1 ∧ Realised T n g.1 g.2) : G.card ≤ SQ n 2 := by
  have hl := walkWord_length T 0 n
  have hle := le_SQ (walkWord T 0 n)
  rw [hl] at hle
  refine le_trans ?_ hle
  rw [← Set.ncard_coe_finset]
  let Φ : ℕ × ℤ → (Fin 2 → ℕ) := fun g => ![(g.1 - g.2).toNat, g.2.toNat]
  have key : ∀ g ∈ G, IsSquareVector (walkWord T 0 n) (Φ g) ∧ 0 ≤ g.2 ∧ g.2 ≤ g.1 := by
    rintro ⟨p, v⟩ hg
    obtain ⟨hp, i, hi, h1, h2⟩ := hG _ hg
    simp only at hp hi h1 h2
    have c1 := count_walkWord hT i p
    have c2 := count_walkWord hT (i + p) p
    have e2 : i + p + p = i + 2 * p := by ring
    rw [e2, h1, h2] at c2
    rw [h1] at c1
    refine ⟨⟨walkWord T i p, walkWord T (i + p) p, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
    · exact List.ne_nil_of_length_pos (by rw [walkWord_length]; exact hp)
    · exact List.ne_nil_of_length_pos (by rw [walkWord_length]; exact hp)
    · refine ⟨walkWord T 0 i, walkWord T (i + 2 * p) (n - (i + 2 * p)), ?_⟩
      rw [walkWord_append]
      have a1 := walkWord_append T 0 i (p + p)
      have a2 := walkWord_append T 0 (i + (p + p)) (n - (i + 2 * p))
      rw [Nat.zero_add] at a1 a2
      rw [a1, show i + 2 * p = i + (p + p) by ring] at *
      rw [a2]; congr 1; omega
    · funext a; fin_cases a <;> simp [parikh, Φ] <;> omega
    · funext a; fin_cases a <;> simp [parikh, Φ] <;> omega
    · show 0 ≤ v; omega
    · show v ≤ p; omega
  refine Set.ncard_le_ncard_of_injOn Φ (fun g hg => (key g hg).1) ?_ (squareVectors_finite _)
  rintro ⟨p, v⟩ hg ⟨p', v'⟩ hg' e
  have k := (key _ hg).2
  have k' := (key _ hg').2
  have e0 := congrFun e 0
  have e1 := congrFun e 1
  simp only [Φ, Matrix.cons_val_zero, Matrix.cons_val_one] at e0 e1 k k'
  ext <;> simp only <;> omega

end AbelianSquares
