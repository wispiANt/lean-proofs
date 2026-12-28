module

public import Joined.Short.SlabClasses
public import Joined.Short.SlabScales

@[expose] public section

/-! §28.2: one of the two slabs is negligible. -/

open Finset Filter Window
open scoped Topology BigOperators

namespace WindowShort

/-- `Z_*` of (28.1) for a set of labels. -/
noncomputable def slabScore {n : ℕ} (I O : Row n) (r : ℕ) (X : Row n) : ℝ :=
  ((X ∩ I).card : ℝ) - (X ∩ O).card - ((I.card : ℝ) - O.card) / r

/-- (28.1) in terms of the family: near rank zero a row is accepted when its slab score
exceeds its offset by `ζ S`, and rejected when it falls short by `ζ S`. For bounded `S`
the cutoff is an integer close to the score, which gives the last two fields. -/
structure SlabTest (s : Sequence) (K : ℕ → ℕ) (S : ℕ → ℝ)
    (I O : (i : ℕ) → Row (s.params i).n) : Prop where
  inside : ∀ᶠ i in atTop, ∃ p : ℕ,
    I i = initialSegment (s.params i).n (Split.pure (s.params i) (K i)).m \
      initialSegment (s.params i).n p
  outside : ∀ᶠ i in atTop, ∃ p : ℕ,
    O i = initialSegment (s.params i).n p \
      initialSegment (s.params i).n (Split.pure (s.params i) (K i)).m
  size : ∃ C : ℝ, 0 < C ∧ ∀ᶠ i in atTop,
    ((I i).card : ℝ) + (O i).card ≤ C * (s.params i).r * (S i)^2
  accept : ∀ ζ : ℝ, 0 < ζ → ∀ B : ℝ, 0 < B → ∀ᶠ i in atTop, ∀ j : ℤ, |(j : ℝ)| ≤ B * S i →
    density ((Split.pure (s.params i) (K i)).rank j) (fun X => X ∉ s.family i ∧
      (j : ℝ) + ζ * S i ≤ slabScore (I i) (O i) (s.params i).r X) ≤ ζ
  reject : ∀ ζ : ℝ, 0 < ζ → ∀ B : ℝ, 0 < B → ∀ᶠ i in atTop, ∀ j : ℤ, |(j : ℝ)| ≤ B * S i →
    density ((Split.pure (s.params i) (K i)).rank j) (fun X => X ∈ s.family i ∧
      slabScore (I i) (O i) (s.params i).r X ≤ (j : ℝ) - ζ * S i) ≤ ζ
  near : ∀ M : ℝ, ∀ ζ : ℝ, 0 < ζ → ∀ B : ℝ, 0 < B → ∀ᶠ i in atTop, S i ≤ M →
    ∀ j : ℤ, |(j : ℝ)| ≤ B * S i →
    density ((Split.pure (s.params i) (K i)).rank j) (fun X => X ∉ s.family i ∧
      (j : ℝ) - 1 / (1 + 1) ≤ slabScore (I i) (O i) (s.params i).r X) ≤ ζ
  integral : ∀ M : ℝ, ∀ ζ : ℝ, 0 < ζ → ∀ᶠ i in atTop, S i ≤ M →
    ∃ k : ℤ, |(((I i).card : ℝ) - (O i).card) / (s.params i).r - k| ≤ ζ

/-- The point lower bound for one part. -/
theorem side_lower {α : Type*} [DecidableEq α] {P I : Finset α} (hI : I ⊆ P) {k : ℕ}
    {r S κ C : ℝ} (hS : 1 ≤ S) (hκ : 0 < κ) (hκ₁ : κ ≤ 1) (hC : 1 ≤ C) (hr : 100 / κ ≤ r)
    (hu₁ : κ * r * S^2 ≤ I.card) (hu₂ : (I.card : ℝ) ≤ C * r * S^2)
    (hμ : |(I.card : ℝ) * k / P.card - I.card / r| ≤ κ / 2 * S)
    (hk : 100 * (C + 1) * S^2 ≤ k) (hP₁ : 2 * (k : ℝ) ≤ P.card) (hP₂ : 2 * (I.card : ℝ) ≤ P.card)
    {x : ℕ} (hx₁ : (I.card : ℝ) / r + S ≤ x) (hx₂ : (x : ℝ) ≤ I.card / r + 10 * S) :
    Real.exp (-(132 * (11 + 2 * (C + 1)) / κ)) / (8 * (C + 1) + 2) / S * (P.powersetCard k).card ≤
      hyperCount P.card I.card k x := by
  have hS₀ : 0 < S := by linarith
  have hSS : S ≤ S^2 := by nlinarith
  have hr₀ : 0 < r := lt_of_lt_of_le (by positivity) hr
  have hr₁ : 100 ≤ κ * r := by rwa [div_le_iff₀ hκ, mul_comm] at hr
  have hr₂ : 100 ≤ r := by nlinarith
  have a₁ : κ * S^2 ≤ (I.card : ℝ) / r := by rw [le_div_iff₀ hr₀]; linarith
  have a₂ : (I.card : ℝ) / r ≤ C * S^2 := by rw [div_le_iff₀ hr₀]; linarith
  have a₃ : (I.card : ℝ) / r ≤ I.card / 100 :=
    div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by norm_num) hr₂
  have hκS : κ / 2 * S ≤ κ / 2 * S^2 := mul_le_mul_of_nonneg_left hSS (by positivity)
  have hκS' : κ / 2 * S ≤ S := by nlinarith
  obtain ⟨m₁, m₂⟩ := abs_le.mp hμ
  set μ := (I.card : ℝ) * k / P.card with hμd
  have hu₃ : 100 * S^2 ≤ I.card := by
    have := mul_le_mul_of_nonneg_right hr₁ (sq_nonneg S)
    linarith
  have hμ₁ : κ / 2 * S^2 ≤ μ := by linarith
  have hμ₂ : μ ≤ (C + 1) * S^2 := by linarith
  have hSq := sq_nonneg S
  have hCS : S^2 ≤ (C + 1) * S^2 := by nlinarith
  have h := point_lower hI (k := k) (μ := μ) (T := 11 * S) (c := 132 / (κ * S))
    (R := 2 * (C + 1) * S)
    (by exact_mod_cast (show (2 : ℝ) ≤ k by nlinarith))
    (by
      have : k + I.card ≤ P.card := by
        exact_mod_cast (show (k : ℝ) + I.card ≤ P.card by linarith)
      omega) hμd (lt_of_lt_of_le (by positivity) hμ₁) (by positivity) (by positivity)
    (by positivity)
    (by
      have : (C + 1) * S^2 ≤ (C + 1)^2 * S^2 := by
        rw [sq (C + 1), mul_assoc]
        exact le_mul_of_one_le_left (by positivity) (by linarith)
      nlinarith)
    (by linarith) (by linarith) (by linarith) (by linarith)
    (by
      calc
        6 * (11 * S) = 132 / (κ * S) * (κ / 2 * S^2) := by field_simp; ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hμ₁ (by positivity))
    (x := x) (by linarith) (by linarith)
  refine le_trans (mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _)) h
  have e₁ : 132 / (κ * S) * (11 * S + 2 * (C + 1) * S) = 132 * (11 + 2 * (C + 1)) / κ := by
    field_simp
  rw [e₁, div_div]
  refine div_le_div_of_nonneg_left (Real.exp_pos _).le (by positivity) ?_
  nlinarith

/-- Integers in an interval of length `S ≥ 1`. -/
theorem interval_count {v S : ℝ} (hv : 0 ≤ v) (hS : 1 ≤ S) :
    S / 2 ≤ ((Icc ⌈v⌉₊ ⌊v + S⌋₊).card : ℝ) := by
  have h₁ := Nat.ceil_lt_add_one hv
  have h₂ := Nat.lt_floor_add_one (v + S)
  have h₃ : ⌈v⌉₊ ≤ ⌊v + S⌋₊ := Nat.le_floor (by linarith)
  rw [Nat.card_Icc]
  have h₄ : ((⌊v + S⌋₊ + 1 - ⌈v⌉₊ : ℕ) : ℝ) = ⌊v + S⌋₊ + 1 - ⌈v⌉₊ := by
    rw [Nat.cast_sub (by omega)]; push_cast; ring
  have h₅ : (1 : ℝ) ≤ ((⌊v + S⌋₊ + 1 - ⌈v⌉₊ : ℕ) : ℝ) := by
    exact_mod_cast (show 1 ≤ ⌊v + S⌋₊ + 1 - ⌈v⌉₊ by omega)
  rcases le_total S 2 with h | h <;> linarith

end WindowShort
