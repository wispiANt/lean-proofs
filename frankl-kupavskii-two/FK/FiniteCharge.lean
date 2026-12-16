module
public import FK.FiniteConflict
@[expose] public section
namespace FK.Finite
open Finset

def bit (i : ℕ) := 2^i

structure Summary where
  good : Bool
  used : ℕ
  cost : ℕ

inductive Charges
  | pair (code : ℕ)
  | join (a b : Charges)
  | nil

def combine (a b : Summary) : Summary :=
  ⟨a.good && b.good && ((a.used &&& b.used) == 0), a.used ||| b.used, a.cost + b.cost⟩

def report (P : ℕ → ℕ) (yes : ℕ) : Charges → Summary
  | .pair code =>
    let i := code % 32768
    let j := code / 32768 % 32768
    let l := code / 1073741824
    ⟨clash P i j l && (l == i || l == j || (yes &&& bit l != 0)), bit i ||| bit j, 1⟩
  | .join a b => combine (report P yes a) (report P yes b)
  | .nil => ⟨true, 0, 0⟩

def lost (F : Finset ℕ) (D used : ℕ) :=
  {i ∈ range (2^D) | used.testBit i ∧ i ∉ F}

def Certified (F : Finset ℕ) (D : ℕ) (s : Summary) : Prop :=
  s.good → s.cost ≤ (lost F D s.used).card

theorem combined {F : Finset ℕ} {D : ℕ} {a b : Summary}
    (ha : Certified F D a) (hb : Certified F D b) : Certified F D (combine a b) := by
  simp only [Certified, combine, Bool.and_eq_true, beq_iff_eq]
  rintro ⟨⟨h₁,h₂⟩, hz⟩
  refine le_trans (Nat.add_le_add (ha h₁) (hb h₂)) ?_
  have dis : Disjoint (lost F D a.used) (lost F D b.used) := by
    rw [disjoint_left]
    intro i hi hj
    have := congrArg (fun x : ℕ => x.testBit i) hz
    simp [lost] at hi hj
    simp [Nat.testBit_and, hi, hj] at this
  rw [← card_union_of_disjoint dis]
  apply card_le_card
  intro i hi
  simp [lost, Nat.testBit_or] at hi ⊢
  tauto

theorem test_bit_of_nonzero {a i : ℕ} (h : a &&& bit i ≠ 0) : a.testBit i := by
  by_contra hn
  apply h
  apply Nat.eq_of_testBit_eq
  intro j
  by_cases hij : i = j
  · subst j; simp [Nat.testBit_and, hn]
  · simp [Nat.testBit_and, bit, hij]

variable {n k : ℕ} {P : ℕ → ℕ} {x : ℕ} {mask : ℕ → ℕ → ℕ} {F : Finset ℕ}
    {yes : ℕ}

def Present (F : Finset ℕ) (yes : ℕ) := ∀ i, yes.testBit i → i ∈ F

theorem report_sound (h : Context n k P x mask F) (hn : n ≤ 20) (hk : k ≤ 6)
    (hy : Present F yes) (c : Charges) : Certified F 15 (report P yes c) := by
  induction c with
  | nil => simp [Certified, report]
  | join a b ha hb => exact combined ha hb
  | pair code =>
    let i := code % 32768
    let j := code / 32768 % 32768
    let l := code / 1073741824
    change (clash P i j l && (l == i || l == j || (yes &&& bit l != 0))) = true →
      1 ≤ (lost F 15 (bit i ||| bit j)).card
    simp only [Bool.and_eq_true, Bool.or_eq_true, bne_iff_ne, beq_iff_eq, one_le_card]
    rintro ⟨hc, hl⟩
    by_cases hi : i ∈ F
    · have hj : j ∉ F := by
        intro hj
        apply clash_sound h hn hk hc hi hj
        rcases hl with (h1|h2)|hbit
        · exact h1.symm ▸ hi
        · exact h2.symm ▸ hj
        · exact hy l (test_bit_of_nonzero hbit)
      exact ⟨j, by simp [lost, Nat.testBit_or, bit, Nat.testBit_two_pow, hj]; unfold j; omega⟩
    · exact ⟨i, by simp [lost, Nat.testBit_or, bit, Nat.testBit_two_pow, hi]; unfold i; omega⟩

end FK.Finite
