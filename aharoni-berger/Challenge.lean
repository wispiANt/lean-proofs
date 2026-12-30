module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Finset.Card

@[expose] public section
namespace Rainbow
open Classical
variable {X Y I : Type}

abbrev Board (I X Y : Type) := I → Finset (X × Y)
abbrev Picks (I X Y : Type) := Finset (I × X × Y)

def Rows (E : Board I X Y) (R : Finset I) (m : ℕ) : Prop :=
  ∀ i ∈ R, m ≤ (E i).card ∧ Set.InjOn Prod.fst (E i : Set (X × Y)) ∧ Set.InjOn Prod.snd (E i : Set (X × Y))

def Valid (E : Board I X Y) (R : Finset I) (T : Picks I X Y) : Prop :=
  (∀ e ∈ T, e.1 ∈ R ∧ e.2 ∈ E e.1) ∧ Set.InjOn Prod.fst (T : Set (I × X × Y)) ∧
  Set.InjOn (fun e : I × X × Y => e.2.1) (T : Set (I × X × Y)) ∧ Set.InjOn (fun e : I × X × Y => e.2.2) (T : Set (I × X × Y))

def Maximum (E : Board I X Y) (R : Finset I) (s : ℕ) : Prop :=
  (∃ T, Valid E R T ∧ T.card = s) ∧ ∀ T, Valid E R T → T.card ≤ s

def Full (E : Board I X Y) (R : Finset I) : Prop :=
  ∃ T, Valid E R T ∧ T.card = R.card

/-- Some nonempty class of states on P admits every legal move and no escape. -/
def Closed (E : Board I X Y) (R : Finset I) (P : Finset X) : Prop :=
  ∃ A : Set (Picks I X Y), A.Nonempty ∧ ∀ T ∈ A,
    Valid E R T ∧ T.image (fun e => e.2.1) = P ∧
    ∀ i ∈ R, i ∉ T.image Prod.fst → ∀ b ∈ E i, b.2 ∉ T.image (fun e => e.2.2) →
      b.1 ∈ P ∧ insert (i,b) (T.filter (fun e => e.2.1 ≠ b.1)) ∈ A

/-- k ≤ f(d) in lower-cut form, also when there is no witness. -/
def Lower (d k : ℕ) : Prop :=
  (d = 0 → k = 0) ∧
  ∀ {I X Y : Type} [Fintype X] [Fintype Y] (E : Board I X Y) (R : Finset I) (P : Finset X),
    R.card = P.card + 1 → Rows E R (P.card + d) → Closed E R P → k ≤ P.card

def Bounded (E : Board I X Y) (R : Finset I) (μ : ℝ) : Prop :=
  ∀ b, ((R.filter fun i => b ∈ E i).card : ℝ) ≤ μ


theorem square [Fintype X] [Fintype Y] (E : Board I X Y) (R : Finset I) (m : ℕ) (hn : 1 ≤ R.card)
    (hr : Rows E R m) (hm : (m : ℝ) > (R.card : ℝ) - 1 + 8 * Real.sqrt ((R.card : ℝ) - 1)) :
    Full E R := by sorry

theorem asymptotic (ε : ℝ) (hε : 0 < ε) :
    ∃ N : ℕ, ∀ {I X Y : Type} [Fintype X] [Fintype Y] (E : Board I X Y)
      (R : Finset I) (m : ℕ), N ≤ R.card → Rows E R m →
      (R.card : ℝ) + (Real.sqrt 2 + ε) * Real.sqrt R.card ≤ m → Full E R := by sorry

theorem twoShores [Fintype X] [Fintype Y] (E : Board I X Y) (R : Finset I) (s h d k : ℕ)
    (hc : R.card = s + h) (hh : 2 ≤ h) (hd : 0 < d) (hr : Rows E R (s+d))
    (hs : Maximum E R s) (hk : Lower d k) : (h-2)*d + 2*k ≤ s := by sorry

theorem partialSize (ε : ℝ) (hε : 0 < ε) :
    ∃ N : ℕ, ∀ {I X Y : Type} [Fintype X] [Fintype Y] (E : Board I X Y)
      (R : Finset I), N ≤ R.card → Rows E R R.card →
      ∃ T, Valid E R T ∧ (R.card : ℝ) - (1 / Real.sqrt 2 + ε) * Real.sqrt R.card ≤
        (T.card : ℝ) := by sorry

theorem boundedFull [Fintype X] [Fintype Y] (E : Board I X Y) (R : Finset I) (m : ℕ) (μ : ℝ)
    (hu : 1 ≤ μ) (hb : Bounded E R μ) (hr : Rows E R m)
    (hm : (R.card : ℝ) + 14000 * μ * Real.log (2 * R.card) ^ 3 ≤ (m : ℝ)) :
    Full E R := by sorry

theorem compactFull [Fintype X] [Fintype Y] (E : Board I X Y) (R : Finset I) (m : ℕ) (μ : ℝ)
    (hu : 1 ≤ μ) (hb : Bounded E R μ) (hr : Rows E R m) (hy : Fintype.card Y = m)
    (hm : (R.card : ℝ) + 1300 * μ * Real.log (2 * R.card) ^ 2 ≤ (m : ℝ)) :
    Full E R := by sorry

end Rainbow
