module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Order.Bounds.Defs

@[expose] public section

/-! Independent specifications for the ten theorems of Agreement in products
and intersection with unequal probabilities. Indices start at zero.
The propositions below state the targets independently of their proofs. -/
noncomputable section
namespace PT
open Finset
variable {n : ℕ}
abbrev Family (n : ℕ) := Finset (Finset (Fin n))
abbrev Prob (n : ℕ) := Fin n → ℝ

def mass (p : Prob n) (A : Family n) : ℝ :=
  ∑ X ∈ A, ∏ i, if i ∈ X then p i else 1 - p i

def cross (t : ℕ) (A B : Family n) : Prop :=
  ∀ X ∈ A, ∀ Y ∈ B, t ≤ (X ∩ Y).card

def cut (I : Finset (Fin n)) (a : ℕ) : Family n :=
  univ.filter fun X => (I \ X).card ≤ a

def first (n m : ℕ) : Finset (Fin n) := univ.filter fun i => i.val < m
def best (p : Prob n) (I : Finset (Fin n)) (m : ℕ) : Prop :=
  I.card = m ∧ ∀ i ∈ I, ∀ j ∉ I, p j ≤ p i

def H (p : Prob n) (m a : ℕ) := mass p (cut (first n m) a)
def G (p : Prob n) (t s : ℕ) := H p (t+2*s) s
def lo (t m : ℕ) := (m-t)/2
def hi (t m : ℕ) := m-t-lo t m
def P (p : Prob n) (t m : ℕ) := H p m (lo t m) * H p m (hi t m)
def wins (p : Prob n) (t s : ℕ) : Prop :=
  t+2*s ≤ n ∧ ∀ r, t+2*r ≤ n → G p t r ≤ G p t s
def winsPair (p : Prob n) (t m : ℕ) : Prop :=
  t ≤ m ∧ m ≤ n ∧ ∀ k, t ≤ k → k ≤ n → P p t k ≤ P p t m

def either {α : Type} (A B C D : α) : Prop :=
  (A = C ∧ B = D) ∨ (A = D ∧ B = C)

def fair (p : Prob n) : Finset (Fin n) := by
  classical
  exact univ.filter fun i => p i = 1/2

def support (p : Prob n) : Finset (Fin n) := by
  classical
  exact univ.filter fun i => 0 < p i

def cylinder (I : Finset (Fin n)) (D : Family n) : Family n :=
  univ.filter fun X => X ∩ I ∈ D

def top (p : Prob n) (i : Fin n) : Prop := ∀ j, p j ≤ p i
def shape (p : Prob n) (t : ℕ) (A : Family n) : Prop :=
  if t = 1 then
    if fair p = ∅ then ∃ i, top p i ∧ A = cut {i} 0
    else ∃ D ⊆ (fair p).powerset, A = cylinder (fair p) D ∧
      (∀ X ∈ D, ∀ Y ⊆ fair p, X ⊆ Y → Y ∈ D) ∧
      ∀ X ⊆ fair p, (X ∈ D ↔ fair p \ X ∉ D)
  else ∃ s I, wins p t s ∧ best p I (t+2*s) ∧ A = cut I s

def capped (p : Prob n) : Prop :=
  Antitone p ∧ ∀ i, 0 < p i ∧ p i ≤ 1/2

def OneFamily : Prop :=
  ∀ {n} (p : Prob n) (t : ℕ), capped p → 1 ≤ t → t ≤ n →
    (∃ s, wins p t s) ∧
    (∀ s, wins p t s →
      IsGreatest {v | ∃ A, cross t A A ∧ mass p A = v} (G p t s) ∧
      (∀ A, (cross t A A ∧ mass p A = G p t s) ↔ shape p t A) ∧
      (t = 1 → ∀ i, top p i → G p t s = p i)) ∧
    (t = 1 → ∀ s, wins p t s ↔ s = 0 ∨ 1+2*s ≤ (fair p).card)

def SingleTies : Prop :=
  ∀ {n} (p : Prob n) (t : ℕ), capped p → 2 ≤ t → t ≤ n →
    ∀ s r, wins p t s → wins p t r → s ≤ r+1

def WithZeros : Prop :=
  ∀ {n} (p : Prob n) (t : ℕ), Antitone p → (∀ i, 0 ≤ p i ∧ p i ≤ 1/2) →
    1 ≤ t → t ≤ n →
    let S := support p
    (S.card < t → ∀ A, cross t A A → mass p A = 0) ∧
    (t ≤ S.card → ∃ s, wins p t s ∧ t+2*s ≤ S.card ∧
      IsGreatest {v | ∃ A, cross t A A ∧ mass p A = v} (G p t s) ∧
      ∀ A, (cross t A A ∧ mass p A = G p t s) ↔
        ∃ C, shape p t C ∧ C ∩ S.powerset ⊆ A ∧ A ⊆ C)

def exampleP : Prob 4 := fun i => if i = 0 then 17/20 else 7/10
def exampleA : Family 4 := univ.filter fun X =>
  ({0,1} : Finset (Fin 4)) ⊆ X ∨ {0,2} ⊆ X ∨ {0,3} ⊆ X ∨ {1,2,3} ⊆ X
def AboveHalf : Prop :=
  Antitone exampleP ∧ (∀ i, 0 < exampleP i ∧ exampleP i < 1) ∧
  cross 1 exampleA exampleA ∧ mass exampleP exampleA = 1757/2000 ∧
  ∀ s, 1+2*s ≤ 4 → G exampleP 1 s < mass exampleP exampleA

abbrev Sizes (n : ℕ) := Fin n → ℕ
def valid (b : Sizes n) := Monotone b ∧ ∀ i, 2 ≤ b i
def prob (b : Sizes n) : Prob n := fun i => 1 / (b i : ℝ)
def TwoFamilies : Prop :=
  ∀ {n} (b : Sizes n) (t : ℕ), valid b → 2 ≤ t → t ≤ n →
    let p := prob b
    (∃ m, winsPair p t m) ∧ ∀ m, winsPair p t m →
      IsGreatest {v | ∃ A B, cross t A B ∧ mass p A * mass p B = v} (P p t m) ∧
      ∀ A B, (cross t A B ∧ mass p A * mass p B = P p t m) ↔
        ∃ k I, winsPair p t k ∧ best p I k ∧
          either A B (cut I (lo t k)) (cut I (hi t k))

abbrev Word (b : Sizes n) := ∀ i, Fin (b i)
abbrev Row (b : Sizes n) := Finset (Word b)
def Q (b : Sizes n) : ℝ := ∏ i, (b i : ℝ)
variable {b : Sizes n}
def agree (t : ℕ) (A B : Row b) :=
  ∀ x ∈ A, ∀ y ∈ B, t ≤ (univ.filter fun i => x i = y i).card
def dist (I : Finset (Fin n)) (x z : Word b) :=
  (I.filter fun i => x i ≠ z i).card
def ball (I : Finset (Fin n)) (z : Word b) (a : ℕ) : Row b :=
  univ.filter fun x => dist I x z ≤ a
def binary (b : Sizes n) := univ.filter fun i => b i = 2
def bits (x : Word b) := (binary b).filter fun i => (x i).val = 1
def parity (i j : Fin n) (z : Word b) (s e : ℕ) : Row b :=
  univ.filter fun x => dist ((binary b).erase i |>.erase j) x z +
    (if ((x i).val + (x j).val) % 2 = e then 0 else 1) ≤ s

def wordShape (t : ℕ) (A B : Row b) : Prop :=
  (∃ m I z, winsPair (prob b) t m ∧ best (prob b) I m ∧
    either A B (ball I z (lo t m)) (ball I z (hi t m))) ∨
  (∃ s i j z, winsPair (prob b) t (t+2*s) ∧ (binary b).card = t+2*s+1 ∧
    i ∈ binary b ∧ j ∈ binary b ∧ i ≠ j ∧
    either A B (parity i j z s 0) (parity i j z s 1))

def star (b : Sizes n) (i : Fin n) (a : Fin (b i)) : Row b :=
  univ.filter fun x => x i = a

def wordOne (A B : Row b) : Prop :=
  if binary b = ∅ then ∃ i a, top (prob b) i ∧ A = star b i a ∧ B = A
  else ∃ D ⊆ (binary b).powerset, 2*D.card = (binary b).powerset.card ∧
    A = univ.filter (fun x => bits x ∈ D) ∧
    B = univ.filter (fun x => binary b \ bits x ∉ D)

def optimalWords (b : Sizes n) (t : ℕ) (v : ℝ) (form : Row b → Row b → Prop) :=
  IsGreatest {u : ℝ | ∃ A B : Row b, agree t A B ∧ (A.card : ℝ)*B.card = u} v ∧
  ∀ A B : Row b, (agree t A B ∧ (A.card : ℝ)*B.card = v) ↔ form A B

def Words : Prop :=
  ∀ {n} (b : Sizes n) (t : ℕ), valid b → 1 ≤ t → t ≤ n →
    (t = 1 → ∀ i, top (prob b) i →
      optimalWords b t (Q b ^ 2 / (b i : ℝ)^2) wordOne) ∧
    (2 ≤ t → (∃ m, winsPair (prob b) t m) ∧ ∀ m, winsPair (prob b) t m →
      optimalWords b t (Q b ^ 2 * P (prob b) t m) (wordShape t))

def OneRow : Prop :=
  ∀ {n} (b : Sizes n) (t : ℕ), valid b → 1 ≤ t → t ≤ n →
    (∃ s, wins (prob b) t s) ∧ ∀ s, wins (prob b) t s →
    let v := Q b * G (prob b) t s
    IsGreatest {u : ℝ | ∃ A : Row b, agree t A A ∧ (A.card : ℝ) = u} v ∧
    ∀ A : Row b, (agree t A A ∧ (A.card : ℝ) = v) ↔
      if t = 1 then wordOne A A
      else ∃ r I z, wins (prob b) t r ∧ best (prob b) I (t+2*r) ∧ A = ball I z r

def lengths (p : Prob n) (t : ℕ) : Finset ℕ := by
  classical
  exact (range (n+1)).filter (winsPair p t)

def PairTies : Prop :=
  ∀ {n} (p : Prob n) (t : ℕ), capped p → 2 ≤ t → t ≤ n →
    (lengths p t).card ≤ 3 ∧
    (∀ s, let m := t+2*s+1
          m ≤ n →
            (winsPair p t m ↔ P p t (m-1) ≤ P p t m ∧
              (m+1 ≤ n → P p t (m+1) ≤ P p t m)) ∧
            (winsPair p t m → ∀ k, winsPair p t k → m ≤ k+1 ∧ k ≤ m+1)) ∧
    ((∀ s, ¬winsPair p t (t+2*s+1)) → ∀ s, winsPair p t (t+2*s) ↔ wins p t s)

def ThreeWay : Prop :=
  ∀ {n} (b : Sizes n) (t : ℕ), valid b → 2 ≤ t → t ≤ n →
    let L := lengths (prob b) t
    (L.card = 3 ↔ ∃ i j : Fin n, i.val = t ∧ j.val = t+1 ∧
      b j = b i + 1 ∧ (∑ k ∈ first n t, (b k - 1)) = (b i - 1)*b i) ∧
    (L.card = 3 → L = {t,t+1,t+2})
end PT

namespace PT
/-- Conjecture 3 with the original, unordered size vector. -/
def Conjecture3 : Prop :=
  ∀ {n} (b : Sizes n) (t : ℕ), (∀ i, 2 ≤ b i) → 1 ≤ t → t ≤ n →
    let maximal := fun A B : Row b => agree t A B ∧
      ∀ C D : Row b, agree t C D → C.card * D.card ≤ A.card * B.card
    let isBall := fun A : Row b => ∃ I z a, A = ball I z a
    (∃ A B, maximal A B ∧ isBall A ∧ isBall B) ∧
    ((∀ i, 3 ≤ b i) → ∀ A B, maximal A B → isBall A ∧ isBall B)
end PT

namespace PT
theorem conjecture3 : Conjecture3 := by sorry
theorem words : Words := by sorry
theorem oneFamily : OneFamily := by sorry
theorem twoFamilies : TwoFamilies := by sorry
theorem withZeros : WithZeros := by sorry
theorem aboveHalf : AboveHalf := by sorry
theorem pairTies : PairTies := by sorry
theorem threeWay : ThreeWay := by sorry
theorem singleTies : SingleTies := by sorry
theorem oneRow : OneRow := by sorry
end PT
