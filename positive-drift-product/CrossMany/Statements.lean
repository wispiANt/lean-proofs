module

public import Unequal.Target
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.Real.Archimedean

@[expose] public section
noncomputable section
open EF Unequal Finset
namespace CrossMany
variable {r n s k : ℕ}

def Valid (p : Fin r → ℝ) := ∀ i, 0 < p i ∧ p i < 1
def drift (p : Fin r → ℝ) := (∑ i, (1-p i)) - 1
def H (r : ℕ) (ε : ℝ) : ℕ := ⌈100 * (r : ℝ)^5 / min ε 1 ^ 2⌉₊
def score (p : Fin r → ℝ) (F : Fin r → Family n) := ∏ i, μ (p i) (F i)
def Best (p : Fin r → ℝ) (t : ℕ) (F : Fin r → Family n) :=
  Cross t F ∧ ∀ G : Fin r → Family n, Cross t G → score p G ≤ score p F
def support (F : Fin r → Family n) : PointSet n := by
  classical
  exact univ.filter fun x => ∃ i X, ¬ (X ∈ F i ↔ insert x X ∈ F i)
def IsBlock (t : ℕ) (F : Fin r → Family n) :=
  ∃ d ∈ data r n t, Model d F

def TheoremOne : Prop :=
  ∀ (r n t : ℕ), 2 ≤ r → 1 ≤ t → t ≤ n → ∀ ε : ℝ, 0 < ε →
  ∀ p : Fin r → ℝ, Valid p → ε ≤ drift p →
    (∀ F : Fin r → Family n, Best p t F →
      (support F).card ≤ H r ε * max (H r ε ^ 5) (H r ε * t) ∧
      (¬ IsBlock t F → (support F).card ≤ H r ε ^ 102)) ∧
    (H r ε ^ 100 ≤ t → Result p n t)

def Entry (b : ℕ) (A : Fin r → Family s) :=
  (∀ i, (A i).Nonempty) ∧
  (∀ i : Fin r, i.val + 1 < r → ∀ X ∈ A i, ∀ Y ⊆ X, Y ∈ A i) ∧
  ∀ i : Fin r, i.val + 1 = r → ∀ X : PointSet s, X ∈ A i ↔
    ∀ Y : Fin r → PointSet s, Y i = X → (∀ j, j ≠ i → Y j ∈ A j) →
      (univ.biUnion Y).card ≤ s-b

def tableValue (p : Fin r → ℝ) (A : Fin r → Family s) :=
  ∏ i, ∑ X ∈ A i, (1-p i)^X.card * p i^(s-X.card)
def Listed (p : Fin r → ℝ) (t L : ℕ) (F : Fin r → Family n) (v : ℝ) :=
  (∃ d ∈ data r n t, Model d F ∧ value p d = v) ∨
  ∃ s, t ≤ s ∧ s ≤ min n L ∧ ∃ A : Fin r → Family s, Entry t A ∧
    tableValue p A = v ∧ ∃ e : Fin s ↪ Fin n, ∀ i X,
      X ∈ F i ↔ (univ.filter fun x => e x ∉ X) ∈ A i
def Formula : Prop :=
  ∀ (r n t : ℕ), 2 ≤ r → 1 ≤ t → t ≤ n → ∀ ε : ℝ, 0 < ε →
  ∀ p : Fin r → ℝ, Valid p → ε ≤ drift p →
    let L := H r ε ^ 102
    (∀ F : Fin r → Family n, ∀ v, Listed p t L F v → Cross t F ∧ score p F = v) ∧
    ∃ M : ℝ, (∃ F : Fin r → Family n, Listed p t L F M) ∧
      ∀ F : Fin r → Family n, (Cross t F → score p F ≤ M) ∧ (Best p t F ↔ Listed p t L F M)

def Root (p : Fin r → ℝ) (θ : ℝ) :=
  0 < θ ∧ θ < 1 ∧ (∏ i, (p i + (1-p i)*θ)) = θ
def rate (p θ : ℝ) := (1-p)*θ/(p+(1-p)*θ)
def B (p : Fin r → ℝ) (θ : ℝ) := ∑ i, rate (p i) θ
def mean (p : ℝ) (s a : ℕ) :=
  (∑ j ∈ range (a+1), (j : ℝ) * s.choose j * odds p ^ j) / S (odds p) s a
def Proposition14 : Prop :=
  ∀ (r n t : ℕ), 2 ≤ r → 1 ≤ t → t ≤ n →
  ∀ p : Fin r → ℝ, Valid p → 0 < drift p →
  (∃! θ, Root p θ) ∧ ∀ θ, Root p θ → B p θ < 1 ∧
  ∀ F : Fin r → Family n, Best p t F →
    let s := (support F).card
    (s : ℝ) < (t+r/(1-θ))/(1-B p θ) ∧
    (t+r/(1-θ))/(1-B p θ) ≤ (1+drift p)/drift p*(t+r*(1+1/(2*drift p))) ∧
    ∃ a : Fin r → ℕ, s-t < ∑ i, a i ∧ ∀ i, 1 ≤ a i ∧ a i ≤ s ∧
      IsLeast {k | s * rate (p i) θ < mean (p i) s k} (a i)

def ratio (p : ℝ) (m j : ℕ) := W p m j / W p m (j-1)
def Window : Prop :=
  ∀ (r n t : ℕ), 2 ≤ r → 1 ≤ t → t ≤ n → ∀ ε : ℝ, 0 < ε →
  ∀ p : Fin r → ℝ, Valid p → ε ≤ drift p → ∀ θ, Root p θ →
  (∀ d ∈ data r n t, (∀ e ∈ data r n t, value p e ≤ value p d) →
    (d.1 : ℝ) ≤ t/(1-B p θ)+(H r ε : ℝ)^6 ∧
    (d.1 = n ∨ t/(1-B p θ)-(H r ε : ℝ)^6 ≤ d.1)) ∧
  ∀ m ∈ Icc t n, ∀ a : Fin r → ℕ, ∑ i, a i = m-t →
    ((∀ b : Fin r → ℕ, ∑ i, b i = m-t → value p (m,b) ≤ value p (m,a)) ↔
      ∀ i j, ∀ u ∈ Icc 1 (a i), ∀ v ∈ Icc (a j+1) m, ratio (p j) m v ≤ ratio (p i) m u)

end CrossMany
