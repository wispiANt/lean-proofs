module
public import Mathlib
@[expose] public section
namespace FangHuang

abbrev Vertex (n : ℕ) := Fin n → Bool

noncomputable def cost {n : ℕ} (a : ℕ → ℝ) (F : Finset (Vertex n)) : ℝ :=
  ∑ x ∈ F, ∑ y ∈ F, a (hammingDist x y)

def AtCodimension (k : ℕ) : Prop :=
  ∀ n : ℕ, k ≤ n →
    ∀ a : ℕ → ℝ, (∀ i ≤ n, 0 ≤ a i) →
      (∀ i j, i ≤ j → j ≤ n → a i ≤ a j) →
      (∀ i, i + 2 ≤ n → a i + a (i + 2) ≤ 2 * a (i + 1)) →
    ∀ F C : Finset (Vertex n), F.card = 2 ^ (n - k) →
    ∀ (Q : Finset (Fin n)) (b : Q → Bool), Q.card = k →
      (∀ x : Vertex n, x ∈ C ↔ ∀ i : Q, x i.val = b i) →
      cost a C ≤ cost a F

def FirstPartial : Prop := AtCodimension 1 ∧ AtCodimension 2
def ThreeDensities : Prop := FirstPartial ∧ AtCodimension 3
def Full : Prop := ThreeDensities ∧ AtCodimension 4

end FangHuang
