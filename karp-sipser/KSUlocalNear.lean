module
public import KSConcentration
public import KSRectMass
public import KSUlocalWords

@[expose] public section
namespace ULocal
open KSRandom Finset KSAttachment
noncomputable section
variable {V : Type}

open scoped Classical in
def edgeCount (S A : Finset V) (E : V → V → Prop) := ((S ×ˢ A).filter fun e => E e.1 e.2).card

def rowsAndCols (S A : Finset V) (τ ρ : ℝ) (E : V → V → Prop) :=
  (∀ i ∈ S, ∃ v ∈ A, ∃ w ∈ A, v ≠ w ∧ E i v ∧ E i w) ∧
  (∃ B : Finset V, B ⊆ A ∧ (A.card : ℝ) - B.card ≤ τ*S.card ∧
    ∀ v ∈ B, ∃ i ∈ S, ∃ j ∈ S, i ≠ j ∧ E i v ∧ E j v) ∧
  (S.card : ℝ) + A.card - ρ*S.card ≤ edgeCount S A E

def sizes (n : ℕ) (κ ε ρ : ℝ) (S A : Finset V) :=
  Disjoint S A ∧ κ*n ≤ S.card ∧ (S.card : ℝ) ≤ ε*n ∧
    S.card ≤ A.card ∧ A.card ≤ 2*S.card ∧ (A.card : ℝ) ≤ (1+ρ)*S.card
end
end ULocal
