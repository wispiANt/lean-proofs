module
public import AsymmetricCovering.BudgetCore
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! From the finite frozen counts to the iterated compression hypothesis.
All bounds precede the quantifier over the short alphabet. -/
@[expose] public section
namespace AsymmetricCovering.Labeling
open Finset
noncomputable section

def StepWithLoss (Q J K : ℕ) (β loss : ℝ) : Prop :=
  ∀ n L : ℕ, 0 < L → ∀ τ : ℝ, 0 < τ → τ ≤ 1-β →
    Attains Q n L (τ*(Q-1:ℝ)*L) →
    Attains Q (J*n) (K*L) ((τ-loss)*(J*(Q-1:ℝ)*L))

/-- Size choices can range over any unbounded sequence, including field
cardinalities. C must be fixed before the choice of extension size M. -/
def LargeSizes (P : ℕ → ℕ → ℕ → ℝ → ℝ → ℝ → Prop) : Prop :=
  ∀ f : ℕ, 2 ≤ f → ∀ β : ℝ, 0 < β → β < 1/4 →
    ∀ a : ℕ, ∃ m : ℕ, a ≤ m ∧ ∀ ξ : ℝ, 0 < ξ → ∃ C : ℝ,
      ∀ b : ℕ, ∃ M : ℕ, b ≤ M ∧ P (2^f) m M β ξ C

def ExplicitSteps : Prop := LargeSizes (fun Q m M β ξ C =>
  StepWithLoss Q (m*M) (contracted m M β) β (errorTerm Q m M β ξ + C/↑(m*M : ℕ)))

theorem compression_of_explicit (h : ExplicitSteps) : Compression := by
  intro f hf β hb hu
  have hq : 1 < 2^f := by have := Nat.lt_two_pow_self (n := f); omega
  obtain ⟨m,M,ξ,C,hj,hk,ha,hk',he,hstep⟩ := choose_sizes hq hb (by linarith)
    (fun m M ξ C => StepWithLoss (2^f) (m*M) (contracted m M β) β
      (errorTerm (2^f) m M β ξ + C/↑(m*M : ℕ))) (h f hf β hb hu)
  refine ⟨_,_,_,hj,hk,ha,hk',?_⟩
  intro n L hL τ ht ht' hstart
  apply weaken (hstep n L hL τ ht ht' hstart)
  have hT : (0:ℝ) < ↑(2^f:ℕ)-1 := sub_pos.mpr (by exact_mod_cast hq)
  exact mul_le_mul_of_nonneg_right (sub_le_sub_left he _) (by positivity)

/-- A single finite distribution simultaneously witnesses the frozen count
and the discrepancy bound. Counts are summed over the whole product cube. -/
def RandomStep (Q J K : ℕ) (β err C : ℝ) : Prop :=
  ∀ n L : ℕ, 0 < L → ∀ τ : ℝ, 0 < τ → τ ≤ 1-β →
    ∀ f : Word n → Fin Q × Fin L,
      τ*(Q-1:ℝ)*L * 2^n ≤ ∑ x, ((distinctUp f x).card:ℝ) →
      ∃ (Ω : Type) (_ : Fintype Ω) (p : Ω → ℝ)
        (g : Ω → Word (J*n) → Fin Q × Fin (K*L))
        (frozen : Ω → Word (J*n) → ℝ),
        (∀ z, 0 ≤ p z) ∧ (∑ z, p z) = 1 ∧
        (τ-err)*(J*(Q-1:ℝ)*L)*2^(J*n) ≤ ∑ z, p z * ∑ x, frozen z x ∧
        (∑ z, p z * ∑ x, (frozen z x - ((distinctUp (g z) x).card:ℝ))) ≤
          (Q-1:ℝ)*L*C*2^(J*n)

theorem step_of_random {Q J K : ℕ} {β err C : ℝ} (hq : 1 < Q) (hj : 0 < J)
    (h : RandomStep Q J K β err C) : StepWithLoss Q J K β (err + C/J) := by
  intro n L hl τ ht ht' hstart
  obtain ⟨f,hf⟩ := hstart
  obtain ⟨Ω,_,p,g,F,hp,hs,hc,hd⟩ := h n L hl τ ht ht' f hf
  have hT : (0:ℝ) < Q-1 := sub_pos.mpr (by exact_mod_cast hq)
  have hj' : (J:ℝ) ≠ 0 := by positivity
  let S := fun z => ∑ x, ((distinctUp (g z) x).card:ℝ)
  have hh : err*J+C ≤ (err+C/J)*1*J := by rw [mul_one,add_mul,div_mul_cancel₀ _ hj']
  have hs' := compression_average p (fun z => ∑ x, F z x) S hp hs τ
    (err+C/J) 1 J (Q-1:ℝ) (L*2^(J*n)) err C (by positivity)
    (by rw [← mul_assoc _ (L:ℝ),← mul_assoc _ _ ((2:ℝ)^(J*n))]; exact hc)
    (by simp_rw [sum_sub_distrib] at hd; exact hd.trans (le_of_eq (by ring))) hh
  obtain ⟨z,hz⟩ := hs'
  refine ⟨g z,?_⟩
  rw [mul_one,← mul_assoc _ (L:ℝ),← mul_assoc _ _ ((2:ℝ)^(J*n))] at hz
  exact hz

def FrozenSteps : Prop := LargeSizes (fun Q m M β ξ C =>
  RandomStep Q (m*M) (contracted m M β) β (errorTerm Q m M β ξ) C)

theorem compression_of_frozen (h : FrozenSteps) : Compression := by
  apply compression_of_explicit
  intro f hf β hb hu a
  obtain ⟨m,hm,h₁⟩ := h f hf β hb hu (a+1)
  refine ⟨m,by omega,fun ξ hξ => ?_⟩
  obtain ⟨C,h₂⟩ := h₁ ξ hξ
  refine ⟨C,fun b => ?_⟩
  obtain ⟨M,hM,h₃⟩ := h₂ (b+1)
  have hq : 1 < 2^f := by have := Nat.lt_two_pow_self (n := f); omega
  exact ⟨M,by omega,step_of_random hq (Nat.mul_pos (by omega) (by omega)) h₃⟩

end
end AsymmetricCovering.Labeling
