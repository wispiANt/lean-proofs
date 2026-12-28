module

public import Joined.PartitionChoose
public import Joined.PartitionConditionalBounds
public import Joined.PartitionLowSelection

@[expose] public section

open Finset LastStretch
open scoped BigOperators

namespace WindowCompare

theorem partition_candidate_penalty {V W : Finset ℕ} {k l : ℕ}
    (accept : Finset ℕ → Finset ℕ → Prop) [∀ A B, Decidable (accept A B)]
    (penalty : Finset ℕ → Finset ℕ → ℝ)
    (h : partitionMean V W k l penalty <
      partitionMean V W k l (fun A B => if accept A B then 1 else 0))
    (hn : ∀ A B, 0 ≤ penalty A B) :
    ∃ A ⊆ V, A.card = k ∧ ∃ B ⊆ W, B.card = l ∧ accept A B ∧ penalty A B < 1 := by
  by_contra! hnone
  have hle (A : Finset ℕ) (hA : A ⊆ V) (ha : A.card = k)
      (B : Finset ℕ) (hB : B ⊆ W) (hb : B.card = l) :
      (if accept A B then (1 : ℝ) else 0) ≤ penalty A B := by
    by_cases h : accept A B
    · rw [ite_eq_left h]
      exact hnone A hA ha B hB hb h
    · simpa [h] using hn A B
  exact h.not_ge (avg_mono fun A hA ha => avg_mono (hle A hA ha))

noncomputable def partitionHighPenalty (p q : ℕ) (b μ ν u v : ℝ)
    (d e f : Finset ℕ → Finset ℕ → ℝ) (P Q : Finset ℕ) : ℝ :=
  (d P Q-b)^2/u^2 +
    ((if p ∈ P then 1 else (e P Q-μ)^2/v^2) +
     (if q ∈ Q then 1 else (f P Q-ν)^2/v^2))

theorem partition_high_candidate {V W : Finset ℕ} {k l p q : ℕ}
    {b μ ν u v : ℝ} (hu : 0 < u) (hv : 0 < v)
    (accept : Finset ℕ → Finset ℕ → Prop) [∀ A B, Decidable (accept A B)]
    (d e f : Finset ℕ → Finset ℕ → ℝ)
    (h : partitionMean V W k l (partitionHighPenalty p q b μ ν u v d e f) <
      partitionMean V W k l (fun A B => if accept A B then 1 else 0)) :
    ∃ P ⊆ V, P.card = k ∧ ∃ Q ⊆ W, Q.card = l ∧ accept P Q ∧ p ∉ P ∧ q ∉ Q ∧
      d P Q ≤ b+u ∧ e P Q ≤ μ+v ∧ f P Q ≤ ν+v := by
  let H := partitionHighPenalty p q b μ ν u v d e f
  obtain ⟨P,hP,hPc,Q,hQ,hQc,ha,hh⟩ := partition_candidate_penalty accept H h (fun P Q => by
    unfold H partitionHighPenalty
    positivity)
  have h₀ : 0 ≤ (d P Q-b)^2/u^2 := by positivity
  have h₁ : 0 ≤ (if p ∈ P then 1 else (e P Q-μ)^2/v^2) := by positivity
  have h₂ : 0 ≤ (if q ∈ Q then 1 else (f P Q-ν)^2/v^2) := by positivity
  dsimp only [H,partitionHighPenalty] at hh
  have hp : p ∉ P := by
    intro h
    rw [ite_eq_left h] at hh
    linarith
  have hq : q ∉ Q := by
    intro h
    rw [ite_eq_left h] at hh
    linarith
  rw [ite_eq_right hp,ite_eq_right hq] at hh
  rw [ite_eq_right hp] at h₁
  rw [ite_eq_right hq] at h₂
  have hbound (x c : ℝ) (hc : 0 < c) (h : x^2/c^2 < 1) : x ≤ c := by
    rw [div_lt_iff₀ (sq_pos_of_pos hc), one_mul] at h
    by_contra! h'
    exact h.not_ge (pow_le_pow_left₀ hc.le h'.le 2)
  refine ⟨P,hP,hPc,Q,hQ,hQc,ha,hp,hq,?_,?_,?_⟩
  · linarith [hbound (d P Q-b) u hu (by linarith)]
  · linarith [hbound (e P Q-μ) v hv (by linarith)]
  · linarith [hbound (f P Q-ν) v hv (by linarith)]

end WindowCompare
