module

public import TreeSwitchZero.ClassificationCover

@[expose] public section


/-! Energy accounting with missing factors. Only the credits of blocks
actually present can offset the cost of six per block. -/
namespace TreeSwitchZero.Classification
open Polynomial SimpleGraph TreePilot Finset
open scoped Classical
variable {V : Type} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

noncomputable def available (B : Finset ℚ[X]) : ℕ :=
  ∑ i, if small i ∈ B then credit i else 0

theorem refined :
    6 * (blocks (G.adjMatrix ℝ)).card ≤
      2 * G.edgeFinset.card + available (blocks (G.adjMatrix ℝ)) := by
  let B := blocks (G.adjMatrix ℝ)
  let pay (f : ℚ[X]) (i : Fin 10) : ℝ := if f = small i then (credit i : ℝ) else 0
  have point (f : ℚ[X]) (hf : f ∈ B) : (6 : ℝ) ≤ energy f + ∑ i, pay f i := by
    have nn (i : Fin 10) (_ : i ∈ univ) : 0 ≤ pay f i := by
      unfold pay
      split <;> simp
    rcases le_or_gt 6 (energy f) with h|h
    · exact h.trans (le_add_of_nonneg_right (sum_nonneg nn))
    obtain ⟨i,hi,hc⟩ := low_energy f (block_spec G hf).1 h
    have he : (credit i : ℝ) = pay f i := by simp [pay, hi]
    rw [he] at hc
    exact hc.trans (add_le_add le_rfl (single_le_sum nn (mem_univ i)))
  have budget : (∑ f ∈ B, ∑ i, pay f i) = (available B : ℝ) := by
    rw [sum_comm, available, Nat.cast_sum]
    refine sum_congr rfl fun i _ => ?_
    simp only [pay, sum_ite_eq']
    split <;> simp_all only [Nat.cast_zero]
  have h := sum_le_sum (s := B) fun f hf => point f hf
  rw [sum_add_distrib, sum_const, nsmul_eq_mul, budget, mul_comm] at h
  have t : (∑ f ∈ B, energy f) ≤ 2 * (G.edgeFinset.card : ℝ) := block_energy G
  exact_mod_cast h.trans (add_le_add_left t _)

theorem missing {B : Finset ℚ[X]} {j : Fin 10} (hj : small j ∉ B) :
    available B + credit j ≤ 30 := by
  have total : (∑ i, credit i) = 30 := by decide +kernel
  have single : (∑ i : Fin 10, if i = j then credit i else 0) = credit j := by simp
  rw [← total, available, ← single]
  rw [← sum_add_distrib]
  refine sum_le_sum fun i _ => ?_
  by_cases e : i = j
  · subst i
    simp [hj]
  · simp [e]
    split <;> simp

def Needed (n : ℕ) (i : Fin 10) : Prop :=
  2 * n + 28 < 6 * ((n+3)/2) + credit i

theorem forced (ht : G.IsTree)
    (h : Fintype.card V + 1 < 2 * (blocks (G.adjMatrix ℝ)).card)
    (j : Fin 10) (hj : Needed (Fintype.card V) j) :
    small j ∈ blocks (G.adjMatrix ℝ) := by
  by_contra hn
  have := missing hn
  have := refined G
  have := ht.card_edgeFinset
  unfold Needed at hj
  omega

end TreeSwitchZero.Classification
