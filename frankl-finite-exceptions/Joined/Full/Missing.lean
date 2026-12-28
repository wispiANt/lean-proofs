module

public import Joined.Full.RowLaw
public import Joined.Short.CutoffSlabs
public import Joined.Short.Marginal

@[expose] public section

/-! The missing density at `-L` is at most `F (S / L)^12`: a missing row at `-L` puts the cutoff
at or below `-L`. -/

open Finset Window WindowTree WindowRanks WindowShort
open scoped BigOperators

namespace WindowFull

variable {a : Parameters} {b : Split a}

theorem reject_nonneg (D : Family a.n) (L : ℕ) : 0 ≤ b.reject D L := by
  unfold Split.reject; positivity

theorem lastPassing_le {lo hi B : ℤ} {p : ℤ → Prop} (h : lo ≤ B)
    (hp : ∀ z, lo < z → z ≤ hi → p z → z ≤ B) : lastPassing lo hi p ≤ B := by
  classical
  unfold lastPassing
  refine max'_le _ _ _ fun z hz => ?_
  rcases mem_insert.mp hz with rfl | hz
  · exact h
  · obtain ⟨hz, hq⟩ := mem_filter.mp hz
    exact hp z (mem_Ioc.mp hz).1 (mem_Ioc.mp hz).2 hq

theorem reject_moment (hm : b.m ≤ a.n) (hK : b.K ≤ a.d) {D : Family a.n} (hD : Shifted D)
    {M L : ℕ} (hLM : L ≤ M) (h₁ : M ≤ b.K) (h₂ : b.K + M ≤ b.m) (h₃ : M ≤ b.g)
    (h₄ : b.g + M ≤ b.N) :
    (L : ℝ)^12 * b.reject D L ≤ expectation (univ : Finset (ChainOrders b)) (fun o =>
      |(familyCutoff b D M L o : ℝ)|^12) := by
  classical
  have hf (z : ℤ) (h : -(M : ℤ) ≤ z) (h' : z ≤ M) : Feasible b z :=
    ⟨by omega, by omega, by omega, by omega⟩
  have hlaw := chain_rank_law hm hK (hf (-(L : ℤ)) (by omega) (by omega))
    (fun X => if X ∉ D then (1 : ℝ) else 0)
  have e : b.reject D L = expectation (b.rank (-(L : ℤ))) (fun X => if X ∉ D then (1 : ℝ) else 0) := by
    unfold Split.reject expectation
    rw [← filter_notMem_eq_sdiff, card_filter]
    push_cast; rfl
  rw [e, ← hlaw, ← expectation_mul']
  refine expectation_mono' fun o _ => ?_
  split_ifs with h
  · rw [mul_zero]; positivity
  · rw [mul_one]
    have hT : familyCutoff b D M L o ≤ -(L : ℤ) := by
      refine lastPassing_le (lo := -(M : ℤ)) (hi := L)
        (p := fun j => (chainOfOrders o).row j ∈ D) (by omega) fun z hz₁ hz₂ hp => ?_
      by_contra hcon
      exact h (chain_accept_down hm hD o (by omega) (hf _ (by omega) (by omega))
        (hf _ (by omega) (by omega)) hp)
    have hT' : (L : ℝ) ≤ |(familyCutoff b D M L o : ℝ)| := by
      have : (familyCutoff b D M L o : ℝ) ≤ -(L : ℝ) := by exact_mod_cast hT
      rw [le_abs]; exact Or.inr (by linarith)
    exact pow_le_pow_left₀ (Nat.cast_nonneg _) hT' 12

end WindowFull
