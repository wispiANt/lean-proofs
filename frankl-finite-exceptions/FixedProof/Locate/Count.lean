module

public import FixedProof.Locate.Defs
public import FixedProof.Locate.Slice
public import FixedProof.Close.Theorem16

@[expose] public section

/-!
# Counting and the slice mean; Theorem 16 in the language of `Locate`
-/

open Finset LastTools
open scoped BigOperators

namespace Locate

variable {n d : ℕ}

lemma E_eq_sum (g : Finset (Fin n) → ℝ) : E d g = (∑ X ∈ powersetCard d univ, g X) / (n.choose d : ℝ) := by
  unfold E; rw [smean_eq, card_univ, Fintype.card_fin]

lemma E_ind_card {F : Finset (Finset (Fin n))} (hF : Last.Sized d F) : E d (Last.ind F) = F.card / (n.choose d : ℝ) := by
  rw [E_eq_sum]; congr 1
  unfold Last.ind; rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]; congr 2
  ext X; simp only [mem_filter, mem_powersetCard, subset_univ, true_and]
  exact ⟨fun h => h.2, fun h => ⟨hF X h, h⟩⟩

lemma E_half_thr {F : Finset (Finset (Fin n))} (hF : Last.Sized d F) (a : Fin n → ℝ) :
    E d (fun X => |Last.ind F X - half a X|) = (symmDiff F (LastClose.thr d a)).card / (n.choose d : ℝ) := by
  rw [E_eq_sum]; congr 1
  have : ∀ X ∈ powersetCard d univ, |Last.ind F X - half a X| = if X ∈ symmDiff F (LastClose.thr d a) then 1 else 0 := by
    intro X hX
    have hc : X.card = d := (mem_powersetCard.1 hX).2
    unfold Last.ind half Last.lin LastClose.thr
    simp only [Finset.mem_symmDiff, mem_filter, mem_univ, true_and, hc]
    by_cases h1 : X ∈ F <;> by_cases h2 : 0 ≤ ∑ x ∈ X, a x <;> simp [h1, h2]
  rw [sum_congr rfl this, ← sum_filter, sum_const, nsmul_eq_mul, mul_one]; congr 2
  ext X; simp only [mem_filter, mem_powersetCard, subset_univ, true_and]
  constructor
  · exact fun h => h.2
  · intro h; refine ⟨?_, h⟩
    rcases Finset.mem_symmDiff.1 h with h | h
    · exact hF X h.1
    · exact (LastClose.thr_sized d a) X h.1

end Locate
