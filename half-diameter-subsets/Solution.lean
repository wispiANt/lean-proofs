module

public import DL21

@[expose] public section

open Finset Metric
namespace DL21

theorem construction (k : ℕ) (hk : 1 ≤ k) :
    ∃ X : Finset ℂ, X.card = 7*k-1 ∧ Cap X k := by
  exact assembled (m := 6*k-1) (by omega)

theorem all_sizes (n : ℕ) :
    ∃ X : Finset ℂ, X.card = n ∧ Cap X ⌈((n : ℝ)+1)/7⌉₊ := by
  rw [rounding]
  obtain ⟨X,hX,h⟩ := construction ((n+7)/7) (by omega)
  exact thin h (by omega)

theorem upper_bound (n : ℕ) (hn : 2 ≤ n) :
    g n ≤ ⌈((n : ℝ)+1)/7⌉₊ := by
  obtain ⟨X,hX,h⟩ := all_sizes n
  obtain ⟨Z,hZ,hu,hc⟩ := rescale h (by omega)
  have hg : g n ≤ best Z := Nat.sInf_le ⟨Z,hZ.trans hX,hu,rfl⟩
  exact hg.trans (best_le hu hc)

theorem disproof :
    ¬ ∃ C : ℝ, ∃ N : ℕ, ∀ n : ℕ, N ≤ n → (n : ℝ)/6 - C ≤ (g n : ℝ) := by
  rintro ⟨C,N,h⟩
  obtain ⟨a,ha⟩ := exists_nat_gt (6*C+1)
  let k := a+N+1
  have hk : 6*C+1 < k := ha.trans_le (by exact_mod_cast (show a ≤ k by unfold k; omega))
  have hn : N ≤ 7*k-1 := by unfold k; omega
  have hub := upper_bound (7*k-1) (by unfold k; omega)
  rw [rounding] at hub
  have hg : (g (7*k-1) : ℝ) ≤ k := by exact_mod_cast (show g (7*k-1) ≤ k by omega)
  have hlow := (h _ hn).trans hg
  rw [Nat.cast_sub (by unfold k; omega)] at hlow
  push_cast at hlow
  linarith

end DL21
