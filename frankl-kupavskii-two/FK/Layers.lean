module

public import FK.Reduction
public import FK.RankTwo
public import FK.Below

@[expose] public section

open Finset UniformEMC
namespace FK

/-- Starting layer for induction with the Hilton–Milner candidate. -/
def start (k : ℕ) :=
  if k = 2 then 8 else if k = 3 then 12 else if k = 4 then 15 else
  if k = 5 then 17 else 3*k+1

def ShiftCoverBound (n k : ℕ) : Prop :=
  ∀ F : Finset (Finset (Fin n)), Admissible k F →
    ∀ i j : Fin n, i < j → ∀ a c : Fin n, a ≠ c →
    (∀ X ∈ shift i j F, a ∈ X ∨ c ∈ X) → F.card ≤ hmSize n k

theorem propagate
    (initial : ∀ k ≥ 3, HMUpper (start k) k)
    (stop : ∀ n k, 3 ≤ k → start k < n → ShiftCoverBound n k)
    (n k : ℕ) (hk : 2 ≤ k) (hn : start k ≤ n) : HMUpper n k := by
  induction n generalizing k with
  | zero => unfold start at hn; split_ifs at hn <;> omega
  | succ m ih =>
    by_cases h₂ : k = 2
    · subst k
      change 8 ≤ m+1 at hn
      intro F h
      rw [hmSize_two (by omega)]
      exact (graph_upper h (by omega)).trans (max_le (by omega) le_rfl)
    have hk' : 3 ≤ k := by omega
    rcases hn.eq_or_lt with he|hl
    · rw [← he]
      exact initial k hk'
    have h₁ : start (k-1) ≤ m := by
      unfold start at *
      split_ifs at * <;> omega
    have hm : 3*k ≤ m := by unfold start at hl; split_ifs at hl <;> omega
    exact hm_step hk' hm (ih _ hk (by omega)) (ih _ (by omega) h₁) (stop _ _ hk' hl)

/-- The remaining small layers are (3,10), (3,11), (4,13), (4,14), (5,16). -/
theorem greatest_of_layers
    (initial : ∀ k ≥ 3, HMUpper (start k) k)
    (stop : ∀ n k, 3 ≤ k → start k < n → ShiftCoverBound n k)
    (small : ∀ n k, 3 ≤ k → 3*k < n → n < start k →
      ∀ F : Finset (Finset (Fin n)), Admissible k F → F.card ≤ bound n k)
    {n k : ℕ} (hk : 2 ≤ k) (hn : 2*k ≤ n) :
    IsGreatest {b : ℕ | ∃ F : Finset (Finset (Fin n)), Admissible k F ∧ F.card = b}
      (bound n k) := by
  rcases lt_trichotomy n (3*k) with hl|he|hg
  · rw [bound_below hk hn hl]
    exact below_greatest hk hn hl
  · exact diagonal_greatest hk he
  by_cases h₂ : k = 2
  · subst k
    exact rank_two_greatest (by omega)
  refine ⟨attained hk hg.le,?_⟩
  rintro _ ⟨F,h,rfl⟩
  rcases lt_or_ge n (start k) with hl|hl
  · exact small n k (by omega) hg hl F h
  exact (propagate initial stop n k hk hl F h).trans (le_max_left _ _)

end FK
