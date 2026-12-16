module

public import FK.Graph
public import FK.Sharpness

@[expose] public section

open Finset
namespace FK

variable {n : ℕ}

theorem hmSize_two (hn : 6 ≤ n) : hmSize n 2 = n+2 := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le hn
  simp only [hmSize, show 6+m-2 = 4+m by omega, show 4+m-2 = 2+m by omega,
    Nat.choose_one_right, show 2-1 = 1 by decide]
  have h₁ := Nat.choose_succ_succ' (5+m) 1
  have h₂ := Nat.choose_succ_succ' (4+m) 1
  rw [Nat.choose_one_right, show 5+m+1 = 6+m by omega] at h₁
  rw [Nat.choose_one_right, show 4+m+1 = 5+m by omega] at h₂
  norm_num at h₁ h₂
  omega

theorem bound_two (hn : 6 ≤ n) : bound n 2 = max 10 (n+2) := by
  rw [bound, hmSize_two hn, Icc_self, sup_singleton, clique_eq, card_powersetCard,
    card_block (by omega), max_comm]
  rfl

theorem rank_two (hn : 6 ≤ n) {F : Finset (Finset (Fin n))}
    (h : Admissible 2 F) : F.card ≤ bound n 2 := by
  rw [bound_two hn]
  exact graph_upper h hn

theorem rank_two_greatest (hn : 6 ≤ n) :
    IsGreatest {b : ℕ | ∃ F : Finset (Finset (Fin n)), Admissible 2 F ∧ F.card = b}
      (bound n 2) := by
  refine ⟨attained le_rfl hn, ?_⟩
  rintro _ ⟨F,h,rfl⟩
  exact rank_two hn h

end FK
