module

public import EMC.SpectralProj

@[expose] public section


open Finset EMC EMC.Spec EMC.Cert
noncomputable section
namespace EK.LocalSpec
variable {α : Type*} [DecidableEq α] [Fintype α] {k : ℕ}

def V (k : ℕ) (G : Finset α → ℝ) (X : Finset α) :=
  G X - avg (layer k univ) G - lin (coeff k G) X

theorem van_V (hk : 3 ≤ k) (hn : Fintype.card α = 3*k+1)
    (G : Finset α → ℝ) : Van univ k 2 (V k G) := by
  have hne : (layer k (univ : Finset α)).Nonempty :=
    powersetCard_nonempty.mpr (by rw [card_univ]; omega)
  intro B _ hc
  rcases Nat.eq_zero_or_pos B.card with h | h
  · rw [card_eq_zero.mp h]
    simp only [dot, inc, empty_subset, ↓reduceIte, mul_one, V, avg_sub,
      avg_const hne, avg_lin (by omega : k ≤ Fintype.card α) (sum_coeff k G), sub_self]
  obtain ⟨i,rfl⟩ := card_eq_one.mp (by omega : B.card = 1)
  simpa only [dot, inc, V, singleton_subset_iff] using
    avg_residual_coord (by omega : 0 < k) (by omega) G i
end EK.LocalSpec
