module

public import ArStar.Shadow

@[expose] public section

/-! A computable form of the Kruskal-Katona bound. -/

namespace ArStar

open Finset FinsetFamily

/-- Binomial coefficients by factorials (fast to evaluate). -/
def cf (n r : ℕ) : ℕ := n.factorial / (r.factorial * (n - r).factorial)

lemma cf_eq {n r : ℕ} (h : r ≤ n) : cf n r = n.choose r :=
  (Nat.choose_eq_factorial_div_factorial h).symm

/-- The largest `s ≤ t` with `C(s,r) ≤ m`. -/
def tl (r m : ℕ) : ℕ → ℕ
  | 0 => 0
  | t + 1 => if cf (t + 1) r ≤ m then t + 1 else tl r m t

lemma tl_le (r m : ℕ) : ∀ t, tl r m t ≤ t
  | 0 => le_rfl
  | t + 1 => by
    unfold tl; split_ifs
    · exact le_rfl
    · exact (tl_le r m t).trans (Nat.le_succ _)

/-- Lower bound for the shadow of `m` sets of size `r` in `n` points. -/
def ksh (n : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | r + 1, m =>
    let t := tl (r + 1) m (n - 1)
    if r + 1 ≤ t ∧ cf t (r + 1) ≤ m then
      cf t r + (if m - cf t (r + 1) ≤ cf t r then ksh n r (m - cf t (r + 1)) else 0)
    else 0

theorem ksh_le {n : ℕ} (hn : 1 ≤ n) : ∀ (r m : ℕ) (α : Type) [Fintype α] [DecidableEq α]
    (_ : Fintype.card α = n) (𝒜 ℬ : Finset (Finset α)), (∀ A ∈ 𝒜, A.card = r) → Under 𝒜 ℬ →
    m ≤ 𝒜.card → ksh n r m ≤ ℬ.card := by
  intro r
  induction r with
  | zero => intro m α _ _ _ 𝒜 ℬ _ _ _; exact Nat.zero_le _
  | succ r ih =>
    intro m α _ _ hα 𝒜 ℬ hA hB hm
    unfold ksh
    have ht := tl_le (r + 1) m (n - 1)
    generalize tl (r + 1) m (n - 1) = t at *
    simp only
    split_ifs with h1 h2
    · obtain ⟨h1, h3⟩ := h1
      rw [cf_eq h1, cf_eq (by omega : r ≤ t)] at *
      obtain ⟨𝒜', hs, hc⟩ := exists_subset_card_eq hm
      obtain ⟨𝒮, a1, a2, a3⟩ := kk_step (r := r + 1) (t := t) (x := m - t.choose (r + 1)) (by omega) h1
        (by omega) (fun A h => hA A (hs h)) (fun A h => hB A (hs h)) (by omega) (by simpa using h2)
      have := ih (m - t.choose (r + 1)) (Fin (Fintype.card α)) (by rw [Fintype.card_fin, hα]) 𝒮 (∂ 𝒮)
        (by simpa using a1) (under_shadow 𝒮) a2.ge
      simp only [Nat.add_sub_cancel] at a3
      omega
    · obtain ⟨h1, h3⟩ := h1
      rw [cf_eq h1] at h3
      rw [cf_eq (by omega : r ≤ t), add_zero]
      have := kk_lovasz (r := r + 1) (t := t) (by omega) h1 (by omega) hA hB (h3.trans hm)
      simpa using this
    · exact Nat.zero_le _

end ArStar
