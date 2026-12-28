module

public import Joined.Tree.CompletedRoot

@[expose] public section

open Finset Window

namespace WindowTree

/-- Opposite root orders with nested completed-group tests. Any sum at
least the threshold can be lowered to that threshold using real
certificates on both sides, and therefore contradicts admissibility. -/
theorem completed_root_cutoffs {a : Parameters} {D : Family a.n} (hD : Admissible a D)
    {m N K g z₀ r₁ r₂ upper budget₁ budget₂ : ℕ}
    (σ : Fin m ↪ Fin a.n) (τ : Fin N ↪ Fin a.n)
    (hparts : (univ.map σ) ∪ (univ.map τ) = univ)
    (hwidth : m = a.t + a.r * K) (hg : N + z₀ ≤ a.r * g)
    (hz₀ : 0 < z₀) (hzt : z₀ ≤ a.t) (hr : r₁ + r₂ = a.r)
    (hbudget : budget₁ + budget₂ < z₀)
    (lo₁ lo₂ x y : ℤ) (hlox : lo₁ ≤ x) (hloy : lo₂ ≤ y)
    (hlo : lo₁ + lo₂ + 2 ≤ z₀)
    (hbottom₁ : x = lo₁ → x + y ≤ 0) (hbottom₂ : y = lo₂ → x + y ≤ 0)
    (h₁ : ∀ s : ℤ, lo₁ < s → s ≤ x →
      0 ≤ (r₁ : ℤ)*K+s ∧ 0 ≤ (r₁ : ℤ)*g-s ∧
      upperRankRepair D (univ.map σ) r₁ a.d upper budget₁
        (orderPrefix σ ((r₁ : ℤ)*K+s).toNat ∪ orderPrefix τ ((r₁ : ℤ)*g-s).toNat))
    (h₂ : ∀ t : ℤ, lo₂ < t → t ≤ y →
      0 ≤ (r₂ : ℤ)*K+t ∧ 0 ≤ (r₂ : ℤ)*g-t ∧
      upperRankRepair D (univ.map σ) r₂ a.d upper budget₂
        (orderSuffix σ ((r₂ : ℤ)*K+t).toNat ∪ orderSuffix τ ((r₂ : ℤ)*g-t).toNat)) :
    x + y < z₀ := by
  by_contra! hbad
  have hx : lo₁ + 1 ≤ x := by
    by_contra! h
    have hx' : x = lo₁ := by omega
    have := hbottom₁ hx'
    omega
  have hy : lo₂ + 1 ≤ y := by
    by_contra! h
    have hy' : y = lo₂ := by omega
    have := hbottom₂ hy'
    omega
  obtain ⟨s, t, hs₁, hs₂, ht₁, ht₂, hst⟩ := lower_root_cutoffs hx hy (by omega) hbad
  obtain ⟨hsI, hsO, hs⟩ := h₁ s (by omega) hs₂
  obtain ⟨htI, htO, ht⟩ := h₂ t (by omega) ht₂
  have hcut : (((r₁ : ℤ)*K+s).toNat + ((r₂ : ℤ)*K+t).toNat) = a.r * K + z₀ := by
    have hsum : ((r₁ : ℤ)*K+s) + ((r₂ : ℤ)*K+t) = (a.r : ℤ) * K + z₀ := by
      have hr' : (r₁ : ℤ) + r₂ = a.r := by exact_mod_cast hr
      linear_combination K * hr' + hst
    have hh : ((((r₁ : ℤ)*K+s).toNat : ℕ) : ℤ) +
        ((((r₂ : ℤ)*K+t).toNat : ℕ) : ℤ) = (a.r : ℤ)*K + z₀ := by
      rwa [Int.toNat_of_nonneg hsI, Int.toNat_of_nonneg htI]
    exact_mod_cast hh
  have ho : N ≤ ((r₁ : ℤ)*g-s).toNat + ((r₂ : ℤ)*g-t).toNat := by
    have hsum : (N : ℤ) ≤ ((r₁ : ℤ)*g-s) + ((r₂ : ℤ)*g-t) := by
      have hr' : (r₁ : ℤ) + r₂ = a.r := by exact_mod_cast hr
      have hg' : (N : ℤ) + z₀ ≤ (a.r : ℤ) * g := by exact_mod_cast hg
      nlinarith [congrArg (fun w : ℤ => w * g) hr']
    have hh : (N : ℤ) ≤ ((((r₁ : ℤ)*g-s).toNat : ℕ) : ℤ) +
        ((((r₂ : ℤ)*g-t).toNat : ℕ) : ℤ) := by
      rwa [Int.toNat_of_nonneg hsO, Int.toNat_of_nonneg htO]
    exact_mod_cast hh
  exact completed_root_contradiction hD σ τ hparts hwidth hcut hzt ho hr hbudget hs ht

end WindowTree
