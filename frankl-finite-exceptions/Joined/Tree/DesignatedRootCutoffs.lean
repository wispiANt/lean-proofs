module

public import Joined.Tree.DesignatedRoot
public import Joined.Tree.RootCutoffs

@[expose] public section

open Finset Window

namespace WindowTree

set_option maxHeartbeats 650000 in
/-- Opposite root cutoffs with prescribed holes and repeated labels.
A sum at the threshold can be realized with both repair certificates
while the two free intervals cover every free label. -/
theorem designated_root_cutoffs {a : Parameters} {D : Family a.n} (hD : Admissible a D)
    {m N K g z₀ r₁ r₂ upper budget₁ budget₂ : ℕ}
    (σ : Fin m ↪ Fin a.n) (τ : Fin N ↪ Fin a.n) (holes repeats : Row a.n)
    (hfree : (univ : Row a.n) \ holes ⊆ (univ.map σ ∪ univ.map τ) ∪ repeats)
    (hwidth : m ≤ a.r*K+z₀) (hg : N+z₀+2*repeats.card ≤ a.r*g)
    (hg₁ : repeats.card ≤ r₁*g) (hg₂ : repeats.card ≤ r₂*g)
    (hz₀ : 0 < z₀) (hr : r₁+r₂ = a.r) (hbudget : holes.card+budget₁+budget₂ < a.t)
    (lo₁ lo₂ x y : ℤ) (hlox : lo₁ ≤ x) (hloy : lo₂ ≤ y) (hlo : lo₁+lo₂+2 ≤ z₀)
    (hbottom₁ : x = lo₁ → x+y ≤ 0) (hbottom₂ : y = lo₂ → x+y ≤ 0)
    (h₁ : ∀ s : ℤ, lo₁ < s → s ≤ x →
      0 ≤ ((r₁*K : ℕ) : ℤ)+s ∧ 0 ≤ ((r₁*g-repeats.card : ℕ) : ℤ)-s ∧
      upperRankRepair D (univ.map σ) r₁ a.d upper budget₁
        ((orderPrefix σ (((r₁*K : ℕ) : ℤ)+s).toNat ∪ orderPrefix τ (((r₁*g-repeats.card : ℕ) : ℤ)-s).toNat) ∪ repeats))
    (h₂ : ∀ t : ℤ, lo₂ < t → t ≤ y →
      0 ≤ ((r₂*K : ℕ) : ℤ)+t ∧ 0 ≤ ((r₂*g-repeats.card : ℕ) : ℤ)-t ∧
      upperRankRepair D (univ.map σ) r₂ a.d upper budget₂
        ((orderSuffix σ (((r₂*K : ℕ) : ℤ)+t).toNat ∪ orderSuffix τ (((r₂*g-repeats.card : ℕ) : ℤ)-t).toNat) ∪ repeats)) :
    x+y < z₀ := by
  by_contra! hbad
  have hx : lo₁+1 ≤ x := by
    by_contra! h
    have hx' : x = lo₁ := by omega
    have := hbottom₁ hx'
    omega
  have hy : lo₂+1 ≤ y := by
    by_contra! h
    have hy' : y = lo₂ := by omega
    have := hbottom₂ hy'
    omega
  obtain ⟨s,t,hs₁,hs₂,ht₁,ht₂,hst⟩ := lower_root_cutoffs hx hy (by omega) hbad
  obtain ⟨hsI,hsO,hs⟩ := h₁ s (by omega) hs₂
  obtain ⟨htI,htO,ht⟩ := h₂ t (by omega) ht₂
  have hK : r₁*K+r₂*K = a.r*K := by rw [← Nat.add_mul,hr]
  have hK' : ((r₁*K : ℕ) : ℤ)+((r₂*K : ℕ) : ℤ) = ((a.r*K : ℕ) : ℤ) := by exact_mod_cast hK
  have hG : (r₁*g-repeats.card)+(r₂*g-repeats.card)+2*repeats.card = a.r*g := by
    have hh : r₁*g+r₂*g = a.r*g := by rw [← Nat.add_mul,hr]
    omega
  have hG' : ((r₁*g-repeats.card : ℕ) : ℤ)+((r₂*g-repeats.card : ℕ) : ℤ)+2*repeats.card =
      ((a.r*g : ℕ) : ℤ) := by exact_mod_cast hG
  have hw' : (m : ℤ) ≤ ((a.r*K : ℕ) : ℤ)+z₀ := by exact_mod_cast hwidth
  have hg' : (N : ℤ)+z₀+2*repeats.card ≤ ((a.r*g : ℕ) : ℤ) := by exact_mod_cast hg
  have hin : m ≤ (((r₁*K : ℕ) : ℤ)+s).toNat+(((r₂*K : ℕ) : ℤ)+t).toNat := by
    apply Int.ofNat_le.mp
    rw [Nat.cast_add,Int.toNat_of_nonneg hsI,Int.toNat_of_nonneg htI]
    push_cast at hK' hw' ⊢
    linarith only [hK',hw',hst]
  have hout : N ≤ (((r₁*g-repeats.card : ℕ) : ℤ)-s).toNat+(((r₂*g-repeats.card : ℕ) : ℤ)-t).toNat := by
    apply Int.ofNat_le.mp
    rw [Nat.cast_add,Int.toNat_of_nonneg hsO,Int.toNat_of_nonneg htO]
    push_cast at hG' hg' ⊢
    linarith only [hG',hg',hst]
  exact designated_root_contradiction hD (univ.map σ) holes repeats σ τ hfree hin hout hr hbudget hs ht

end WindowTree
