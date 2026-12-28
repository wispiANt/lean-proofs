module

public import Joined.EntropyLemmas
public import Joined.TraceProjection

@[expose] public section

open Finset
open scoped BigOperators

namespace WindowCompare

private theorem weighted_row_total {Ω : Type*} [Fintype Ω] (p : ℝ) (K : Ω → ℝ)
    (hK : ∑ x, K x = 1) : ∑ x, p * K x = p := by rw [← mul_sum, hK, mul_one]

/-- One step of the relative entropy chain rule for adaptive finite traces. -/
theorem trace_entropy_succ {Ω : Type*} [Fintype Ω] (n : ℕ)
    (K L : ∀ i, (Fin i → Ω) → Ω → ℝ)
    (hK : ∀ h, Window.IsFiniteLaw (univ : Finset Ω) (K n h))
    (hL : ∀ h, Window.IsFiniteLaw (univ : Finset Ω) (L n h))
    (hp : ∀ h, 0 ≤ finiteTraceMass K n h) (hq : ∀ h, 0 ≤ finiteTraceMass L n h)
    (hPQ : ∀ h, 0 < finiteTraceMass K n h → 0 < finiteTraceMass L n h)
    (hsupp : ∀ h x, 0 < finiteTraceMass K n h → 0 < K n h x → 0 < L n h x) :
    relativeEntropy (univ : Finset (Fin (n+1) → Ω))
      (finiteTraceMass K (n+1)) (finiteTraceMass L (n+1)) =
      relativeEntropy (univ : Finset (Fin n → Ω)) (finiteTraceMass K n) (finiteTraceMass L n) +
        ∑ h, finiteTraceMass K n h * relativeEntropy univ (K n h) (L n h) := by
  let P := finiteTraceMass K n
  let Q := finiteTraceMass L n
  let p (h : Fin n → Ω) (x : Ω) := P h * K n h x
  let q (h : Fin n → Ω) (x : Ω) := Q h * L n h x
  have hP (h : Fin n → Ω) : (∑ x, p h x) = P h := weighted_row_total _ _ (hK h).2
  have hQ (h : Fin n → Ω) : (∑ x, q h x) = Q h := weighted_row_total _ _ (hL h).2
  have hchain := entropy_chain_rule (univ : Finset (Fin n → Ω)) (univ : Finset Ω) p q
    (fun h _ x _ => mul_nonneg (hp h) ((hK h).1 x (mem_univ x)))
    (fun h _ x _ => mul_nonneg (hq h) ((hL h).1 x (mem_univ x)))
    (fun h _ x _ hx => by
      change 0 < P h * K n h x at hx
      have hPh : 0 < P h := by
        by_contra! hn
        exact (not_lt_of_ge (mul_nonpos_of_nonpos_of_nonneg hn ((hK h).1 x (mem_univ x)))) hx
      have hKx : 0 < K n h x := by
        by_contra! hn
        exact (not_lt_of_ge (mul_nonpos_of_nonneg_of_nonpos (hp h) hn)) hx
      exact mul_pos (hPQ h hPh) (hsupp h x hPh hKx))
  dsimp only at hchain
  simp only [hP, hQ] at hchain
  have heq (h : Fin n → Ω) :
      P h * relativeEntropy univ (fun x => p h x / P h) (fun x => q h x / Q h) =
        P h * relativeEntropy univ (K n h) (L n h) := by
    rcases (hp h).eq_or_lt with h₀ | hpos
    · change 0 = P h at h₀
      simp [← h₀]
    · have hq₀ := hPQ h hpos
      change 0 < P h at hpos
      change 0 < Q h at hq₀
      simp only [p, q, mul_comm (P h), mul_comm (Q h),
        mul_div_cancel_right₀ _ hpos.ne', mul_div_cancel_right₀ _ hq₀.ne']
  rw [sum_congr rfl (fun h _ => heq h)] at hchain
  rw [← hchain]
  let e := (Equiv.prodComm (Fin n → Ω) Ω).trans (Fin.snocEquiv (fun _ : Fin (n+1) => Ω))
  rw [relativeEntropy, relativeEntropy, univ_product_univ, ← Equiv.sum_comp e]
  exact sum_congr rfl fun z _ => by simp [e, Fin.snocEquiv, finiteTraceMass_snoc, p, q, P, Q]

end WindowCompare
