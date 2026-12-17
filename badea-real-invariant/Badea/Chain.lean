module

public import Minimal.Lemma2Setup

@[expose] public section

/-! Use the auxiliary complex Hilbert structure solely for algebraic identities. -/
open IspMinimal Polynomial
namespace Badea

/-- Asking for one extra order avoids padding the list of multipliers. -/
theorem long_chain {K : Type} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    [FiniteDimensional ℂ K] (t : K →L[ℂ] K) (q : ℕ) (ht : IsBlock t q) (hq : 1 ≤ q)
    (r : ℝ) (hr : 0 < r) :
    ∃ d : ℕ, 2 * q + 2 ≤ d + 1 ∧ ∃ w : Fin (d + 1) → ℂ,
      w 0 = -1 ∧ w (Fin.last d) = 1 ∧
      (∀ j, j ≠ 0 → j ≠ Fin.last d → ‖w j‖ ≤ r) ∧
      ∀ κ : ℂ, κ ≠ 0 → ∃ R : Pw d K →L[ℂ] Pw d K, ∀ z : ℂ, z ≠ 0 →
      IsBlock (lift d t + z • R) (q * (d + 1)) ∧
      (lift d t + z • R) ^ q = z • yOp t w κ := by
  obtain ⟨d, hd, _, w, h₀, h₁, hw, hdiv⟩ := exists_multipliers (q + 1) r hr
  refine ⟨d, by omega, w, h₀, h₁, hw, fun κ hκ => exists_S t q ht hq w ?_ κ hκ⟩
  exact dvd_trans (pow_dvd_pow _ (Nat.le_succ q)) hdiv

/- Adapted from Anthropic, PBC (2026), Minimal/Lemma2Reach.lean, qual_reach.
Apache-2.0. Return the exact image before taking an inner product. -/
section Qual

variable {K : Type} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [FiniteDimensional ℂ K] {d : ℕ}

theorem reach_last (T : K →L[ℂ] K) (q : ℕ) (hT0 : T ^ q = 0) (hq : 1 ≤ q) (hd : 2 * q ≤ d)
    (u : Fin (d + 1) → ℂ) (η ε : ℂ) (S : Pw d K →L[ℂ] Pw d K) (hB : IsBlock S (q * (d + 1)))
    (hpow : S ^ q = ε • yOp T u η) (ξ : Pw d K) (hξ : ξ 0 ≠ 0) (v : K) :
    ∃ A ∈ Alg2 S, A ξ = sing (Fin.last d) v := by
  have hk : S ^ (q * q) = ε ^ q • yOp T u η ^ q := by
    rw [pow_mul, hpow, _root_.smul_pow]
  have hqd : 2 * (q * q) + 1 ≤ q * (d + 1) := by
    have := Nat.mul_le_mul_left q hd
    nlinarith
  obtain ⟨A, hA, hAξ⟩ := hB.reach (q * q) hqd ξ
    (sing (Fin.last d) v)
    (fun w hw => hξ (by
      rw [← hw, hk, _root_.smul_apply, PiLp.smul_apply,
        yOp_pow_apply_zero T q hT0, smul_zero]))
    (by rw [hk, _root_.smul_apply, yOp_pow_sing_last T q hT0, smul_zero])
  exact ⟨A, hA, hAξ⟩

end Qual
end Badea
