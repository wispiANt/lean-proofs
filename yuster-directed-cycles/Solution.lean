module

public import YAK

@[expose] public section

/-! # Yuster's bound for directed `k`-cycles fails for every `k ≥ 4`

The definitions are in `YAK/Statement.lean`, the assembly in `YAK/Main.lean`. -/

namespace YusterAllK

/-- **The gap is quadratic.** For every `k ≥ 4` there is `c > 0` such that for every sufficiently
large `n` some loopless digraph `D` with `n` vertices has `2 τ_k(D) ≥ k ν_k(D) + c n²`. So
`τ_k ≤ (k / 2) ν_k + o(n²)` is false as well. The digraphs constructed here contain 2-cycles. -/
theorem quadratic_gap (k : ℕ) (hk : 4 ≤ k) : ∃ c : ℝ, 0 < c ∧ ∃ n₀, ∀ n ≥ n₀,
    ∃ D : Digraph (Fin n), (∀ v, ¬ D.Adj v v) ∧ (k : ℝ) * nu k D + c * n ^ 2 ≤ 2 * tau k D := by
  exact gap k hk

/-- **Yuster's Conjecture 1.5 is false for every `k ≥ 4`.** For every sufficiently large `n` some
loopless digraph `D` with `n` vertices has `τ_k(D) > (k / 2) ν_k(D)`. The conjecture claims the
opposite for all digraphs of every large order. The digraphs constructed here contain 2-cycles,
which the source allows. -/
theorem fails_for_large_orders (k : ℕ) (hk : 4 ≤ k) : ∃ n₀, ∀ n ≥ n₀,
    ∃ D : Digraph (Fin n), (∀ v, ¬ D.Adj v v) ∧ k * nu k D < 2 * tau k D := by
  obtain ⟨c, hc, n₀, h⟩ := gap k hk
  refine ⟨n₀ + 1, fun n hn => ?_⟩
  obtain ⟨D, hD, h2⟩ := h n (by omega)
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  refine ⟨D, hD, ?_⟩
  have h3 : (k : ℝ) * nu k D < 2 * tau k D := by
    have := mul_pos hc (pow_pos hn0 2)
    linarith
  exact_mod_cast h3

/-- **Yuster's bound fails for every `k ≥ 4`.** Some finite loopless digraph `D` has
`τ_k(D) > (k / 2) ν_k(D)`. The digraphs constructed here contain 2-cycles, which the source
allows. -/
theorem fails_for_all_k (k : ℕ) (hk : 4 ≤ k) : ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V)
    (D : Digraph V), (∀ v, ¬ D.Adj v v) ∧ k * nu k D < 2 * tau k D := by
  obtain ⟨n₀, h⟩ := fails_for_large_orders k hk
  obtain ⟨D, hD⟩ := h n₀ le_rfl
  exact ⟨Fin n₀, inferInstance, inferInstance, D, hD⟩

#print axioms fails_for_all_k
#print axioms fails_for_large_orders
#print axioms quadratic_gap

end YusterAllK
