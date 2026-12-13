module

public import Alspach.O3K35

@[expose] public section

/-!
# V Lemma 36 (`OneHamNo4sOr5s`)

V = Bryant-Horsley-Pettersson, arXiv:1204.3709, §5.3. Lemma 36: if `3 ≤ k ≤ n - 1` and
`(3^t, k, n)` is an `n`-ancestor list, then `K_n` has a `(3^t, k, n)`-decomposition.

V's proof: take `r ∈ {3, 4, 5}` with `r ≡ k (mod 3)`, get a `(3^{t + (k-r)/3}, r, n)`-decomposition
from [26] (`r = 3`) or Lemmas 29-32 (`r ∈ {4, 5}`), then apply Lemma 35 `(k - r)/3` times.
Those base decompositions are the hypothesis `hbase` here (V Lemmas 29-32 are in O345, the
`r = 3` case is BM's main result); `hbase` is only used with at least `(3n - 14)/2` 3-cycles, the
bound V checks (`many3`). V reduces to `n ≥ 15` by its Lemma 2; so does this statement.
-/

namespace Alspach

namespace O3K

theorem sum_list (t k n : ℕ) : (List.replicate t 3 ++ [k, n]).sum = 3 * t + k + n := by
  simp only [List.sum_append, List.sum_replicate, List.sum_cons, List.sum_nil, smul_eq_mul]
  ring

/-- V Lemma 36's count: `3t + k + n = n ⌊(n-1)/2⌋`, `k ≤ n - 1` and `n ≥ 15` give
`t ≥ (3n - 14)/2`. -/
theorem many3 {n k t : ℕ} (h15 : 15 ≤ n) (hkn : k + 1 ≤ n)
    (hsum : 3 * t + k + n = n * ((n - 1) / 2)) : (3 * n - 14) / 2 ≤ t := by
  generalize hq : (n - 1) / 2 = q at hsum
  have hq2 : n ≤ 2 * q + 2 := by omega
  have e1 : n * (2 * q + 2) = 2 * (n * q) + 2 * n := by ring
  have e2 : n * n ≤ n * (2 * q + 2) := Nat.mul_le_mul_left n hq2
  have e3 : 15 * n ≤ n * n := Nat.mul_le_mul_right n h15
  generalize n * (2 * q + 2) = A at e1 e2
  generalize n * q = P at hsum e1
  generalize n * n = N at e2 e3
  omega

/-- **V Lemma 36** (`OneHamNo4sOr5s`). Let `n ≥ 15`, and let `hbase` give a
`(3^s, r, n)`-decomposition of `K_n` for `r ∈ {3, 4, 5}` whenever `(3^s, r, n)` is `n`-admissible
and `s ≥ (3n - 14)/2` (V: [26] for `r = 3`, Lemmas 29-32 for `r ∈ {4, 5}`). If `3 ≤ k ≤ n - 1` and
`(3^t, k, n)` is an `n`-ancestor list, then `K_n` has a `(3^t, k, n)`-decomposition. -/
theorem oneHamNo4sOr5s {n : ℕ} (h15 : 15 ≤ n)
    (hbase : ∀ s r : ℕ, 3 ≤ r → r ≤ 5 → (3 * n - 14) / 2 ≤ s →
      IsAdmissible n (List.replicate s 3 ++ [r, n]) →
        MDecomp (Fin n) (List.replicate s 3 ++ [r, n]))
    {k t : ℕ} (hk3 : 3 ≤ k) (hkn : k + 1 ≤ n) (hA : IsAncestor n (List.replicate t 3 ++ [k, n])) :
    MDecomp (Fin n) (List.replicate t 3 ++ [k, n]) := by
  have key : ∀ k, ∀ t, 3 ≤ k → k + 1 ≤ n → 3 * t + k + n = n * ((n - 1) / 2) →
      MDecomp (Fin n) (List.replicate t 3 ++ [k, n]) := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      intro t hk3 hkn hsum
      have hadm : IsAdmissible n (List.replicate t 3 ++ [k, n]) := by
        refine ⟨fun m hm => ?_, by rw [sum_list]; exact hsum⟩
        simp only [List.mem_append, List.mem_replicate, List.mem_cons, List.not_mem_nil,
          or_false] at hm
        rcases hm with ⟨-, rfl⟩ | rfl | rfl <;> omega
      by_cases hk5 : k ≤ 5
      · exact hbase t k hk3 hk5 (many3 h15 hkn hsum) hadm
      · have h1 := ih (k - 3) (by omega) (t + 1) (by omega) (by omega) (by omega)
        have h2 := add3Tok (V := Fin n) (t := t + 1) (k := k - 3)
          (by rw [Fintype.card_fin]; exact h15) (by rw [Fintype.card_fin]; omega)
          (by rw [Fintype.card_fin]; exact h1)
        rw [Fintype.card_fin, show t + 1 - 1 = t by omega, show k - 3 + 3 = k by omega] at h2
        exact h2
  exact key k t hk3 hkn (by rw [← sum_list]; exact hA.1.2)

end O3K

end Alspach
