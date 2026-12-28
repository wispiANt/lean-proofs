module

public import Joined.Tree.PoolExponential
public import Joined.Tree.PoolPolynomial

@[expose] public section

open Finset Window
open scoped BigOperators

namespace WindowTree

attribute [local instance] Classical.propDecidable

/-- §25.1 in finite form for the two parts of the row at offset -L.
The rank threshold comes from the finite form of §2.10. The upper
restriction on b in the paper is unnecessary for this probability bound. -/
theorem bad_pool (J q : ℕ) (hJ : 8 ≤ J) (hq : 1000*J < q) :
    ∃ (C c c₀ δ₀ : ℝ) (k₀ : ℕ), 0 < C ∧ 0 < c ∧ 0 < c₀ ∧ 0 < δ₀ ∧
      ∀ {m n k l b : ℕ}, k₀ ≤ k → k₀ ≤ l → k + k ≤ m → l + l ≤ n →
        q ≤ b → b*k ≤ m → b*l ≤ n →
        ∀ A : Finset (RowPair m n),
        PartIncreasing k l (fun X => -(if X ∉ A then (1 : ℝ) else 0)) →
        let δ := density (productSlice m n k l) (· ∉ A)
        let p := 𝔼 U ∈ productSlice m n (b*k) (b*l),
          if ¬ poolRepairable b k l (J*b/q) A U then (1 : ℝ) else 0
        p ≤ 16 * (δ / (b : ℝ)^(J - 1)) + C * b * δ ^ (1 + c) + 18 * (b : ℝ)^2 * δ^2 ∧
        (δ ≤ δ₀ → p ≤ δ^(c₀*b)) := by
  have hJ₀ : 0 < J := by omega
  have hq₀ : 2 ≤ q := by omega
  obtain ⟨C,c,k₀,hC,hc,hpoly⟩ := bad_pool_polynomial J hJ₀
  obtain ⟨c₀,δ₀,hc₀,hδ₀,hexp⟩ := bad_pool_exponential q hq₀
  refine ⟨C,c,c₀,δ₀,max 1 k₀,hC,hc,hc₀,hδ₀,?_⟩
  intro m n k l b hk hl hkm hln hqb hm hn A hshift δ p
  have hb : 8 ≤ b := by omega
  have hbudgetJ : J ≤ J*b/q :=
    (Nat.le_div_iff_mul_le (by omega)).mpr (Nat.mul_le_mul_left J hqb)
  have hbudgetb : b/q ≤ J*b/q := by
    apply Nat.div_le_div_right
    simpa using Nat.mul_le_mul_right b (show 1 ≤ J by omega)
  exact ⟨hpoly ((le_max_right 1 k₀).trans hk) ((le_max_right 1 k₀).trans hl) hkm hln
      (by omega) hm hn hbudgetJ A hshift,
    hexp ((le_max_left 1 k₀).trans hk) ((le_max_left 1 k₀).trans hl) hb hm hn hbudgetb A hshift⟩

end WindowTree
